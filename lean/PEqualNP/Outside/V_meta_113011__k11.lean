import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113011__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := ((w ^^^ ((w >>> 64) * 0xD6E8FEB86659FD93) ^^^ seed) * 0x9E3779B97F4A7C15) &&& 0xffffffffffffffff
  let x := ((x ^^^ (x >>> 29)) * 0xBF58476D1CE4E5B9) &&& 0xffffffffffffffff
  ((x ^^^ (x >>> 32)) &&& 4294967295)

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_63 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_63 : Nat := 0xfffffff8fffffaf8ffccf00000000000fffffff8fffffaf8ffccf00000000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(3, 67), (4, 68), (5, 69), (6, 70), (7, 71), (9, 73), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 84), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 50), (35, 51), (35, 99), (36, 44), (36, 100), (37, 45), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 50), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 68), (64, 80), (65, 67), (65, 69), (65, 73), (65, 81), (66, 67), (66, 70), (66, 82), (72, 73), (72, 76), (72, 88), (72, 104), (74, 75), (74, 78), (74, 90), (74, 106), (96, 100), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113), (98, 99), (98, 102), (98, 106), (98, 114)]
def r1sG : List Nat := [3, 4, 5, 6, 7, 9, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 48, 49, 49, 49, 52, 52, 52, 53, 53, 53, 64, 64, 65, 65, 65, 65, 66, 66, 66, 72, 72, 72, 72, 74, 74, 74, 74, 96, 96, 96, 97, 97, 97, 97, 98, 98, 98, 98]
def r2sG : List Nat := [67, 68, 69, 70, 71, 73, 75, 44, 76, 45, 77, 46, 78, 47, 79, 80, 81, 50, 82, 51, 83, 84, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 50, 51, 99, 44, 100, 45, 101, 46, 54, 102, 47, 55, 103, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 50, 56, 112, 51, 57, 113, 54, 60, 116, 55, 61, 117, 68, 80, 67, 69, 73, 81, 67, 70, 82, 73, 76, 88, 104, 75, 78, 90, 106, 100, 104, 112, 99, 101, 105, 113, 99, 102, 106, 114]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [47597352463464, 107980501036100, 107886530291762, 107980497503056, 106837970201673, 47508267487288, 58592669674564, 47700565503080, 47448136370476, 34218896534596, 106786664368451, 34502197405776, 47700798885992, 106787422880585, 81497730265680, 43303508849202, 106838205937731, 34271195058232, 43015345819698, 58691621761604, 107069762710608, 81532610495299, 107886008232004, 34270792397356, 81498653868873, 34506424861776, 106786430661187, 106971701789769, 47448154719288, 108170399986244, 47507290468968, 58407784825680, 43298293564228, 43298459760713, 47508267487282, 43302752768067, 107981019572274, 106880919876164, 106820859869252, 34502198506064, 47447752069170, 81592218829648, 106972102542153, 58592670067780, 58460432057138, 58408506255416, 58408506583090, 34403413863504, 47413793417260, 106838204367976, 43067269736498]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 48
  | 6 => 414
  | 7 => 3086
  | 8 => 1635
  | 9 => 62
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc8c369b3
  | 4, 0 => 0xf633d8fcf10e0e93e22ec131d8ca842fad7483f492a941d587ca74eb504e5d660193c459
  | 5, 0 => 0xf8b9af8bf235dbadf1952ed4ea3dea05e636e502e3775d22e36e4da8d498a8c0ceb8546bc1dad2f0bef5c2cbbd7b9e70bd6f3764b43289fbb0fa3d31b0601345ad88587d97ffee7f97d18f677b08a45b779da9d6758eb8b7703b94706c66996e6b5e7e426ac570b6619a60aa605577e25fcdd1e7535f242b52e6e0b54e97c3884bf97b1a46675d91383d700b29b70a57221b356d2205b7e821407c2b1e68adfa1d72ed78170349a614ee6fe51344f691063af3780635da9e041432770115290f
  | 6, 0 => 0x23e5e83b234c110d22d07d202299d54522036a9e21903f1020748ac31fe1ff1f1f7c36761f6cb0f71e9870191e7bed871dace8a71c3340811c04c5271bbc539a1b5c24a11b0fe63a1ac4f71a1a2acd2e190081e5187aecfd178ad40c170e0719163cf51a159ecf44141a76b9132e1eaa125ac10d11e1123e10159dab0e8bc8890e2361580e039a8a0dd647480d94f4230d84b58e0d18554c0c6749130c0a08700b0fd9760afa20080abf820b0a2c1aab09cbe68508fc4e8e08c0ca0708924193060a0b55059f30f00562001d0560e5f7055e254104dc089704c6bc0b03e9d5fe0316feb302e66beb0271680a0227dc2301caa868019c49500097b80100707e1a
  | 6, 1 => 0x491c9a8a48b58382485c429648448a87482d346d473222c9465ee11545b93622457d701d451925f344c239e844338d5942b348c94258e1e941389dfd3f28d6443e77e15b3e630a1e3e35c2573e2668ed3ddff9da3d5e8b4e3d575bbd3c2277b73a401aeb39beee7f39be24d339745ab238830e5437de05e8356f0909353c8f2733f8a9b0327b62383222fe4531fe336631f75c64314796a731053a3e30dfab4030c2bf8a2ffe59002eb3be7d2e9ca3702e760b512e6fc8762e049a672e00a3252d7a07f42d3e2dfe2d0100262a1625d529e7c0a827bae33d279e861027452361271cf6c025ab6c9e25872b59257f059724f58a6124f4f6ef2469abd2245acd03
  | 6, 2 => 0x7461f40d715dd68670dac1cf70915cbd6f8e4f256ee663406de1ec016dd3636a6d8f3a396d4b47456ce437b86b45bac06ae878d06ac2403268bb8b6d6817f29467ab9f5766d7d9d56672ab64661e9d96660dfd9b64417d4163663ea763335c7362f1530762edfb3161e8c1f061e476af60aabaf65f2acf125ecf81bf5e9ede045dad756b5c1d32735c0095965b6d2bfd5b2711f75ae147445ac581055a95923659f071a259856f4758550335577216e05748162d5623832354e9a5ed542c5c4c53575de6530e5f544f925cb04e9b1b924e7659eb4e5121a44dd944924d42170b4d2b6b204d00d7734c7f86554c4855244b37cdd14b09d8d54af043754aa0a04a
  | 6, 3 => 0x99706beb979e0a81976f6dfc96f80aec96ebdfe795d5085595197a2294f24922946196a094581f369418f1c79381c4409321bbee9269f2ab9234636792286cb091a20e2e8f6233da8f1b39fe8da1ec588cd5885a8ca418d18bf739558b0fbed78a9ef98a89f4e1a7891ef90588cd7f0388724cfb874fe501873fb04f85ea4be485e19d8e8595d3338516421a849262d7834685ef83250bba82af5868828c61fd80ce1f59804e796e8041f5a0801eb05f7fd8818b7f7d58977f0860a37ea15c127e1ecd437e1db31d7e09bb277da6de017d84a3577d0fb07a7cda92ec7c4d52bc7bb328d07ae642457acc8b327a2a560a780a6d1d766afea0762b993175ca2e9e
  | 6, 4 => 0xc553ccb0c518f9e5c49d2f2ac32dffebc2927d46c2754b70c2227ca7c205c1dac1d83d06c1074b94c10157adbfd081efbf5c79b1bef7a716be5cf0f0bd29de14bcb19a9ebc49506fbc4458b8bbfb86edbbe1eefdbbdaafd2b944fffab8f9aaf8b8627d71b77e046cb74118ebb630339db5a6470fb4a7cea0b3fb20cbb3f2894bb3a8e0e2b22e053cb18e9e29b0fa3d31b09bed34b04a3e89aeca72adad7cdf89ad56a57dac3829c9ac28fbecab653622ab003ce2aafa005aaa434337aa1c1046a9868ee5a80708fba636d692a4a39b49a2fe6c4ea29f577ba20829f4a1bd38d2a0b1d449a076def2a02461119fdf38d09e444e2a9e1fbcc39db1c4159d860585
  | 6, 5 => 0xeb986394eb477cdfeac9d6cbea63c9e4e9fb245de874bcc3e85b8c69e82b6c6fe8165e40e8114715e7943ee8e6efc0e5e5fefff0e5c84abbe56a8bcbe4d35e44e49fc33ce47a2ebee437b40ae41cc364e2bccf38e298a709e2779858e16863bfe13fdf2ce130ec17e075fdc3e06986a3e00ed951dff66840dc8327d2dc6e9de7dc662da2dae1a275daa143d5da9d104dda439d8dd9ee154fd9b15d20d7d6eeacd7745e91d62bbfafd4c5e19dd4902a9fd441e03fd3ed6ed0d3a81bfbd39e6323d1eea083d1828903d10a99c0cf6f4d21cefcdd47cecddda3ce83a500cd7651e0cc04529ccbc13e49cad30df4c96022d1c8d85e3cc7982541c7969a13c66aeef8
  | 6, 6 => 0xff62b995fe569416fcc4997efa878646fa450481fa0a599ef8db47eaf89f22a3f7baaadbf70e690af6e52071f6db9a69f6baeb7ff50a1fe2f4fffd08f442e61bf37e779ef3756824f2b524ecf25740b8f1e092bff1c43ebdf15e8a12f14668d3f13c561bef72e6d8ef4a2a67ef035e19ec506232ec2720b3
  | 7, 0 => 0x6e2b4e506d92fe506cad71e06c10bd706a6b0140697c5c506905615061827e30603ddaa05ec3ba605d0aab705ab6371058c56140570852b0560e5f7054f0bc80537312305113a5e0507178404fbb5a404bdfd1504b7652704abd90b04aab9ed04786ca0047669ac044a009704383037042f372803e6ac4203c7a3f103ab37b4035f1e5b0357473f0353e1ba034331a60315f3bc02fe4b1902fb3b4502fa3bd902e00c3b02cb752402bc3f6802b00350029b330f023970970205c8f301fb907301e7ad3b01cb593901a7337401a289cf014d7aff013e7259010d098800f9a7dc00df7c8400d1cd1000d09b2200c2c4d5007bb1bd00619bb3001002620001b613
  | 7, 1 => 0xc75d93e0c6fefce0c522a580c44f7170c2fa23b0c2cf64f0c2933720c1fad6a0c0105b60be1c84c0bde3dee0bd946370bb461790bb18b870b5a47880b3c64570b31ecbc0b0de7070acd4d620abf49910a9b8ff30a8378680a7c8e320a6539a40a4eaa4d0a2a1a6609ea444c09c6705209abad03099fbbd308ff12c708fb920e08f32e5a08e89f2108bb7cf808a892a708a5546b089f21c40862d8ce085402dc083300da081d082a08185cd9080ba65a080b0f2407f50a0507e212ea07dd650607d9188507cdfb4207cc574307c1c55707c016ff07ad338c077c8e93077458be0762c266074ed7b0072ee8fc0703509c06f50be806f2c49606ec3aed06ec302b
  | 7, 2 => 0x1193bac7118e29de118db6b211522984111aecc810f37bb610bf309410bb110410a83058108162d0108115e81067208f10475c46104558ef101f45e0101023b2100d5fb81008b64d0fe31d770fd0cc8f0fbfdca00fa67b290f9453a70f90ffcf0f8154230f7076810f69d4110f5fb63d0f3d704d0f3190460f2868540f23380b0f1c860c0f0b67a30f071f8a0ef099cf0eecac370eca0d810ec0dd780e811a790e75421d0e6a7f740e5dae920e275fbb0e16c2770df47bec0de41bb30d99d9790d91dd7f0d8b1e2e0d6be8f70d4dde790d2998d90d293ecc0d06b0650cfc260a0cf40c000cf2ed950cd935600caf95dd0ca6a9960ca1831b0ca0db0c0c796022
  | 7, 3 => 0x15a4be27159bef7715886e4515691a9915680073154a33691542337f152ff00b152b452c151e2b79151ae874151925d815117c8914f862ec14f1ec3a14e4aed314c4859b14c0331e14a619001497ec0d148dcfc7146a9338145605f2143ecd21143ec0de1424cf7d1417f341140ff2fe140dfd2013d04df113b7981313a751b713869f931354d00f135454961349d39913428f6713280133131e192f1313b6fa130d48c812fcde0a12fc14f612ed866712ec421e12e8d30712d539ee12a7ac9712a658531298bf8d1297fb4c1264668a124338121224272b1214e103121028e611fff03711fcb76011f1d24611eb063011d1c2e411c91c77119ab163119aaf59
  | 7, 4 => 0x1b3a45c11b19e8031ac4f71a1aa14aee1a876b6a1a8589ee1a66a71d1a60c82e1a3368361a2fbe411a1cb7c319f3731719f336241992a2ad197afe7f197ab15c196d4f0b19675a7a1963c57c19574001193e69f5192a8a6019242d04191a1c4e18f368ca18f1a19c18e8396c18c4e2a018ab845d18994aee188712cc186d3d3918602ddd185599b9184667c91837a33a1821f8bb182122b417f6497f17c5305c17a707191798c5d6175c8c98173f6e951734165a17215f6616f9d56916e724b416e043e216dcd2fd16cbd32116becb37169323a41662f6a6165ec1ec165ad8df164cfac816126e5d161125d115e9210415dc5d6b15c71d9215b52dbb15a64b6c
  | 7, 5 => 0x2077bce0206f3314205eba5f205bf4742044d94d201e02f320112f6020015b2f1ff50c421fe53ea01fd8b0351fcc26e61fc63bf11fc087c11fbed4761f8e153b1f8b98141f867c051f7da5341f5fefe01f40ce181f3f062d1f345d4d1f0dc7031effa7e81ef975411ee8f8511edf23141ecbbea31ec5be421e98a07b1e8d54571e7c40a91e5889591e563e891e2a7bd41e1e20961dfd338b1dfbb3d41df73c401db929b51dada13f1d9c0e9f1d720ec51d2ab0251cfee3f11ce8ebe01ca48ed31c912d731c88068e1c61cfaa1c5e31271c35ef2e1c2c48161beaf9421bd9944f1bb712981bb4496e1b7a58c41b5c24a11b5a3d131b4692f01b3e6b601b3b28e0
  | 7, 6 => 0x2596ec1c258b70bd2584843825810f732575ec37257517db2561db3425500d3325495fec2547fdea25277d1524f7147924f4f6ef24e5f34624e527a024e0c13724df5b1b24b8a79724a59d5e24a15c02248a216d244c51992446572124348806242b9170242113812405f58d23ed28ac23e57e3a23ce120623c49af92383ec56235431672311b6b3230715d422f9034622f4e5e622e00d3022df98b222c5605722b174d222a2d1f022984795228276fd225c89b22251b65d22447c85223c1bc922087f4c2204269d21eb35ac21a342242194fd3a216fd33a21687462214dad12212c9b45210dd68320f6691320ddcbe520dda79f209f873f2078e7012078be18
  | 7, 7 => 0x2aea84af2ae3138d2ad2057d2acc11962ac4e6b52abe3eca2a92c32b2a8b800c2a7768872a3631542a29abd92a0d916729fed03429f2277d29d481bf29afdea1298f67c02984555a297e5e79296e0a7729399165292d13202927b0a22927339a292072a628fad29228f868de28f0f19a28e9387628d4c17928c422be28bd835428a6bdc2284279de28236ff428226727281fabdb281d60952810ab8a27f3b4bf27e974ab27b0380f27863cc52781cae927658f7c275c3a292731ea112728614927212583270a85e727081c5026d8719a26d5629c26bf9cf626630f66264bdcbd264451e3263a7b602629f59e2603421a25ed559225df45d125d4bbf025bbff84
  | 7, 8 => 0x2f8f57af2f73cb732f68bc782f5db31e2f5a4d322f4bf5192f2ae5982f053c6b2e9810cc2e8308032e8029972e7d70d42e5848b12e3fad9b2e2c06d12e015a962df222392df159882defb7be2deaee042dca2a702dc7f3ed2d77e00c2d497d6b2d2eacab2d2ddc432d29e2182d127dbf2d10c91f2d050d282cfa93a82cf707162ce5499b2cd037e52cb605e42ca35b662c83463f2c40fa082c3a5afd2c3405b52c283e692c27ffa22c1bd43f2c0f81382c09d8c42bf4a7932be341c02bd4118a2bc36e162bb147812bb02c8c2ba7ccae2b7eedbf2b7a64072b787ef62b6a8df02b696f452b3d326c2b25e88c2b1ba6952b18dce22b1700b62af538932aec6791
  | 7, 9 => 0x34e3471234b0057d348be5cd3470c64e342bb33e3428488134245365342449f03413d96733935dcb334dbb13331e53d332f22b1c32debba432d9f44932c2763132b9a33532a3d5a2328c5b41326e4839325f95c8325a49bb32574e97325567823252a30a321cd60a320c85d732079df531ff29df31ec69d331e32dfd31dfcf3f31c869a131c7e65731bdcbf33188ee443183834d3182dca43181a5753173919c316d13b33164e4983147749c31472c7f313be85e30ebb04830c5bf2c30affe9d30ac445230a1d866309398fa307ba53f30505e12303fdf99302bc9523020fa3e300aeb423008fd9f3001e4f32ffc96b82ffa16062fe9199b2fe25be82fb0a23c
  | 7, 10 => 0x3a87b95c3a81fc6e39f1c40939e159cb39ac08ed39aa919f39a417c03979299a396f9eaf3969501c39617802394f71373948e015393d1ed93937d8f23924313938ff4c8338e6ba1138db299738c0c7c938b7deeb38b5e5e238b0118d38aeb629389a144538908e3d3864e5963858153237f2d58737ed294937da882837cfdf4837c454e837b4511437b3937a37a5a08c37a1410d379074c63763cd733731c48236e05a6936c7d95b36b5502836a0aeaa36975994368a2ef436351ad63632911e35ebf53035e984de35e29fdd35b2871a359d3bbf358e45d53586201335776649355151a6352c5dcb3526f09a352612203510fbbe34fc116b34f8495934ef13af
  | 7, 11 => 0x40d66c0840b7f05b40ab5f91409a5098408cfe41404e86f6404a838d401d1e24400a321e3fffde613ff11c2a3ff0f20b3fed874e3fdaf9273fbbebaa3f82041f3f324e323eefa88f3eed0fbf3ee358d33ee243b93e909b863e8065c83e711c453e6fb5543e4e083c3e4819cd3e136c693e1295c83de0b2e63db18af23d9001a83d8c3d8e3d58a7573d54e4433d4ac2e43d45487a3d36b42c3d3011673d2282063d09ef563cf235383cc7136b3cc219e63cb48d673ca5c3fd3ca58f6c3bdba2c13bbf54d33ba79ab53ba78a603b7cfeb63b5af4e93b4e10023b3f7b1d3b234ce43b153a443b104d603b0548803af6de6c3af0c4f53ad3b2173ab3ca4b3aaadb9f
  | 7, 12 => 0x44846f1c447a4619447488444473f4f644667c2a44628fe5444a4e8f4444e4f74444c3b3444159a64419925f441558314409a6a943ffc42c43d6c869439341434358220543396e7f4326d56943213e9443010d8c42fa2ad042f9b33142dc7e0d42c38b5742bd511242b66c7642a12eb3429a522f4288da0d427863824273f1c2426e4ada4265f7eb4264aab64258e1e9424d3e3e424b83d7423ea27942385cba4228f4d5421eb814421e1a7d4219e07442054de241f9d70141f446e041f2f6e641e25d5041e0e84041e0535e41b3145241ad145041a5fa4f41a23753419d084d417f05e54179464d416943bf414d690c414c4e17413b8c8e413821d141256e84
  | 7, 13 => 0x48a0ab7048a06fef486736304864804f48597d5c485614644852535f483beb194839b3b5482188a248216bdd482026b0481521d048120a42480ad2574800e5d247ff8f4e47f1890d47e5206447b84d3247a4f74f479b4b6a4796341047933aa5477f4f88473f77644729e09d471d77a94701062346f79a3846f06f0046e989a846d809e946d58c2d46ca874d46ba226c46a07ada466624eb4660eddc4658b9654634b8044634446c4614c6f945fd37e045e2415c45be8f7945b8069b45a4413b45961d16457aa1154574bee64544ceb64543a9a345219519450e1ee2450204ae44f9d4a944e6bf4744e232a544dc9c8544dbc80e44b7489c44a2d4c4449bdc4e
  | 7, 14 => 0x4e31695f4e2b36b84e2622c84e07d1434dfba6004df0e2584deac8434dcfb2354dc94d434dbf15ce4dbb04674d8108654d65a5ca4d6076734d5e76394d4eacb84d478a884cf0613a4cda8d214cd350ca4ccfa5c04c9d5ca04c6cd6a34c59ca5a4c4d853f4c4648ad4c2992334c20dac34c04ce9c4bf869714bf460374be231924be0e56d4b9fdf0e4b8ff29e4b7088bb4b6a56144b6270004b35c5044b2d48164b22ed4e4b226f184b2194454b0abad04afe352a4afb98124ad7bf4b4aa1ac9c4a80b9b84a7f689d4a51f0304a383f204a34408c4a27e3bb49d7d49549be7c62497b752e4977d86749712be5494b7a384939a07548f0fea748cf11fa48abb521
  | 7, 15 => 0x535e10fb53465d9a5325af2b53253aad5307353652e8cbce52ba634552b877c352b5adcd529bbde5528a1e80527e7b2052799f64525d1540524ac1455249c898522736a7522073e65217acca51f8302b51e2723251b2ae14519f1c37519ca3ca516ddd405120b7e350a17b9850a04628508e578250681391505ce1aa5046fd2a5043f5eb503649a650189bad500f8d5c50056b994ff4cd294fd3e87a4fa1e5214f99c0554f7c16044f7c03e24f76bd544f75d13b4f32db8f4f2ff0c04f1d594e4f0e4d644f0cbf6b4f0a650a4f05709b4ee66d144ee501a04ed90e304ed7e7244ecd6a854eacfc9c4e8332cb4e774b224e6a249a4e64352e4e57e9d94e56b440
  | 7, 16 => 0x57f5037457e95fc957da501857bf586157bad99f57a4c97e577d09cb574f6458574818705738f4b35735c788571de0de56f286e356d1b580569f0610569196515663d51d564d0ced5646c543561ffb13561c77dc56009ed055fe4a5655fd7ded55f1da9c55e6a51855e3bd2055deeb4a55c9ab3155c5edb055baef01558d3db55584b7b85581d516557fcfc35540aee9553b6a3f553a98ea553968435525f6235507845954f03ca554d9487a54b38cb5549450c754804a55547e65445479364f547336cd546ce9455468a71054511212543b06635421ca37541cf3065400485053ebc88753c5cab653b2fad453b06c9853a52bea5372bd875368f53153661c81
  | 7, 17 => 0x5c263ffe5bfde5b55bf4daf05bf3d5755bbcd5ec5bb187565bad3d735ba23bd85b6e118b5b65959e5b58d30d5b5428265b4142af5b39a4b35b2943fb5b245fa65b245c085aee50d05aec756a5ae55f6b5ae0f0415ac93b6e5aaa406d5aa7bac65a9a80865a78dddb5a723b695a6e4f895a59197b5a5334a35a12debb59cdd0ad59c515fa59abc01b59a80ddf5986766b597611025964e1825953eb7a593b5363592aa25c5928803c5923b50658ef8b9058e6058858cc9aca58c5f66a58c5e0f658c4dbbc58c171d458b79b51589fcbee589fabab589294ca5880620b587aa46e585c65c258507ec4583d216658344ee9582fab465810134d5800e7d257f75bca
  | 7, 18 => 0x611a99ef60fe918b60f8c03860f5a09860e77a6160dbc9c560d568a260cd83bb60c40b0960a65452609e2fe260959cdc6085a568606927f760613269604ef39d6047369a603bfe59603228125ff8a51e5ff102c45fd83fe85fabbb4f5fa00d0e5f7d971b5f17bcd65f14c6675f13f9f25f0d48575eeb95965eae0a9b5eabfdc75eaa856c5ea2360e5e9eecec5e8e554b5e7db6905e7d74675e71c7845e59e2cb5e47d6ac5dfc0db05df59ee75dcbb5485db941435dae9bcc5d9888095d85fb7d5d8588b25d7e3ecc5d7d5bf25d745b7d5d5bf7a75d56b6085d4cc6115d4931875d1ff1175cebc31c5cbc42095cbb41595c9607135c7562555c6f476e5c3fca10
  | 7, 19 => 0x66fa99a566b0f1056678f94e665b9b84663babc96600da5765fdf2e265f9b88665ddad8965a26e1a654904796541d3bc651d7174651909de650cbfe764d372a164c9053e648796576484e0456478c016646a22d464698c10645f1df464597b626457d397644b35d5644589926445616b64438036643b6109643376c864060e3563fb1a5a63f1ecd463e7e15663b29d7463ac3e8d6376b4c8635725f2631579d0630b2c0462ee86c962e4e88662d2d3c962c4de5c62b3b1d762a0fb22627b2e406279b6a962486e316246de4d6237fc6561e476af61c87e9f61c83a5a61bebb0a61ba8ae661a97b4561a412d16196f2f3617cc295615bbb9161412b0b613212c8
  | 7, 20 => 0x6c00ed3b6bf666636bf2e4f26bedc7dc6bd96feb6bc600066bc0bca86ba0df4c6b7a0ae16b41486c6b3d74bd6b25a07b6b1df6a16b09addd6ae8ac676ae54a936abee90f6ab5a53d6ab0b4656a9f6ccf6a713c946a2af70e6a11dc5f6a0dbf3b6a0ad05f69fd1e6169df38c169cd6d396995327b699194c2697cdade6979a25c6936e98b6931a1056924894568e486c668e27f2568cdf3f168c622dc68c18d1c68bafc70689442d46881079e6876ffed68767d7f685c1db168512e9e684fc31d6840cb53681fcbe16815871567fca7b467dd754067b05bf067aee5f0678c25cf6781fd736781ea83677b0b606779315c676c6b3c6725d6f0670d7b566701274d
  | 7, 21 => 0x71e5fc107198c757715f63aa713fa8d87137e7f67106d31a70f1227b70f0ab1470d5c63e70cb2d4170868e18708303ca7031b3c170235e3d7019dc886ffe60196fcd39966fb2cb576faac1d66f61aff56f5c367a6f3b01f26f2cba066ef00d056ed852e76ed813aa6ed69c3b6ed691796eca64366ebdece96e8bad1b6e8227136e751fa36e5d61a76e552a116e4198106e2e402a6e0899886e03fccf6dfcaa386dcec84a6dcdc76d6dcced716dc6ed086dc1781e6db48fe76dac1e9a6da424036d8d79276d85dd4b6d7fc9b36d36cd2f6ce1b89c6ca223d86c8b50b46c8109446c7b12f16c79aba66c795c206c6ee3fa6c6dd70b6c2c393c6c244cef6c229185
  | 7, 22 => 0x77b2b9d377a7890d77a4ad28778b3ed37776f49a775f8e21775f5296775adc9577296147771f7d7e7719c20e76ff968c76def45176dcaf5376b84bad76b3b31976783e7f7634629576190a4f75fda89675f6495c75d5fc2c758eebcb75894b9e7584a1c1754c368e753889c9751e4ea475118c4374e9c81274e17e4974ca5e2f74bddbd5749239cf749156a6748b61a974871d8a742cb0dc74231a40741ffd6c7415d822741394c073d8e33e73c89f3c73c3a78573954c337392149473815f3f736501b37355acf373246b197321aa3d731e9c42731e3f8072f8ef5672f86d8372e8bcb272dd986572ca44da72c1c6bd72836d2f723bb19a7236a7c47228e76e
  | 7, 23 => 0x7d5261c17d3c1fa37d1c89ba7d1817f47d088cc77cfc888e7cf4fd5d7cc2a4a77cba99f57c9d8bf77c919dbb7c82e1f47c7054f07c6615dd7c4d52bc7c47ddd27c42a1427c0f82a57c0c47aa7bff6b0a7bb011c97ba3c7b37ba1f9617b7b45dd7b780a247b63de747b4cbfb37b2dc61e7acfb6e27ab3687b7aa8e1727a9630577a763c797a6ea8fe7a64009a7a5ba9167a5b11cd7a5a46cf7a4ab9437a4102df7a06445f79fb3f7f79e0579479b5854179ac062f79a76ea5798510a7797e2614796bb047796b5189795529da7903955878d5d95678b787c778b7298078b3017f78a7f1287889c634785ac285783ed714782fc763781e3e8877cd323d77b33ed1
  | 7, 24 => 0x81d24fc781cac20a81c6657581bb8ba1816d56a4816956f58164f10281622191815f4402815beeea813018ec80f5652d80f46b1380efce0080e8ea0d80e4bf0f80e1dc4b80ddca1880af5e0280abe736808f616c806836528055a4148054d1a580443603803b82f580398c3e8038fc6f8023dba7801d1b238003e3157fdd96647fa8fd517f9569a17f93467f7f8d99237f86c1047f676af07f5192f57f499d517ec0aad07ea3bb1d7e9d8bd47e94138d7e7ebdc07e7cce9b7e67243d7e52f4527e4c8ed67e48abfc7e4734917e3c26817e1ecd437e0beb227e09396d7dff02ce7de9067d7dda7de67dc6beb97dab1cdf7da3428f7d812bf37d71a45f7d54df3c
  | 7, 25 => 0x86fb853586b14912869867288693146e866b623086659d0e8639a48586198ad08610d30985e7b0ea85e665ff85870d838571f28b855c6d1f8559abe38535bc8f85144f4684fd8c9084e9453f84daa02384d9950b84c6533d84bf035b84b76da484b7625d849e9572848c8c38847d96d9847b8ec184683c9d845a0e7484486c568430def4842f56ce8415517f83c874e583b09758839eaabc8398cbc383972e478389d7c78382e8d8837b8d4f8370502c836cc7da836abcae8345f3558340458e832985b283275148831d6043831a0a4582e4bc4b82d24cfd82b39187829532448263b932821d863d821ccc688217d29e820cef638205adf281ec6a3e81e04913
  | 7, 26 => 0x8bed02d08bebc0588be259f08bd084208b99ca218b220fce8b14605a8b0edc1e8aed5cc18aec8d4c8ae78e0a8ad4ab548acac39e8abc99718ab14fd98a9372558a8d333e8a85e99d8a791bf88a671c4f8a667fba8a5295ac8a417df38a3f44ac8a37f9908a37f9168a3065db8a233f158a1372a889fa29bc89d5086a89d40a1c89b07a6789a2056e8998443b8978efbf89777d758942c47b89343b48892e361f892c222c891c1a3a89123cc588ea664e88e0ac8388d10d4b88c8dce588c08ca488bd71848889e88d8873b7c488640d54884663cb87df00ff87d5f15a87c508f987b7b87f87b09d3f87a9aa99879682cf875fc9198758b2fb873994de87291d41
  | 7, 27 => 0x90ae840c909a84139063d43f903a711e9025cadb901de1e3901aa3f39019345890180740900659ac8fc603c48f88a0478f62b4668f628bc28f49bf808f32e3c08f1af1458eefa3228eec0f138ed3e7068ea25fb88e992a918e721bd68e71fae18e30ab1c8e2f63058e2eb3318e2d62358e25e7bf8e24cd998e20d2f38e19f1088deda3688ddaf89f8dda5dc18dd148178dcbe8ee8dc9a71f8da2f39b8d9392868d8ba4428d746d718d6ffa478d5e10328d3e76688d379d538d369d9d8d2cf4738d2887888d27605e8d16caf68cec0a138ce46f9d8cd08a3c8cc508f88cb82a408ca308e58c7a63fd8c7465398c546d388c485c3d8c3ce0dd8c007f618bf330f3
  | 7, 28 => 0x95d78da995b6b96895abe672958b07209574a3169567038e9537aec6952fa5a2951d5c9695197a2295040fff9500bef794fa9c3794cd8dc494ba993394997d539495c2ac947ea7da94780d45946b4f6d941323019408ab0793ebec3393eac37e93e0dfbe93d306ba93cb598f93b09c7d93af32b9937cf74c937bf497936f226c936b7a789362e044934101199314ca9e92f78a3a92b672e492b4397f92a2314f92475018922a18aa9229075a92242896922092a2921ff850920e35d49208652891ef3db891e9b4cc91dec2cd91dc88cb91ca301b91b375d891ae6ec2919119e3918d5f419118baa7910dbbf890f76aeb90db52e890d98e1390d784af90bc16a8
  | 7, 29 => 0x9cc0589f9cbe35d79cbd2c6f9cab334d9ca101779c93f8029c617e959c60b9049c49803b9c411eab9c3c69cb9c2425ce9be8d9079bdd42a39bd0bd289bc9710c9bc825a59bb3ff609bacf4949b9399759b5834a59b3392a69b0a89ef9afc0a9d9af9dc8e9af99fd19af563099aef50439ad1de1a9ac546a69a842f789a538f2f9a5036859a3d045899f6e72599da184299d6cb2199bf326d99b2caef991164e098ed2bfe98db935d98c5a73d9828a64c97f54c9097ee12d997e6f80697888bc99776f59f976fa1949766e395975dc2079756ff7d9746cacb9704b64896c015cc96acccd796a160a6966e41fa9658818c9637b59f962c5b1c961c93c095da190c
  | 7, 30 => 0xa30e6bb6a303a0a4a2f9e8b0a2f77c48a2ddd855a2d4b77aa2c279dea2bea113a2aef4a3a286b0cba26e8969a26cabc7a241f446a2276adda1f4bb9fa1eef376a1e47dc8a1dc2557a1d170daa1c7457aa1adbec0a175bc17a16d2cf6a15572d8a1334163a108cd0ca1015e81a0ed5da7a0e0b7fda0d78a73a0c38ea9a0be3159a0b16f6ea0b081e5a09bd170a0847593a07952f2a046de269ff445e59feeb7379fbd96909f694e569f609a299f44b9cb9f038ee49f011f099eebf2d69eeaf6fc9ed3849c9ecbb6359eb3fc179eaeee7c9e67564b9e6748aa9e50c8d39e10df939df243c09dc791419da1f4c69d9b16929d9a67d69d810d339d27661b9d07cada
  | 7, 31 => 0xa8436bf6a81a8044a805d1efa8013a22a7c2c3e4a7bc19dba79ea6f1a7805658a758d842a73685c5a72cec05a722514ea6f95514a6f8d173a6f2fa63a6d88981a6cca507a6c76fdaa6c3736ea6b358d3a69c991ea696b92ba68f5a10a661bc90a607888ba5f4b37fa5eb6cada5e847f6a5dc22d1a5d60336a5b4cf1ba5a75ec2a59eca2ea59b5f71a5952451a56d2cf2a50f351ba4fc5c8fa4fbd990a4f9639ea4ebe813a4cc6f53a4bdb3e8a4ad7d65a4a9a0d7a4a0d22aa48ff0baa489b682a44540eda44216cba4354c1ca416a468a3f28165a3f0b3afa3a60ee8a3a0b7b3a388debca37197e3a352e62fa3455637a33f149ba33dbd12a32d6f7da31d8acd
  | 7, 32 => 0xae98964dae8cf3d1ae859567ae7dd036ae6e24baae646f3eae590ff6ae508639ae4e30c3ae431ab3adec3f70adb8de91ad8a3464ad81c19ead6e078dad59cae0ad43b60aad3afae4ad147067acf88030accc93f3acca21fdacc5b278acc01c33acaa6d11ac889ce4ac836450ac785f70ac78316fabf2aad8abb4e7bfabaa2218ab6df7fbab524804ab516f38ab1c23efab0b383fab032519aabbf705aa8536c7aa7a1a40aa5f8795aa5cc3a2aa4ec5d3aa3c426daa379f8caa2a7fb5aa21cd19aa0770f8a9e7cbbaa9e1ed8fa9ca08e8a9a2b29fa9819977a9778667a976f097a9696733a8f3902da8db3e0fa8c88d4da8b963dea8a372c5a8a251a9a87ceec0
  | 7, 33 => 0xb40df883b3fd94b4b3ebb524b3e01a0ab3a47f5fb39da8a4b3907f3db383e35fb37474f3b372dc56b36cedf1b332866eb30586cab2ff7a09b2cdf65eb2c6ca3eb2c22099b29eb14db29d0a1cb27d0642b26b1b06b269c9ebb25afb16b20f4470b1f7ee56b1c4534eb1c0d138b1aef8f0b179642eb16cdeb3b1412985b13dcac1b137981ab1355a57b1326bbfb12fbb00b1118df3b10672d1b0e3f0f6b0cb7730b0b5e838b0817133b07df96eb04d41ecb0322bdeb02c0622b0075598afe6534cafdbea5bafbfd831afb4d351af85acb8af6b4db5af69b0d6af5ec6c2af41865eaf3cffdcaf36d6b0af1f7c2daeeb6771aed19405aec26b37aea8c256aea543ed
  | 7, 34 => 0xb9eb35ceb9e39225b9c3c907b9987634b9941074b98da961b95d1699b9525f95b951cfc5b933891ab918691cb90b9c7bb909df4fb8f9d960b8cec011b8aab136b86385f0b84ddbb1b8315e78b80aaaf4b7efcce7b7dc24cab79f10dfb7916f37b785aa79b75d6e1fb73fc992b73f9930b72b2878b71bb563b708d8bbb6f4e0dab6e88651b6cf62eeb6b71047b69d800cb6990f0cb68a136fb6879fd6b6765dbbb661ac70b615ebb4b615747db60eb3f9b5e9d092b5e449b9b5c20f2fb5bd657fb58cfb0db54b870db54ad7c1b545d6fcb5432e8bb4f94361b4f50a78b4db8e26b4d4921cb4b8cefab49fb06fb4869dbeb47a3ea2b45d6904b452b54fb441637e
  | 7, 35 => 0xbe89482dbe4da411be3f9450be2039e3bdf2b4a1bde65dd3bddeebaebddc8720bdb87d12bdb6a1cfbda10f6fbd9b436fbd899b7abd88adb4bd7e9ccbbd7b8d4ebd745bc1bd5dbff9bd486582bd32a556bd317d16bd03098ebd00778ebcf4f9cdbcb79536bcb682cbbca05f06bc773a7fbc68c692bc4d56a6bc4c0ae9bc3f4445bc36e497bc301668bbbcfb83bbab5610bba8179dbb9ae1a9bb98e0f3bb8fda66bb74ca8dbb68e946bb664befbb5dfbd9bb56b00cbb3e5379bb2f9153bb275565bb0a0b64baab56a6baa795a8ba9c6a48ba62c775ba59d573ba51f888ba4228eaba392a8eba2576dbba248af1ba232ac2ba1e4ec3ba08aac5b9fee845b9fd5139
  | 7, 36 => 0xc29fb517c294a1bbc2631960c23bbc24c23b9c88c23568d1c21cc745c216e4f1c20e010ac20a877cc1fa932bc1e40e58c1daa423c1d3f2c6c1ba6bfdc19dca23c1926f2dc18a17f2c189c5efc1878cdac16842efc11dd1d3c10157adc0d9ecdec0bc5c74c0a307b0c08c12efc07d514fc059a51fc0581890c0425fbec03f7d6fc0264a3cc0223288c020138cc0119060c0007aacbfdcd2e7bfd3c117bfd33750bfcd712fbfc7ce36bfbec5a1bfbdd349bfb56b06bfa53aedbf9c23b7bf98fe51bf94d70fbf85586bbf676b19bf6527b0bf381b23bf35451dbf20820abf1dbb02bf131222bf130ca4befe5a53bef7c53bbee7c9f1bed53ba8bed18d29beb2cb8c
  | 7, 37 => 0xc8b13ea4c8729686c86997edc85b493ac84aa019c838f1fdc824e033c7f6392cc7f41e3cc798569fc78fadd4c7341848c70a4a86c6fe5b40c6dfa679c6d2ae90c6adaf7ec67fb2fdc661a915c6520049c628426cc61d4399c60b1756c5e00035c5cbd7f6c59ef742c582e957c55f1c1dc555401bc553ccb0c5423938c52fa1e6c510325ac4fae84dc4dda7e9c4ce771bc4b1d9e1c4aee91cc4a14887c48eb0c6c48d681ac468935fc45be2bec42b8eb3c40a4645c4023b47c3fb6fddc3df7b91c3df3c3ec3ca1e7fc3948c71c386370bc38613b4c380591bc356ae04c3502930c325bb3ec32243ddc31e8d49c31a205ec2e0f430c2cb518fc2c2a6d0c2b13c75
  | 7, 38 => 0xcd68b001cd57a393cd421f9bcd3b326acd30f890cd2b336ccd1b29c3cd1053fccd0cb243cd0bbd66cd07d2c2cd07bea6ccffe45cccd8c3b0ccd07404cccb6d57ccb8b51acca72090cc8f2236cc8bf9f6cc75b06ecc632164cc5151bccc25657fcc1de430cc0f1307cbf3bafdcbc5b979cbb59a9ecb8d3e15cb7f7110cb78fde4cb708f95cb588b0bcb3f41cccb3a4ad6caffe94bcae5c0d7cacbc0fecab38a4bcaac4db6caa43d1eca8596faca6dbe3cca47d943ca225db3ca134d1aca05abbaca0143c4c9e4618dc9dd8509c9bf5ae3c9b086a7c9a96600c99104f0c9639d1dc95d134ec91faa53c91c7416c904d8d5c8e92d29c8d85e3cc8c0432ac8bc69d8
  | 7, 39 => 0xd20678f1d1f83390d1c2fac1d1c29b77d1c03051d15ec441d149cd7bd13d5026d1230c47d1182d6ad10e6610d1077805d0fa9755d0e0dcc6d0d6667bd0cce073d0bceb80d0a62cefd0a293bed099da89d077a6c5d0730dcad0591c42d053bf5fd01f14b7d01bae82d011a668d00f905bd00c9537cff86900cfcd92e7cfca6067cf8a8d56cf7993a0cf675d50cf65eff8cf45984dcf3ceb89cf3b55c8cf34bbe7cf192697cf115830cefec192cef99e12ceea7d73ced34781cecf33aaceccdb34cec70266ceacf846ce966acece87d5c2ce767b42ce65f8f8ce5549bfce4681b6ce263894ce0882bccdaf422bcd9fe2f0cd9bec3fcd9ac396cd9a1d0fcd7d9df6
  | 7, 40 => 0xd872f843d867da5ed860223fd82fcbb4d8263f99d7d18a5cd7d0c718d79f3fbdd79e119ad797c30bd75ca3cdd716012ed70ea6e5d6e6666cd6e1f73fd6da6e53d6c2b435d677c52bd6760e69d6720974d66a15b7d65c5784d63f47ddd63a557ad628347ad5ea2eccd5e7dd93d5add9b7d5a84b09d56c639dd55ae72cd550f0b9d548cb4dd540cbd5d5234aaad506127cd4e9cbb8d4c7411ed4a586a8d4650acad4619db9d4583859d3fe30cad3f7631cd3f2ed67d3c7c260d37cd6f1d372a609d3511374d342f568d33b514ad339cce6d32da1d6d30857efd30034bed29997c2d292426ad289ce1dd26d7224d26bd728d26afe01d268d45bd2521288d2299723
  | 7, 41 => 0xdf231c2dded2132edec332b6de846b86de747fc7de5be4c6de56e8bbde10f30ade024bd9ddfff954ddfacb29ddf84102dddf12c5dd9ddccddd9b3674dd903fc7dd75adaddd67cdf7dd65eeeedd4b8be9dcf1890adcee4bdcdcccb1cadcc916a8dc6836b3dc56f858dc5526cedc45f8dfdc32dc15dbd3ef26dbb4d08adb8242d1db6e62eddb6da0dfdb5a4484db0a87f7db08a0cedb000984dafdf39cdae05f2cdada47b8dab2f770da97a035da899074da889daada7dff6cda6dce7dda4dfb6cda3939ccda2989a5da1c8aaad9f60420d9ef6688d9dd4635d9a595f5d987838dd97a2677d9630bb3d90f6e84d8ff9db6d8f337a7d8c0278cd8a641d5d887a978
  | 7, 42 => 0xe3ba16eee3b1e176e3acdaf1e3a6afaae3a6a84ae3826ae0e381e2c4e34b63b6e33a8760e3380dcae32e357ce329f155e2d73588e2ca61dde2b74b4ee2aba539e29c05e7e27fb8fce2723e90e2678ee2e259ca91e23aa0dfe20e88aae2049bebe1f0a5ade1ed7347e1d1e6dbe1d17a64e1b3193be1550d5ee14887e3e125e247e111192be10b6430e0f0f0abe0eb44abe0d044f2e0c8dd77e0b51fade09de617e086dfe1e07cf240e06bb316e06310e1e05fbebee04f5267e044ac95e03eb50ae02f8d32e0293862e028eb1ce02165b9dfd0332fdfcc240adfbc0b06dfb6e8fddfb3c1bcdfa72627df8f0e76df76679ddf68896ddf4ec898df453de3df4380a6
  | 7, 43 => 0xe911e123e8da2f4ee87eaf65e879ae0ce8311f5fe82e8dcee825a28ae81ceef4e80b9ab5e7e9872ce7c790dfe7acda2be795200de78dca5ce7813ccbe77da7cde74f5d40e74e5ae4e7487a41e73a82d5e732f800e7267285e71ee173e715c542e70d4b1be709bcbbe6e94ed2e6e65891e6ccec62e6a54cd5e675b20de6755fd3e64136b3e6330d4ae619c6efe607b12ae5d3306de5cda238e5c2b098e5c1c768e5936b51e58f0f64e58afeeee55950e6e54b7ab0e53ee55ce52aa431e51cd5dfe4f90b58e4e2a204e4ccfc19e4b94f4ce4ace7ede497451be46f690ce46323f1e45661c0e43411c7e3f6841fe3f63fbce3f50ff3e3f3342ce3e9fea4e3dac3c7
  | 7, 44 => 0xeef96432eedc4b15ee9c0eacee337455ee203ef3ee1b3d80edfc43caedf74cd4ede01e42edd0c74dedbd6fbaedb7c02fed9b192eed640062ed62298eed53f625ed4f06f5ece679b0ecd6f564ecd0a2fdeca964a9ec9583bfec907bc7ec88f6c0ec8287f7ec7950e4ec75b863ec5713deec1fe157ec162882ec066844ebde7763ebdd0ed1ebdb6968ebdb0ca6ebd30c06ebcf084feb8f6beceb832d11eb7e93e3eb74b190eb4c8d9ceb347997eafc307eeaf586e5eaa42ac9ea887183ea7c94b3ea4ab809ea448a40ea207983ea121aeee9fafa9be9e77241e9ce2bbfe9961835e9928650e9607541e95c5f75e95a5020e94c82dfe9465038e91caa02e91a9ffd
  | 7, 45 => 0xf3eb0177f3e5ef75f3dbeb7df3842b6ff37b3450f37035a1f339fe58f3397c65f31399b1f3046400f303ef82f2d289e8f2d272a2f2b80ca5f2ae8d9ff29fc185f2813e75f268d355f261297bf250e108f23c729ef23789c3f229b053f2287d6df20da063f202129ef2000df8f1de7d4af1dce066f1d1d56ef1bf69b8f1b1323bf1ad6dc6f19adaf3f1903213f150f215f1500ea0f14cf16ef146f9a8f1336189f118976df117938af1069fb9f10102caf0fba43af0f5f767f0bcb441f098e93bf09805a4f07b76c5f070a11ff064aa68f0537673f033f81ef033c1c0f02e2877f025b1fff016a24ef015f3cdf0136945efde4be6ef9b0f98ef7219beef605589
  | 7, 46 => 0xf8950ba9f88619c9f8533437f84e358df847c6c4f8164584f80e601bf80c09cef7fe1ee8f7a9d6f4f7a27831f79b5964f778083ef76ac02ef75ac7daf74f3ac6f73ab5e7f70ad3ebf6ec48bdf6de9f0ff6ac083ef6a9db65f6a352b5f6a04243f6997a93f68958aef6876636f65c5c2ff61b85c1f611ac62f608d64af6061a6cf5f3e0e4f5d854d3f5cedff5f5c559edf5c03968f5b64a3cf58d54e9f56c54baf5693b60f56676caf52f75e0f52c270df511c1acf504aaf8f4f36478f4da78c0f4d74ed4f4d6917df4cca5f4f4932463f484ea1cf47cca0ef469b373f45e3434f4509119f44111d8f43ece86f423dde0f40c5d3cf4008ea7f3f92822f3f80651
  | 7, 47 => 0xfee7e002fed251fbfebea222feb1dc00fea33325fe9e0f6ffe97b16ffe340867fe1b7688fe167909fd6fb3a5fd6b3e49fccbde86fc891bedfc8707b7fc693050fc674350fc5aa4fafc577caefc5598e9fc2e3b2ffbff1d50fbda333ffbd6d0cbfbb607f9fb9d94fafb69beb9fb25c2e8fb05c802fafbcd0afafa2276fae4f45dfad0f147fac54c75fab47c1ffa9fd5b1fa973bbbfa832455fa7f80ebfa721f36fa6b7c8afa64dd17fa43d3a9fa1479f8fa0afde2fa08a6a1f9e42316f9d34529f9c9241bf9c3da17f9b92e39f9ac9b26f9a868b9f998d010f9926147f98e2d96f946f3f9f93a4babf938bc7ef8e5f3e7f8ceb5b9f8ad9a4ff8a6df37f8a22f41
  | 7, 48 => 0xffecae26ffec4cbaffe4d3e8ffce0b9dffcbdee8ff9fc23eff9718dbff905cc3ff8209eeff6854f6ff27a048ff0ebcf0ff0a7895fef671ab
  | 8, 0 => 0xae73bb40add5fc80aca57660ab3dc890a6f2ba00a6d03160a1d3f570a1c270d09ea54f009b3b5a2097fbce309787fa40969b65c088968850840f8b6082676e2081d600007e797a6079f8f70079d7a95077bd6300755f7b7072ee8fc06f8c65406f28f8006ec302b06bedc3f06bbb0640697c5c5067d0ac20640a8a8062d427b05be297105ad804e053731230536905c053550570531325f04c6d9550495e24a0462e5cb0459a41b0438303703b0233a03af7e69038bcbba034096e102fe4b1902f017b002e9c0970264e3e6023f935702141e1801d380ce01cc040501b61bb501a7337401a2052700d09b2200c0526200b8ef42009f20200088e64b0002fecb
  | 8, 1 => 0x157bd6e815680073155b10e1151e2b7914e6ddd81481699e14277d8b141c6c3c13d253a113b7981313aec90f1370d2a5136638d7133a298f1324ade412e1a7e2129a63bd127e7ae21225d94d120454731201838e11ef8f1411e6557a11ae4df011a5bb9a118b5b1a117af57b113fd63d110dbdc71091c72b106eda5d105b2117100666ba0ff3c8a20febee640fdae63e0fb301df0fafedc10fa6dcba0fa6aace0f5defdc0f1884d50f0be6710e0ac7bf0dda92540dcb75420dca5a6d0d9a40730d873f940d7258c50d65267e0d629c640d55534a0cbc791b0c8e22330c46ad8c0c4275ce0c3765b00c359c1e0c3382bf0c1256550c1162510baf37b10b5c89ec
  | 8, 2 => 0x1f7407dc1f6291dd1f6186e71eff685c1e8356941e809a5d1e59ab6c1e4f268e1e1d7cf21dc0b1aa1db929b51d107a491cfee3f11cf219421ceaf93b1cb6841e1cb327381ca598921c9184271c912d731c66f8a91c51b0931c3e87b81c3acdba1c3483d41bb4496e1b8ef7b71b6be99b1b3530a21af3bcb71ac18b061a6a8be61a47fa961a20723219ce66f419b8f13c19b039d219a6a44419a30d121963c57c195bd45d18f368ca18ab08f71899e6d4185bc132183a1b5617f703fd17bdec2f17a3fc61177cdc661769dce21758e01d16fc266416c33a1916bddd6a16974ddc165a4e08163241e316023be415dc5d6b15a422ca1599452d1593709015887434
  | 8, 3 => 0x294aa70a290cf43028f0f19a28c422be2876683928540216284279de28000c8727e23a1127d07af527cc4ad827c4aafa27b1028e272879e22714538a26fa2e8e26b2e66226871ef82665dc682655347c2649b080264451e3260afbe82603421a25df45d125d71d0c25684bdf256278f2254a4cf32540d519253f2be324b8a797241faae123d7dfa923bcefe123b5d79c232f1baf232dff0a22ce8efe22b8c15222a76b3b22a2d1f0228aa12921f77c7221b5e2f821ad83dc219c89f9213668e820e72c4520bea25f20aa089220969f65207963bb206e3b0b204a02df2011c0ce20015b2f1ff97a8d1fc94e3c1fc78f7e1fc63bf11fc202921fc01a201f8e2474
  | 8, 4 => 0x3684346236736ef5366c144b35fadbea35eafd8c35959c18357cd31e357c325734fc116b34ec421c347535df34433e09343ba28233d16db533c6d88a33b99e7d33b987f8335d0d01330e305031e5fcb031c869a131605eab313f270630e4c21b30998aa9309285f8305bde053027ad362ffc96b82f9940a12f3c13a62f15f25f2ec04e8f2ebff71b2ea988cf2e9808942e946ed32e6c38ea2e213d662e0c525c2defb7be2daa357a2d6f2b412ce011202cd037e52c5f5ba42c5c8f612c3362922c08120e2be0aecb2b7eedbf2b787ef62b6b5e552b32fe422acc11962aa6e4902a6dc1992a1d8b2929f2277d29c9ca8d298024ef29692a9029625f922956aa6c
  | 8, 5 => 0x3eef5bb53ee243b93eda10bf3eb485a13e4693043e3c8d8e3e2c57a23e0166703df874043db63b843d9485803d57dec33d35c7273d22ecb93d0d42c93d089e833d021b163cd311d83cb075153c93ff033c51cf7d3c5159973c338e443c312aff3c130ee03c11454e3c06697e3b9a83d83b8ae0e13b1ff75e3afc530f3af97e843ad91ff93a79fe5e3a2347b239f1c40939d8451839d2296b39c56f69394df9c63948e0153914e5b63900804238c7938b38c160e438bbcecd38b3b1e138add83e38a7e687387aa06f3851a43538490b5e3826c65737edd7e837939dfd3791bb1b37748af73759b0fc372fe9a3371c1c5836fccded36d33a7e36bd351a368be4ac
  | 8, 6 => 0x45f7ff9045f05bfb45d76cdb45ab408b45aa940445a2820c4598a2264594a32e450e1ee2450ac7a744f9d4a944e81a6e44e232a544cb313944a2f93e448dd021448cd258442b6de144224d0e4417f59c43942626438bd949433a649d433a06ab42fce28642fad6dc42c294a742c0bdb142a61a3942a12eb3428ae1754278fbf2425c81fe4259bd86424d3e3e4235310f4201827d41f0f98241e372b541cbf1b441c6a3c541c0977641b03c5941a5fa4f4189f7204168cb83413c9dd041330a3040cb239440c3b25640ac12b4406746364057b245402a66b33ff0e56e3fc5b2983fc13f943f807b8f3f660e0f3f54d3ec3f3db45e3f3200143f2b894b3f18ebac
  | 8, 7 => 0x51bef1f051892d0c517c0ae35126c97850e50b9650c9b75650aad10950a16b14508d943e5046fd2a502dd0b44fc9120b4f845e804f7483ad4f6f39334ee501a04e9ca1cd4e97b6024e77a1d64e774b224e16d4b14dfecbb04dee9c0c4dcca4f04d6076734d57216a4d0a8d594ccdc2724c6cefb04c5a8a8d4c1f4a024b8419324b4695994afb43644ad7bf4b4a7fd9964a7f689d4a770fa249f5dbcd49a967774989ad99498044164962fa15493473eb491642ce49121e0c490ff7cc48f6a41747f31c6447f1890d47df6d1f47cba84b479b4b6a47997a83477f4f88476e91e34767e1c24729728b471dc7004701062346e61f9d46d809e946a7c9264658b965
  | 8, 8 => 0x5c3b04d45bfcd5895bf4daf05bc48fba5b8e50d85b55b6fa5b5428265b30c4b95b054fa65af355645ae0f0415aaa406d5a5c19715a3b5b0859f9345959d896f559b83dea59879bba5945210659043ee958cd70345899041158881bd9585c43f0583dc6325811ecd35810134d5806a9ca57e95fc957d9d19157c5166057bad99f577d09cb576717ae56bc9781565fd3e155e6a51855e0e26b55aa53d7559d9d1155733f2954976a0b5496cc41547e6544543f5a0f54394bdb542aa3cd53e96ae553e0f7f253dcd4d753c0165653a579185395007f5300cdad52eeb15852d46cb552abad1452a4c00e52a07ea15289d8bc523db5535230208e521aa4e35200f17d
  | 8, 9 => 0x66eadf3166ea402a66e8704566b910f066a6e74766a6208c668b237f666aef996666a1096636be6e65f8f518659dd5c26571454865603ef26541b366649b5a71649a7c876497d9cc6436cc18642402c56416ca2c63a256b2639547ad62dcf51e62ce076c62915dc8628c90476289cbb762642fbc624f608a622168ff621b66336218ef7661a9103861525b1d613212c861056fd06074954e6069a751604b10675fdb02f65fd71efb5f44d3005f13f9f25f10cacd5edc7b955e77223e5e5dcebc5e577de65e0eebbf5e0357bb5df59ee75de771575de681085dc6304a5da6afb85d565aa75d451d8d5d2c36325cd8eb5b5cc965bc5cbc53255c9aab1a5c4db409
  | 8, 10 => 0x6fab45706f6137856f47d9f56f3fba506f2efeca6f2d95066ef00d056ed852e76eb8e9886eb318436e8bad1b6e8227136e821f106e60fd476e3bcd366dfbdd7f6df9f1116da76bba6d942d026d7ae6776d6e4f056d6569566d4d31cf6d4483516d34cba86c8c1e456c75cd386c6dd70b6c58b0db6c56e7496c09f0f46bfb5a8e6bf6cb7e6bd082dc6bb29be66bac88196b7fdeab6b4f2fea6b4466116b42b8d96b38eebe6b1df6a16b0c749e6b0702946b05fd2d6af65a586aec79e76aad6e616a4266946a178cde6a10bdee69abbfd569933ef56975bc516973324f696cfc64696bfbfe68e27f2568b741ef682e38ef6826e3706812bc09676f472d6738c555
  | 8, 11 => 0x783ed714783d1cad7833460c7815d67d77e48fbc77bd8a8a77b7766c77af294677a4ad28779d2f9777653a5f775adc957749a729773261ad76cb3bfa76b6bb7a76783edb7608f93a75fbd2be75c4f3a2753f76a47520245a7512660f74e9360474e0f48b74b17eb5747e274d747092ad746f7e7d7463c2627421c6fe740a5b5673f9075073bafa4273b6c097739998ff736782797321aa3d731e3f8072e6d0ae72c6d69b727898ab726c2614724724787234858f71faa72171f442c471f1356c71eb9c4a71e316c271d7a16171d1f3dd71cf991b71a3d26e71649e8c7162e0f2714da8e17117c37c70d5c63e70c3a41470ad6ece708896f5708347ff70254bb4
  | 8, 12 => 0x815beeea81478ce38119c1be80efce0080a896298075e2668074a0ce804ad1a080426dff7fcf46657fb1dc527facfbc07f98f3667f5ea3107f3cd2a27f33d4827f1c8de77ec0aad07e8202f17e784afd7e1321787dda74e07dd37d647dce07847dab3e7f7d83de6d7d13646d7d088cc77ce8d3187ccab0bd7c9fb36f7c88e2e17c4219467c112b667be01a067bc2f1937bace4d67baa48dc7b9cd9617b95da117b5ac6f17b34f57f7afc607d7ac31c187aa7d06b7a7e56427a7d31327a7857107a25bdaf7a103a9b7a06445f79fb3f7f79c8023d7998af3e798d684879456d1b793ea3457922e77f78dfc1d3789df292787e1a697875b9b0786a5fa5785d7799
  | 8, 13 => 0x8a85e99d8a6b1b168a667fba8a3ed6548a334a8a8a233f158a22325b8997e52a8957eef6895651fd892e361f88dcf3d288ba222c8874ad41886db65c885e53e08855b5488826568f87e9b46087dfceda87cec44287c508f98777a5bf877216f9876f87a98740567c86975f7a863b7d11862c4713861f698a85ef9b2385e665ff85d00cdd85b5fe138553510a854ae3408547efcd85294c618521dfff84f432d684dc7a9084bf035b84aea70584ad407f84a500a0849e9572846c04d78456359f842fbcb283f83d3c83f34c268398cbc3836f9bb883585d198340458e83326c698331e5a5832916a18280693e823de9e6820bc9be81e41ffc81cecf0781622191
  | 8, 14 => 0x95b6e74395aee668958e27ff958d3e5f955603e2951dc52e95028f0694e1ba9f94ba2b8b94662135945fd2a19449bcf293dae9a8937a988a9362e044930f9eb992f26a8b9237cba59207ec7791f4ad5b91e78af391dec2cd91cd7ff191c1a3dc91ae6ec291ad4cf190f6e87c90ea588b9063d43f9000bcbb8ef8460f8ec9ca828ebf090a8eaa15048e71fae18e53a9528e5297e38e25e7bf8ddaf89f8dcbe8ee8dade4aa8da2f39b8d27605e8c80a6cf8c7931838c6844898c546d388c4b78668c40eab28c2c44368c1967b38bd084208bb51b4c8baae22f8baa686f8b99ca218b999d1e8b95cce18b948ef68b2e97008b1624028b0c6de98b02e5ac8ae2a673
  | 8, 15 => 0xa0b081e5a09f0737a07f6a58a039a0dda0303c2ea019d9e09feeb7379fca57c29fb1a46f9f7dff4b9f7c1c699f50d9fc9efb2e759edd59419ec7c90e9e9ac6b69e96a96b9e19430a9df00ea39dead8ec9de1783d9dbe89b49da1f4c69d9ebedb9d92bebe9d7ffd669cdc78079cd1c0409ca0bea69c24836b9bf05d9b9be3c1af9be23c5a9ba3ffcb9ad1de1a9a6a51029a5b24e69a465f289a3b18819a1d798899de575d99c9ef3599690c27993b55c49935b427991faec398f180ca98ce8df498aa0d18980cedb79809e21f97e0557897b4e92897888bc997823faa9743f3f397146e8596a428499692c3209680bfcd960457dd95febf9e95d8b57895d48ed2
  | 8, 16 => 0xaade99a3aad809adaabbf705aaa3413aaa9a885daa611753aa441ed4aa40e17aaa0770f8a9fbf42ca9d4ec07a9b017b9a986e509a9844540a94cbe08a9187f5ca911288da8f215aaa8f0b6b6a8c32da7a81a8044a818c5dda7e35b86a7bc19dba7a77b27a79933baa75e147ca70c733da70ba062a6ef72ada6ef3715a6de0a8ca69474b9a69264aaa67e4b98a5e11150a5d692a9a5bdd3e4a59cde46a536c01ea51c28caa50b2a7ba5041e50a4f94e22a4e69a83a4bc9dbba49ad663a4354c1ca40fc583a3da2136a3ad2474a38c99e0a3674c38a2f2fe7aa2da584fa2a9554ca26cabc7a2399747a1e47dc8a1cb34efa1ca04dba19479bda151461ea0be3159
  | 8, 17 => 0xb3e76d06b3e2f7ccb3a98756b3a28e7eb385e789b3462f17b3311d88b32e06b0b32c30ffb32a467bb30dacadb2c60b39b2bf8df0b264c8b9b2516bb9b1dcc42bb1d88b56b179642eb16cdeb3b160be03b14d5b63b12fbb00b0f45630b0e75b2db0bdc282b0b5f44fb08cac6eb0506b23b04d41ecb000fe5eaff76a8eafea2aeaafc56f86afc35fa4afb99b13afb92e9caf4bd447af064ccbaebdecf8aea8c256ae83be7fae6e9419ae6e6326ae52693eae2016dbae1f14f6adecd830ada90f42ada18252ad9de8ddad79806ead771e5cad4e2ec2acc446ebac766ba3abadb375ab896928ab866158ab7f2d4bab7818abab763a97ab032519ab01e554aafab23c
  | 8, 18 => 0xbf131222bede7e32bed6d0d7be9ab23abe6b89babe5f4f32be4a352fbe44fd28be3f9450be2a0786be270861be1400ffbdfe1b49bde4decebdb6a1cfbda7921ebd7b7e19bd3671dfbcf4f9cdbcdf1a34bcd8cef2bc48a66fbc16261bbbd8fd5cbbc30ee2bb6926e2bb520fe4bb275565bafcd157bae3bd71bacb8b98bac3b7d0baa608dbbaa03fdbba8f215cba63bd13ba59d573ba1a81dcb9f9b62fb8faaaa9b8ba4f3cb8aa8d41b89c897bb884093cb80aaaf4b7fe2c5db7ee72f3b7d5b8d2b6cf62eeb6a3d870b6a3c01db69d800cb687031bb6811f0cb6748299b615747db5fb12bab5e5e840b5b7063eb583e091b56d423bb5647040b4ef796eb47ad9ee
  | 8, 19 => 0xc8d8b0cfc8aa3724c84f841ac7fc9c00c7ce2dc4c7bb1180c7a1cec6c77faef7c75a1080c7596ef3c744ae60c6b8c54ec6b07c4ec6adaf7ec6738c88c63ad008c633e951c60a83f9c5d010efc5619111c53c11cec522e571c4fae84dc4f94da9c4dda7e9c4bfe976c4b59df1c48db83ac4789cdcc4487dfac441ca65c423fdbbc40a4645c3f3a7efc3df3c3ec3a8823fc3948c71c374086dc33eb8fbc31b2607c294a1bbc21fc73bc1ff08d2c1f3b1d3c1d3af03c1b3713dc18254a1c13c28fbc118a86fc0d291acc0d07bbfc0bc5c74c083655fc0767496c0581890c050604fbfd3c117bfc9043fbfc6a140bf74a209bf67fc7cbf4b0a33bf1f469abf1dbb02
  | 8, 20 => 0xd50b5b2bd5023fb6d4f3b7fcd4b1a816d4386f17d43799a7d3ed91dfd3e1292ed3df66cdd3d138fbd3b0228ad3670d93d333226fd32fe24ed31c2728d2b856f1d2b24dc2d2960bd9d2624941d22a1fc3d1c7619dd1accaf6d166a199d15724d4d155d137d0f623e0d0dd81f2d0c376f0d0a62cefd07ab067d039d6f1d01bdecccfd176d8cfc00ff9cfa00f99cf5997f8cf1ca107cee49b55ce8821c6cd416eb1ccb940b2ccb82137cc5331d2cc032ac0cbc795b8cba323f1cb657fe8cb618d34cb4bade5cb456df5cb091a33caecedb4cacf0c23ca68e9cbca515fa2ca464b2fc9fce1fbc9dd8509c9ada6efc9a1d8bcc95d134ec94b24a8c907e7dbc8fbb0ac
  | 8, 21 => 0xdd4719dddcf289cbdce0cfebdccb55d9dca9067fdc9f585ddc79141ddc344077dbf474a5dbf14eb3dbbcb51adba5b45bdb6e0992db567218db247441db1daba8dad83359daa9da22da899074da776086da514801da4dfb6cda2989a5da0843ead9e7f2e8d9d79d5cd9c91a02d9973b54d978ee12d9735368d96f66e0d906ad7ed8a14b62d87e7f7fd86a1bc3d860223fd85e67d8d8283e70d819fe37d8043741d7e8f97ed7ded5b5d7db514ad7d9dc6cd7d18a5cd787700bd762f5c0d72badebd70ad9f0d6d806a5d6760e69d66c9d4ad65d2d27d6589b09d6560a9dd645ccdad64196dcd628347ad5dfd4a7d5dcbe3dd5bd9edbd5788776d55ae72cd5312454
  | 8, 22 => 0xe6904753e685abd0e65be4f4e65b1678e6466259e640b4b5e5dfec0ce578dcc9e5732ee5e50166f0e4dc876ae47d89cee46f690ce46323f1e43cabd1e3ff85ffe3f6aa71e39585e7e362a314e34b63b6e3380dcae310e216e2e6c1cbe2d82c96e2ca8c61e2b78cdde2b74b4ee2a3e031e29c05e7e273f793e2678ee2e254801de236bb04e213e5e4e1ed7347e19f4c4be1295fa0e0a9ae3ae0a53bbee06bb316e0405ea9e03fbb9ee03f6b70e0293862e0262f33e018c0e4dfdc36ebdfd8c258dfc83041dfb587fedfa7ebd8df954443df0a183ddef5211bde7d95bede1a834ade05faadddfc2243ddf76ac5ddba4ae3dda306bbdd903fc7dd84b872dd5ebe0f
  | 8, 23 => 0xf042e7e8f0424665f033c1c0f025b1fff0196312f0138211efe444b9efcda6e5efc7662def58b41def566a9aeee05435ee7ccbaaee3af862ee197f74ee09cad8ee03fbe9edfc43caeded3419ed9dc1b1ed8f4ca4ed6964a5ed4f06f5ed357697ed1d5fccecd3cc46ec8287f7ec5c414aec3a2824ec06abfdebdb6968ebbbeb06eb7e93e3eb768b55eb467cc2eb27942aeb0bfb93eae673edea9f776eea97ee80ea9598f4ea7be90bea52d8c3ea424883e9f810e4e9d490a2e9c16110e93224d9e8ddcfc9e86a22eae8071f8ce8010082e7f43b8be7e9872ce7b16202e71d1baae71504e9e709f652e700806ce6f9510ce6f89a5ce6e5ef06e6e32207e6c3545e
  | 8, 24 => 0xf8ce4b10f89da6fef88171faf847c6c4f83e70c9f8376d7af80e601bf7f0a1a8f7e65623f76c8aebf6ecd2f7f6a96a58f69fa519f69b4425f6876636f66dc2cef6368a68f6131626f611ac62f60f9281f5c559edf5b1ca83f57f0010f56c54baf539e004f52349e4f504aaf8f5046735f4f26090f4c3a77ef4876c60f45a1dd8f42bf253f424de39f418e304f3fd5a38f3e7ffedf3b92da3f39d169af37b3450f37035a1f341a1dcf339fe58f303ef82f2da43b6f2c31185f268d355f26155bff24a356ef2287d6df1ea3c02f1d8ddadf15ca4c9f15abfb8f150f215f11833a7f109c26af102de84f0fba43af0dc6f23f0c095ccf07a57b0f06a2b5df059d3ad
  | 8, 25 => 0xffa40342ff8209eeff273167ff024ea3ff00bd64fef671abfedc36b0fe8cda03fe82ca5bfe167909fddaebfffdc805a7fdc316c6fdba7e16fcfdc332fccfbcc9fcb1e6cdfc89b7c2fc2c68defc242765fc122c65fbb39a88fba742b4fb557e15fb194754fabbf999fa793df5fa77d78efa0bb6a4f9dd918df9926147f92b6a14f918fb9ff8efd91ff8e149ca
  | 9, 0 => 0xfc2c68def7f0a1a8f5c559edf15abfb8f025b1ffedfc43cae9d490a2e19f4c4bdce0cfebdad83359d3b0228ad0c376f0c3948c71c0581890be5f4f32bdb6a1cfbaa03fdbb7d5b8d2afb99b13ada90f42a9fbf42ca59cde46a09f07379cdc780798ce8df490f6e87c8ebf090a8ddaf89f861f698a7afc607d783ed71477bd8a8a74e0f48b5bf4daf05b30c4b95aaa406d5899041157e95fc9565fd3e152a4c00e5230208e4ee501a04e9ca1cd4962fa15438bd9493cb0751537939dfd35959c1833b99e7d2c5f5ba42b787ef62a1d8b29260afbe821ad83dc1cf21942151e2b791225d94d11ae4df00dda92540c3765b00baf37b10697c5c5
  | 10, 0 => 0x8ddaf89f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa00000000000000005555555555555555000000000000000055555555000000000000000000000000333333333333333300000000000000000f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ff00000000000000000000ffff0000ffff000000000000000000000000ffffffff
  | 0, 1 => 0xffff00000000ffffffff000000000000ffff000000000000ffff0000000000000000ffffffffffffffff0000000000000000ffffffff000000000000000000000000ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f00000000000000000cccccccccccccccc
  | 0, 2 => 0x555555555555555555555555000000005555555500000000ffffffff000000005555555500000000555555550000000033ff33ff0000000033ff33ff00000000333333330000000033333333000000000f0f0f0f00000000ffffffff000000000f0f0f0f000000000f0f0f0f0000000000ff00ff0000000000ff00ff
  | 0, 3 => 0xffffffff000000000000000000000000ffffff0000000000ffffff0000000000ffff000000000000ffff000000000000ffccffcc00000000ffccffcc00000000ff00ff0000000000ff00ff0000000000f0f0f0f000000000f0f0f0f000000000cccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa
  | 0, 4 => 0xa0a00000a0a00000a0a00000a0a00000505000005050000050500000505000000ffffffffff000000ffffffffff000000ff000000ff00ff00ff00ff00ff000000ff000000ff000000ff000000ff00000000ffffffffffffffffffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ffffffff
  | 0, 5 => 0x333300003333000033330000333300000fff00000fff00000fff00000fff00000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0000ffff0000ffff00000f0f00000f0f00000fff00000fff00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000000000000000
  | 0, 6 => 0x5555ffffffff00005555ffffffff000055555555555500005555555555550000555500005555ffffffffffffffff0000555500005555555555555555555500005555000055550000ffff0000ffff000055550000555500005555000055550000555500005555000000000000000000003333000033333333333333333333
  | 0, 7 => 0xf0f00000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f00000cccc0000cccccccccccccccccccc0000cccc0000cccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000000000000000
  | 0, 8 => 0xffff0000ffff0000ffff000000000000ffff0000ffff00000000000000000000ffff00000000ffffffff000000000000ffff000000000000ffff000000000000ff000000ff00ff00ff00ff00ff000000ff000000ff000000ff000000ff000000fafa0000fafa0000fafa0000fafa0000f0f0f0f0f0f00000f0f0f0f0f0f0
  | 0, 9 => 0xf000f000f000f00ff00ff00ff00ff000f000f000f000f000f000f000f000f0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffff00000000ffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff00000000ffff0000ffff0000ffffffffffff0000ffff0000ffff0000ffff0000ffff
  | 0, 10 => 0x33557700335577003355770033557700333333003333330033333300333333003300ff003300ff003300ff003300ff00330033ffffffff00330033ffffffff003300333333333300330033333333330033003300330033333333333333333300330033003300330033003300330033000f0f0f000f0f0f000f0f0f000f0f0f
  | 0, 11 => 0xcc00cc00cc00cc00cc00cc00cc00cc00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa00555555005555550055555500555555005500555555555500550055555555550055005500550055555555555555555500550055005500550055005500550055
  | 0, 12 => 0xff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000000000ff00ff0000000000ff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000f000f000f000f000f000f000f000f000cccccc00cccccc00cccccc00cccccc00cc00cccccccccc00cc00cccccccccc00cc00cc00cc00cccccccccccccccccc
  | 0, 13 => 0xff00ffff00ff0000ff00ffff00ff0000ff00ff55ff55ff00ff00ff55ff55ff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff0000000000000000
  | 0, 14 => 0x303333303033333030333330303333303030f0f03030f0f03030f0f03030f0f03030303333333330303030333333333030303030303030333333333333333330303030303030303030303030303030300ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffff0000ffff0000ff00ffffffffff00ff00ffffffffff
  | 0, 15 => 0x505050505050505ffffffffffffffff0505050505050505555555555555555505050505050505050f0f0f0f0f0f0f0f050505050505050505050505050505050505050505050505000000000000000003ff03ff03ff03ff03ff03ff03ff03ff03330333033303330333033303330333030f030f030f030f030f030f030f030f
  | 1, 0 => 0xa0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000000000000000055505550555055505550555055505550505555505055555050555550505555505050f0f05050f0f05050f0f05050f0f05050505555555550505050555555555050505050f0f0f0f050505050f0f0f0f
  | 1, 1 => 0xf000f000f000f00ff00ff00ff00ff000f000f000f000f000f000f000f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0ccccccccccccccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa
  | 1, 2 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f00000000000000000f0f0f0f00000000ffffffff000000000f0f0f0f000000000f0f0f0f000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f0000ffff0000ffff00000f0f00000f0f00000f0f00000f0f0000
  | 1, 3 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 1, 4 => 0xf0fffff0f0fffff0f0fffff0f0fffff0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f
  | 1, 5 => 0x111111113333333311111111333333331111111111111111555555555555555511111111111111113333333333333333111111111111111111111111111111110fff0fff0fff0fff0fff0fff0fff0fff0fff00000fff00000fff00000fff00000ff00ff00ff00ff00ff00ff00ff00ff00f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f
  | 1, 6 => 0x222222222222222222222222222222221f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f151515151515151515151515151515151313131313131313131313131313131311551155115511551155115511551155113311331133113311331133113311331111555511115555111155551111555511113333111133331111333311113333
  | 1, 7 => 0x33332222333322223333222233332222333300003333000033330000333300003300ff003300ff003300ff003300ff00330033003300330033003300330033003030f0f03030f0f03030f0f03030f0f0303030303030303030303030303030302a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2222aaaa2222aaaa2222aaaa2222aaaa
  | 1, 8 => 0x3333333333333333333333330000000033333333333333333333000033330000333333333333333333003300330033003333333333333333000000000000000033333333333300003333333333330000333333332222222233333333222222223333333300000000333333330000000033333300333333003333330033333300
  | 1, 9 => 0x3333333333ff33ff3333333333ff33ff3333333333333333ffffffffffffffff3333333333333333cccccccccccccccc33333333333333337777777777777777333333333333333333ff33ff33ff33ff33333333333333333333ffff3333ffff333333333333333333333333ffffffff33333333333333333333333333333333
  | 1, 10 => 0x333f333f333f333f333f333f333f333f3333ffff3333ffff3333ffff3333ffff3333cccc3333cccc3333cccc3333cccc33337777333377773333777733337777333333ff333333ff333333ff333333ff33333333ffffffff33333333ffffffff33333333cccccccc33333333cccccccc33333333777777773333333377777777
  | 1, 11 => 0x44cc44cc44cc44cc44cc44cc44cc44cc444444444444444444444444444444443f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3737373737373737373737373737373733ff33ff33ff33ff33ff33ff33ff33ff33cc33cc33cc33cc33cc33cc33cc33cc33773377337733773377337733773377
  | 1, 12 => 0x5555555500000000555555550000000055555500555555005555550055555500555550505555505055555050555550505555000055550000555500005555000055445544554455445544554455445544550055005500550055005500550055005050f0f05050f0f05050f0f05050f0f050505050505050505050505050505050
  | 1, 13 => 0x555555555555555550505050505050505555555555555555444444444444444455555555555555550000000000000000555555555555000055555555555500005555555555005500555555555500550055555555505050505555555550505050555555554444444455555555444444445555555500000000ffffffff00000000
  | 1, 14 => 0x55555555555555555f5f5f5f5f5f5f5f555555555555555555ff55ff55ff55ff55555555555555555555ffff5555ffff555555555555555555555555ffffffff55555555555555555555555555555555555555555555555555555555000000005555555555555555555500005555000055555555555555555500550055005500
  | 1, 15 => 0x55555555aaaaaaaa55555555aaaaaaaa55555555777777775555555577777777555555555f5f5f5f555555555f5f5f5f5555555555ff55ff5555555555ff55ff555555555555ffff555555555555ffff5555555555555555ffffffffffffffff5555555555555555aaaaaaaaaaaaaaaa55555555555555557777777777777777
  | 2, 0 => 0x55aa55aa55aa55aa55aa55aa55aa55aa55775577557755775577557755775577555f555f555f555f555f555f555f555f5555ffff5555ffff5555ffff5555ffff5555aaaa5555aaaa5555aaaa5555aaaa5555777755557777555577775555777755555f5f55555f5f55555f5f55555f5f55555555ffffffff55555555ffffffff
  | 2, 1 => 0x77ff77ff77ff77ff77ff77ff77ff77ff7777777777777777777777777777777777777777000000007777777700000000666666666666666666666666666666665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5757575757575757575757575757575755ff55ff55ff55ff55ff55ff55ff55ff
  | 2, 2 => 0x88888888aaaaaaaa88888888aaaaaaaa8888888888888888cccccccccccccccc888888888888888888888888888888888888888888888888000000000000000088888888000000008888888800000000888800008888000088880000888800008800880088008800880088008800880080808080808080808080808080808080
  | 2, 3 => 0xa0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000a0a00000a0a00000a0a00000a0a00000a000a000a000a000a000a000a000a000999999999999999999999999999999998a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a88cc88cc88cc88cc88cc88cc88cc88cc8888aaaa8888aaaa8888aaaa8888aaaa
  | 2, 4 => 0xaa00aa00aa00aa000000000000000000aa00aa0000000000aa00aa0000000000aa000000aa000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 2, 5 => 0xaa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa00aa00aa88aa88aa88aa888888888888888888aa88aa88aa88aa880000000000000000aa55aa55aa55aa55aa55aa55aa55aa55aa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aa00aa00aa00aa00aa00aa00
  | 2, 6 => 0xaaaa5555aaaa5555aaaa5555aaaa5555aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa00000000000000000000aaaa000000000000aaaa000000000000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa88aa88aa88aa88ffccffccffccffcc
  | 2, 7 => 0xaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa000000000000000000000000aaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa8888aaaa8888
  | 2, 8 => 0xaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaa88aa88aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa55555555
  | 2, 9 => 0xaaaaaaaaaaaaaaaa8888000088880000aaaaaaaaaaaaaaaa8800880088008800aaaaaaaaaaaaaaaa8080808080808080aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa0000aaaa0000aaaa
  | 2, 10 => 0xaaaaaaaaaaaaaaaaaa000000aa000000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa0a0a0a000000000aaaaaaaaaaaaaaaaa0a00000a0a00000aaaaaaaaaaaaaaaaa000a000a000a000aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa8888888800000000
  | 2, 11 => 0xaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa000000000000aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaaaaaaaaaaaaaaaaa88aa88aa88aa88aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa0000000000
  | 2, 12 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaa88888888aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00
  | 2, 13 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 2, 14 => 0xaaaaffffaaaaffffaaaaffffaaaaffffaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 2, 15 => 0xafafaaaaafafaaaaafafaaaaafafaaaaafaf0f0fafaf0f0fafaf0f0fafaf0f0faaffaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaffaaaaaaffaaaaaaffaaaaaafaaafaaafaaafaaafaaafaaafaaafaaabbaabbaabbaabbaabbaabbaabbaabbaabbaabbaabbaabb0033003300330033aabbaabbaabbaabb0000000000000000
  | 3, 0 => 0xbbbbbbbbbbbbbbbb3333333333333333bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaabbbb3333bbbb3333bbbb3333bbbb3333bb33bb33bb33bb33bb33bb33bb33bb33babababababababababababababababab3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3afafafafafafafafafafafafafafafaf
  | 3, 1 => 0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000c0c0c0c000000000c0c0c0c000000000c0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
  | 3, 2 => 0xcc88cc88cc88cc88cc88cc88cc88cc88cc33cc33cc33cc33cc33cc33cc33cc33cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000000000000000cc00cc0000000000cc00cc0000000000cc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 3, 3 => 0xcccc888888888888cccc888888888888cccc3333cccc3333cccc3333cccc3333cccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc00cccccc00cccccc00cccccc00cccccc0000cccc0000cccc0000cccc0000cccc0000cccc00000000000000000000cccc000000000000cccc000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 3, 4 => 0xcccccccc00000000cccccccc00000000cccccccc000000000000000000000000cccccc88cccccc88cccccc88cccccc88cccccc00cccccc00cccccc00cccccc00ccccc8c8ccccc8c8ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc8888cccc8888cccc8888cccc0000cccc0000
  | 3, 5 => 0xccccccccc8c8c8c8ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc88888888cccccccc88888888cccccccc88888888cccccccc00000000cccccccc33333333cccccccc33333333cccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc00cc00cccccccccc00cc00cccccccccc0000cccccccccccc0000cccc
  | 3, 6 => 0xcccccccccccccccc8888888888888888cccccccccccccccc3333333333333333cccccccccccccccc00cc00cc00cc00cccccccccccccccccc0000000000000000cccccccccccc8888cccccccccccc8888cccccccccccc0000cccccccccccc0000cccccccccc88cc88cccccccccc88cc88cccccccccc00cc00cccccccccc00cc00
  | 3, 7 => 0xcccccccccccccccccccccccc00000000cccccccccccccccccccccc00cccccc00ccccccccccccccccccccc0c0ccccc0c0cccccccccccccccccccc8888cccc8888cccccccccccccccccccc0000cccc0000cccccccccccccccccccc000000000000cccccccccccccccccc00cc00cc00cc00ccccccccccccccccc0c0c0c0c0c0c0c0
  | 3, 8 => 0xccccccccccccccccffccffccffccffccccccccccccccccccccccffffccccffffccccccccccccccccccccccccffffffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000cccccccccccccccccccccccccc00cc00ccccccccccccccccccccccccc0c0c0c0cccccccccccccccccccccccc88888888
  | 3, 9 => 0xccccfcfcccccfcfcccccfcfcccccfcfcccccddddccccddddccccddddccccddddccccccccffffffffccccccccffffffffccccccccffffccccccccccccffffccccccccccccffccffccccccccccffccffccccccccccfcfcfcfcccccccccfcfcfcfcccccccccddddddddccccccccddddddddccccccccccccccccffffffffffffffff
  | 3, 10 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0000cfcf0000cfcf0000cfcf0000cfcccfcccfcccfcccfcccfcccfcccfccccffccffccffccffccffccffccffccffccff00ffccff00ffccff00ffccff00ffccccffffccccffffccccffffccccffffccccffccccccffccccccffccccccffcc
  | 3, 11 => 0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ddddddddddddddddddddddddddddddddddddddddddddddddccccccccccccccccdddddddddddddddd5555555555555555dddd5555dddd5555dddd5555dddd5555ddccddccddccddccddccddccddccddccd5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5
  | 3, 12 => 0xececececececececcccccccccccccccceccceccceccceccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0eaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaeaeaeaeaeaeaeaea0000000000000000eaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaa
  | 3, 13 => 0xeecceecccccccccceecceecccccccccceecccccceecccccceecccccceecccccceeccaa88eeccaa88eeccaa88eeccaa88eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ee00ee00ee00ee00ecececececececececececececececec
  | 3, 14 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaacccc0000cccc0000eeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaeeeeaaaaeeeeaaaa0000000000000000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000eeee0000eecceecceecceecceecceecceecceecceecceecceecceecccccccccccccccccc
  | 3, 15 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeecccccccceeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee00000000eeeeeaeaeeeeeaeaeeeeeaeaeeeeeaeaeeeecccceeeecccceeeecccceeeecccceeeecccceeeecccccccccccccccccccc
  | 4, 0 => 0xf000fffff000fffff000fffff000fffff000f0f0f000f0f0f000f0f0f000f0f0f000f000f000f000f000f000f000f000f000f000f000f0000000000000000000f000f00000000000f000f00000000000f0000000f0000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccccccccccccc
  | 4, 1 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00000f0f00000f0f00000f0f00000f0f00000f0f000000000000000000000f0f0000000000000f0f0000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff00ff00ff00ff00f
  | 4, 2 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000000000000f0f0f000f0f0f000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 4, 3 => 0xf0f0f0f0f0f0f0f0f000f00000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0f000f000
  | 4, 4 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f000f000f000f000
  | 4, 5 => 0xf0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 4, 6 => 0xf0fff0fff0fff0ff00ff00ff00ff00fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000fffff0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000ffffffff
  | 4, 7 => 0xf555f555f555f555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f33333333333333333f3f3f3f333333333f3f3f3f333333333f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f33333f3f33333f3f33333f3f33333f333f333f333f333f333f333f333f333f0fff0fff0fff0fff0fff0fff0fff0ff
  | 4, 8 => 0xf5f5f5f5f5f5f5f5fffffffffffffffff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f55555555555555555f5f5f5f5f5f5f5f50000000000000000f5f5f5f555555555f5f5f5f555555555f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f55555f5f55555f5f55555f5f55555
  | 4, 9 => 0xfaaafaaafaaafaaaaaaaaaaaaaaaaaaafaaafaaafaaafaaa0000000000000000faaafaaaaaaaaaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0f8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0
  | 4, 10 => 0xfaf8faf8faf8faf8f0f0f0f0f0f0f0f0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0f0f0f0f0f0f0f0f0faf0f0f0faf0f0f0faf0f0f0faf0f0f0faeafaeafaeafaeafaeafaeafaeafaeafac8fac8fac8fac8fac8fac8fac8fac8faaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaaf000f000f000f000
  | 4, 11 => 0xfafaeaeafafaeaeafafaeaeafafaeaeafafaaaaafafaaaaafafaaaaafafaaaaafafaaaaafafaaaaaf0f00000f0f00000fafaaaaafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaa0000000000000000fafaaaaaaaaaaaaafafaaaaaaaaaaaaafafa0000fafa0000fafa0000fafa0000faf8faf8faf8faf8faf8faf8faf8faf8
  | 4, 12 => 0xfafafafaaaaaaaaaf0f0f0f000000000fafafafaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaa0000000000000000fafafafa00000000fafafafa00000000fafafaaafafafaaafafafaaafafafaaafafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0f0f0f0f0fafaf0f0f0f0f0f0fafaf0f0f0f0f0f0
  | 4, 13 => 0xfafafafafafafafac8c8c8c8c8c8c8c8fafafafafafafafaaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000fafafafafafaaaaafafafafafafaaaaafafafafafaaafaaafafafafafaaafaaafafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaeaeaeaeafafafafaeaeaeaeafafafafaaaaaaaaafafafafaaaaaaaaa
  | 4, 14 => 0xfafafafafafafafafafaaaaafafaaaaafafafafafafafafafafa0000fafa0000fafafafafafafafafaf0faf0faf0faf0fafafafafafafafafaaafaaafaaafaaafafafafafafafafafa00fa00fa00fa00fafafafafafafafaf8f8f8f8f8f8f8f8fafafafafafafafaf0f0f0f0f0f0f0f0fafafafafafafafaeaeaeaeaeaeaeaea
  | 4, 15 => 0xfcccccccfcccccccfcccccccfcccccccfc00fc00fc00fc00fc00fc00fc00fc00fafafafafafafafafffffffffffffffffafafafafafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0fafafafafafafafafafafafaaaaaaaaafafafafafafafafafafafafa00000000fafafafafafafafafafaf0f0fafaf0f0
  | 5, 0 => 0xfcfcccccfcfcccccfcfcccccfcfcccccfcfcccccfcfcccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccfcccfcccccccccccfcccfccccccccccc
  | 5, 1 => 0xfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfcccccccccccccccccccccccccfcfcfcfc00000000fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0
  | 5, 2 => 0xfefefafafefefafafefefafafefefafafefef0f0fefef0f0fefef0f0fefef0f0fefeaaaafefeaaaafefeaaaafefeaaaafeccfeccfeccfeccfeccfeccfeccfeccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccfcccfcccfcccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfccccccccccccccccc
  | 5, 3 => 0xff00f00000000000ff00f00000000000ff00cc00ff00cc00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff00aa00ff0000ffff0000ffff0000ffff0000ffff000000ff000000ff000000ff000000ff000000ff0000000000000000000000ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefe
  | 5, 4 => 0xff00ff0033003300ff00ff0033003300ff00ff000f000f00ff00ff000f000f00ff00ff0000ff00ffff00ff0000ff00ffff00ff000000ff00ff00ff000000ff00ff00ff0000000000ffffffff00000000ff00ff0000000000ff00ff0000000000ff00ff00000000000000000000000000ff00f000ff00f000ff00f000ff00f000
  | 5, 5 => 0xff00ff00ff00aa00ff00ff00ff00aa00ff00ff00ff000000ff00ff00ff000000ff00ff00fa00fa00ff00ff00fa00fa00ff00ff00f000f000ff00ff00f000f000ff00ff00ee00ee00ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000000000
  | 5, 6 => 0xff00ff00ff00ff00ff00f000ff00f000ff00ff00ff00ff00ff00f00000000000ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff000000000000000000
  | 5, 7 => 0xff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00ff00ff00f000f000ff00ff00ff00ff00ff00ff00cc00cc00ff00ff00ff00ff00ff00ff00aa00aa00ff00ff00ff00ff00ff00ff0000000000
  | 5, 8 => 0xff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff00ffffff00ffffff00ffffff00ffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffff00ff00ff00ffffff00ff00ff00fff0fff0ff00ff00fff0fff0ff00ff00ffccffccff00ff00ffccffccff00ff00ff55ff55ff00ff00ff55ff55
  | 5, 9 => 0xff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff555555555555555555ff55ff5555555555ff55ff5555555555ff555555ff555555ff555555ff555555ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff333333333333333333ff33ff3333333333ff33ff3333333333ff333333ff333333ff333333ff333333
  | 5, 10 => 0xffaaaaaaffaaaaaa0000000000000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff00ff00ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff00ff00ff00ff00ff88ff00ff88ff00ff88ff00ff88ff00
  | 5, 11 => 0xffaaffaaaaaaaaaa0000000000000000ffaaffaa00000000ffaaffaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ff00ff00ffaafaaaffaafaaaffaafaaaffaafaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaff000000ff000000ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa
  | 5, 12 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffaaffaaffaaaaaaffaaffaaffaaaaaaffaaffaaff00ff00ffaaffaaff00ff00ffaaffaafaaafaaaffaaffaafaaafaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaff00ff0000000000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 5, 13 => 0xffccaa88ffccaa88cccc8888cccc8888ffccaa88aa88aa88ffccaa88aa88aa88ffcc0000ffcc0000ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff00ff00ffc0ff00ffc0ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00
  | 5, 14 => 0xffccfcccffccfcccffccfcccffccfcccffccfac8ffccfac8ffccfac8ffccfac8ffcceeccffcceeccffcceeccffcceeccffccccccffccccccffccccccffccccccffccccccffccccccccccccccccccccccffccccccccccccccffccccccccccccccffccaa88ffccaa88ffccaa88ffccaa88ffccaa88ffccaa88ffcc0000ffcc0000
  | 5, 15 => 0xffccff88ffccff88ffccff00ffccff00ffccff88aa88aa88ffccff88aa88aa88ffccff88aa88aa88ffccff0000000000ffccff00ffccff00ffccff00ffccff00ffccff00ffccff00ffccf000ffccf000ffccff00ffccff00ff00ff00ff00ff00ffccff00ff00ff00ffccff00ff00ff00ffccff0000000000ffccff0000000000
  | 6, 0 => 0xffccffccfcccfcccffccffccfcccfcccffccffcceecceeccffccffcceecceeccffccffccccccccccffccffccccccccccffccffccccccccccccccccccccccccccffccffccaa88aa88ffccffccaa88aa88ffccffccaa88aa88ffccffcc00000000ffccffcc00000000ffccffcc00000000ffccff88ffccff88ffccff88ffccff88
  | 6, 1 => 0xffccffccffccffccff00ff00ff00ff00ffccffccffccffccfcccfcccfcccfcccffccffccffccffcceecceecceecceeccffccffccffccffccccccccccccccccccffccffccffccffcc0000000000000000ffccffccffccccccffccffccffccccccffccffccff88ff88ffccffccff88ff88ffccffccff00ff00ffccffccff00ff00
  | 6, 2 => 0xffccffccffccffccffccffccccccccccffccffccffccffccffccffcc00000000ffccffccffccffccffccff00ffccff00ffccffccffccffccffccfcccffccfcccffccffccffccffccffccf0c0ffccf0c0ffccffccffccffccffccccccffccccccffccffccffccffccffcc0000ffcc0000ffccffccffccffccffcc000000000000
  | 6, 3 => 0xfff0f0f0fff0f0f0f0f0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff00000fff00000fff00000fff00000ffeeffeeffeeffeeffeeffeeffeeffeeffeeffee00000000ffeeffee00000000ffeeaaaaffeeaaaaffeeaaaaffeeaaaaffccffccffccffccffccffccffccffccffccffccffccffccffccffccff00ff00
  | 6, 4 => 0xfff0fff0ff00ff00fff0fff0ff00ff00fff0fff0ff00ff00ff00ff00ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff000000000fff0fff000000000fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 6, 5 => 0xfffafffaaaaaaaaafffafffaaaaaaaaafffafafafffafafafffafafafffafafafffaf0f0fffaf0f0fffaf0f0fffaf0f0fffaaaaafffaaaaafffaaaaafffaaaaafff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff00000000000000000
  | 6, 6 => 0xffff0000000000000000000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffccffccffccffccfffcfffcfffcfffcccccccccccccccccfffcfffc00000000fffcfffc00000000fffcf0f0fffcf0f0fffcf0f0fffcf0f0fffafffafffafffafffafffafffafffafffafffafafafafafffafffafafafafa
  | 6, 7 => 0xffff0000ffff00000000000000000000ffff0000ff000000ffff0000ff000000ffff0000f0f00000ffff0000f0f00000ffff0000cccc0000ffff0000cccc0000ffff0000aaaa0000ffff0000aaaa0000ffff00000f0f0000ffff00000f0f0000ffff00000000ffffffff00000000ffffffff000000000000ffff000000000000
  | 6, 8 => 0xffff0000ffff0000ffff0000aaaa0000ffff0000ffff0000ffff000000000000ffff0000ffff0000ffcc0000ffcc0000ffff0000ffff0000ff000000ff000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff00000000ffff0000ffff
  | 6, 9 => 0xffff0000ffffffff00000000ffffffffffff0000fffff0f0ffff0000fffff0f0ffff0000ffff0000ffffffffffffffffffff0000ffff0000ffff0000ffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff000000ffff0000ffff0000ffff0000f0f00000ffff0000ffff0000ffff0000cccc0000
  | 6, 10 => 0xffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0a0affff0a0affff0a0affff0a0affff0505ffff0505ffff0505ffff0505ffff00ffffff00ffffff00ffffff00ffffff00ffffff00ff00ff00ff00ff00ffffff0000ffffffffffff0000ffffffff
  | 6, 11 => 0xffff3333ffff3333ffff0000ffff0000ffff3333ffff33333333333333333333ffff3333ffff0000ffff3333ffff0000ffff333333333333ffff333333333333ffff333300000000ffff333300000000ffff3300ffff3300ffff3300ffff3300ffff3030ffff3030ffff3030ffff3030ffff1111ffff1111ffff1111ffff1111
  | 6, 12 => 0xffff5555ffff55555555555555555555ffff5555ffff55550000000000000000ffff5555ffff0000ffff5555ffff0000ffff555555555555ffff555555555555ffff555500000000ffff555500000000ffff5500ffff5500ffff5500ffff5500ffff3333ffffffffffff3333ffffffffffff3333ffff3333ffff3333ffff3333
  | 6, 13 => 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff0000ffff0000ffffa000ffffa000ffffa000ffffa000ffff8888ffff8888ffff8888ffff8888ffff8888ffff8888ffff0000ffff0000ffff5555ffff5555ffffffffffffffffffff5555ffff5555ffff5555ffff5555ffff5555ffff5555ffff0000ffff0000
  | 6, 14 => 0xffffaaaaaaaaaaaaffff000000000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaaaaaaaaa0000000000000000ffffaaaa00000000ffffaaaa00000000ffffaa88ffffaa88ffffaa88ffffaa88ffffaa88ffffaa88ffff0000ffff0000ffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffff0000ffff0000
  | 6, 15 => 0xffffaaaaffffaaaacccc8888cccc8888ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000ffffaaaaffff0000ffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaffaaaaaaffffaaaafafaaaaaffffaaaafafaaaaaffffaaaaeeeeaaaaffffaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 7, 0 => 0xffffaaaaffffaaaaffffa0a0ffffa0a0ffffaaaaffffaaaaffff8888ffff8888ffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaaaaffaaaaaaffaaaaaaffffaaaaffffaaaaff00aa00ff00aa00ffffaaaaffffaaaafafaaaaafafaaaaaffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffaaaaffffaaaaeeeeaaaaeeeeaaaa
  | 7, 1 => 0xffffc0c0ffffc0c0ffff0000ffff0000ffffc000ffffc000ffffc000ffffc000ffffaaaaffffaaaaffffffffffffffffffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffffaaaaffffaaaaffffaaaaaaaaaaaaffffaaaaffffaaaaffffaaaa00000000ffffaaaaffffaaaaffffaa00ffffaa00
  | 7, 2 => 0xffffccccffffccccccccccccccccccccffffccccffffcccc0000000000000000ffffccccffff0000ffffccccffff0000ffffccccccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffcccc00000000ffffcccc00000000ffffcc00ffffcc00ffffcc00ffffcc00ffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 7, 3 => 0xfffff000fffff000ffff0000ffff0000fffff000ffff0000fffff000ffff0000fffff00000000000fffff00000000000ffffeeeeffffeeeeffffeeeeffffeeeeffffeaeaffffeaeaffffeaeaffffeaeaffffccccffffccccffffccccffffccccffffccccffffccccffff0000ffff0000ffffccccffffccccffccccccffcccccc
  | 7, 4 => 0xfffff0f0ffff0000ffff0000ffff0000fffff0f0fff0f0f0fffff0f0fff0f0f0fffff0f0fcfcf0f0fffff0f0fcfcf0f0fffff0f0fafaf0f0fffff0f0fafaf0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f000000000fffff0f000000000fffff000fffff000fffff000fffff000
  | 7, 5 => 0xfffff0f0fffff0f0fff0f0f0fff0f0f0fffff0f0fffff0f0ff00f000ff00f000fffff0f0fffff0f0ff00f00000000000fffff0f0fffff0f0fcfcf0f0fcfcf0f0fffff0f0fffff0f0fafaf0f0fafaf0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffff0f0ffff0000fffff0f0ffff0000
  | 7, 6 => 0xfffff3f3fffff3f3fffff3f3fffff3f3fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000fffff0f0fffff0f0fffff0f0f0f0f0f0fffff0f0fffff0f0fffff0f000000000fffff0f0fffff0f0fffff000fffff000fffff0f0fffff0f0fffff000ffff0000fffff0f0fffff0f0ffff0000ffff0000
  | 7, 7 => 0xfffffafafffffafaf0f0f0f0f0f0f0f0fffffafafffffafaaaaaaaaaaaaaaaaafffffafafffffafa0000000000000000fffffafaffffaaaafffffafaffffaaaafffffafafafafafafffffafafafafafafffffafaaaaaaaaafffffafaaaaaaaaafffffaaafffffaaafffffaaafffffaaafffff5f5fffff5f5fffff5f5fffff5f5
  | 7, 8 => 0xfffffcfcfffffcfcfffffcfcfffffcfcfffffcfcfffffcfcccccccccccccccccfffffafafffffafafffffafafffffafafffffafafffffafafffffaaafffffaaafffffafafffffafafffff0f0fffff0f0fffffafafffffafaffffaaaaffffaaaafffffafafffffafaffff0000ffff0000fffffafafffffafafafafafafafafafa
  | 7, 9 => 0xffffff00ffffff00ff00ff00ff00ff00ffffff00ffffff000000000000000000ffffff00ffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000ffffff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ffffff0000000000ffffff0000000000ffffff0000000000fffff00000000000
  | 7, 10 => 0xffffffaaaaaaaaaaffffffaaaaaaaaaaffffffaaaaaaaaaaffffff0000000000ffffffaaaaaaaaaa0000000000000000ffffffaa00000000ffffffaa00000000ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00fffff000fffff000ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ffccff00ffccff00
  | 7, 11 => 0xffffffccffffffccffffffccffffffccffffffccffffffccffccffccffccffccffffffccffffffccccccccccccccccccffffffcc00000000ffffffcc00000000ffffffaaffffffaaffffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffffffaaffffaaaaffffffaaffffaaaaffffffaaffffaaaaffff0000ffff0000
  | 7, 12 => 0xffffffff0000000000000000ffffffffffffffff000000000000000000000000fffffff0fffffff0fffffff0fffffff0fffffff0fffffff0fffff0f0fffff0f0fffffff0fffffff0ff00ff00ff00ff00fffffff0fffffff00000000000000000fffffff0fffff0f0fffffff0fffff0f0fffffff000000000fffffff000000000
  | 7, 13 => 0xffffffff00000000fffff0f000000000ffffffff00000000ffff000000000000ffffffff00000000ffccffcc00000000ffffffff00000000ff00ff0000000000ffffffff00000000f0f0f0f000000000ffffffff00000000cccccccc00000000ffffffff00000000aaaaaaaa00000000ffffffff000000005555555500000000
  | 7, 14 => 0xffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00000000ffffffff00330033ffffffff00330033ffffffff0000ffffffffffff0000ffffffffffff000000ffffffffff000000ffffffffff00000000ffffffffffffffffffffffff00000000ffffffff00000000ffffffff00000000ffffff0000000000
  | 7, 15 => 0xffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff00000000ffffffff88888888ffffffff88888888ffffffff88888888ffffffff00000000ffffffff55555555ffffffff55555555ffffffff555555555555555555555555ffffffff33333333ffffffff33333333ffffffff0f0f0f0fffffffff0f0f0f0f
  | 8, 0 => 0xffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaffff0000aaaa0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaa0000000000000000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffff00000000ffffffffaa00aa00ffffffffaa00aa00ffffffffaa00aa00ffffffff00000000
  | 8, 1 => 0xffffffffccccccccccccccccccccccccffffffffcccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000ffffffffcccc0000ffffffff00000000ffffffffcc00cc00ffffffffcc00cc00ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaa
  | 8, 2 => 0xfffffffff0f0f0f00000000000000000fffffffff0f00000fffffffff0f00000fffffffff0f00000ffffffff00000000fffffffff000f000fffffffff000f000fffffffff000f000ffffffff00000000ffffffffeeeeeeeeffffffffeeeeeeeeffffffffccccccccffffffffccccccccffffffffccccccccffffffff00000000
  | 8, 3 => 0xffffffffff000000ffffffffff000000ffffffffff000000ffffffff00000000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffafafafafffffffffafafafafffffffffafafafaffffffff00000000fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 8, 4 => 0xffffffffffff00000000000000000000fffffffffff0fff0fffffffffff0fff0ffffffffffccffccffffffffffccffccffffffffffaaffaaffffffffffaaffaaffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff000000000000000000
  | 8, 5 => 0xfffffffffffff0f0ffffffff00000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffffffffffaaaaffffffff00000000ffffffffffffaaaaffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffffff0000ffff0000ffff0000
  | 8, 6 => 0xffffffffffffffff00ff00ff00ff00ffffffffffffffffff0000ffff0000ffffffffffffffffffff00000f0f00000f0fffffffffffffffff00000000ffffffffffffffffffffffff0000000000000000ffffffffffffff00ffffffffffffff00fffffffffffffafaffffffff00000000fffffffffffff0f0fffffffffffff0f0
  | 8, 7 => 0xffffffffffffffff5555555500000000ffffffffffffffff5555000055550000ffffffffffffffff33ff33ff33ff33ffffffffffffffffff3333333333333333ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f00000000ffffffffffffffff0f0f00000f0f0000ffffffffffffffff0505050505050505
  | 8, 8 => 0xffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff7777777777777777ffffffffffffffff5f5f5f5f5f5f5f5fffffffffffffffff55ff55ff55ff55ffffffffffffffffff5555555555555555
  | 8, 9 => 0xffffffffffffffffccccc0c0ccccc0c0ffffffffffffffffcccc0000cccc0000ffffffffffffffffcccc000000000000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaaaa0a0aaaaa0a0
  | 8, 10 => 0xfffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f000000000fffffffffffffffff0f00000f0f00000fffffffffffffffff000f000f000f000fffffffffffffffff000f00000000000ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffccccccccccccccccffffffffffffffffcccccccc00000000
  | 8, 11 => 0xffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff0000000000ffffffffffffffffff00f000ff00f000ffffffffffffffffff00f00000000000ffffffffffffffffff000000ff000000ffffffffffffffffff00000000000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffffafafafafafafafa
  | 8, 12 => 0xfffffffffffffffffffff0f000000000ffffffffffffffffffffccccffffccccffffffffffffffffffffaaaaffffaaaaffffffffffffffffffff0000ffff0000ffffffffffffffffffff000000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffccffccffccffccffffffffffffffffffaaffaaffaaffaa
  | 8, 13 => 0xffffffffffffffffffffffffffff0000ffffffffffffffffffffffffff00ff00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffccccccccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffff00000000ffffffffffffffffffffff00ffffff00fffffffffffffffffffff0f0fffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x10cddb2fd3
  | 4, 0, 0 => 0x866ed97c12f40010ce03bb65fe90cdeabc976cc65400433696bf5152000866f25db2fe40010cde4bb65ec800219bd676cc65000433792ed978a433792ef5db3195
  | 5, 0, 0 => 0x866f55e4bb657a711a19bf176ce155b9c460010cde4bb66323cd619bc976cc64b30f36866fc5db2fb388599a19bef76ce155e9c460010cdf8bb65fe51940043380eed95e9a050010cdf8bd376cbc5400433696c097422a5866fc5db31057a599800433792ed98c94650010cda5af84544bd4004337e2ed9782bd5866fc5e9bb662659980043380ed2d7fa2a5
  | 5, 0, 1 => 0x866f21db2b7388599a19bf17a6ed98ca6d60010cdeb34b6328a9400433792ed9c631950010cde4bc576cc65400433792ed8b305150010cda5b0157a95d4004336e4c055ea2a5866f25debb657a71180043376cc657c1665866d2d882a2454599800433792d2d78a2a50010cdf8bd376cbd94004337aef25db31950010cddb3192cc095400433792ed98ca7c5
  | 5, 0, 2 => 0x10cdf8bb65f84bd619bd5792d2d8ca2a60010cdeb3b657a7114004337a6ed98092f5866f85ceabd3885998003c976cc64b300d5866f21db2bd388599800433792ed98c92f5866fc5e9bbd76cc65a323f177aed98cabd60010cdf8bb65fe599400433792d2d7f22a50010cdf8bb670abfd4004337e2f4d7822a50010cde4bb6632599400433792c64b30295
  | 6, 0, 0 => 0x10cdf8bb657a6ecaeb0008c8fc5db37d57a7118004337e2f4ddb3191e6c00219bf176cbf0e216667e2f89db34b57a710a338008befc5d92b03885998004337e2bf0e2166052d19219bc9696c651516670010cdf8bcb76cc64b33463866fc5db31957a599c0043380ed2d68a2a388c00219c076d6af5151c46866fc5e9bb657a9b4e23800866f59a5abd4547118003f16968a8e21660d8c00219b4b602af5151066
  | 6, 0, 1 => 0x10cdf8bb63885982ab000866d2d80aa24544bda19bf1696bc55ea2a1e6e00219bf176cba8e216660010cdf8b4b57aa4cf2343380ed2d5ea2a38861de19bf176ce31a5ab7388f0cdf8bd8696af5151c47000fc5a5abd454710a63000866d2d8b2a2454599800464852f3d151c42ccd171f8bb6696af4e216670010cdf8b4b5deaf51534337e2f15db34b56e711c004337e2d2d7e22a25ed0cde9b4b616c05151667
  | 6, 0, 2 => 0x10cdf8bb257a710b33000866f4de4bb6632599800433792ed95e9c42ccc00219bc957a710b30296866fc5e8bc576caf4e23800866d2d812bd454519800433696a95151c42ccd0cdf8b4b616bf11516670010cdf8b4b5e0af5153000866fc5a5aa9454685800433672af5151c42ccc00219bf17a6ed97b96660010cdf8bb257aa48b33468866fc5db2fc388599c0043379ace18ca2a2ccc00219b4b6028a8ca92f6
  | 6, 0, 3 => 0x10cdf8b72632af5153000866f25a5b19454519a19bef76cd2d5e9c42bee00219b4b454710b306f6866fc5c634b56e8a8e238008af065a5b2a3885998004337e2f25db3192ccc00219bf17a6ed97a1666866fc5d734b57a710a3380089cfc5db2bd368599a19bf178ad2d5ba2a388e00219bf1782ed95e9c460010cdf8bc776cbf0b33000866fc5db31557a5998004337e2e155ea2a3f0c00219bf17a6ed98ca7c6
  | 6, 0, 4 => 0x10cdf8bd3696bc51534337e2ed9b031957a599e19bf1696c455122a2cce00219bc976cc651516660010cdf8b4b57a8a88db000866fc5a5b1957a95da19bf176cd815e9c428cf1a219bc976caf4e216670010ce03b4b57a8a8d0b000866fc5db2ed57a4bda19bf176ce31b4abd388e00219bb6670c65511666866fc5a5b1057a8a8b33800866fc5db2bd376599a19bf176cd755e9c42cce00219bf157a6ecb30296
  | 6, 0, 5 => 0x866fc5db30b5daaf4b33800866d2d54a2a35a4f58004337e2d2d8022a250d15e19bf176ce155e9c470010cda5abd45459868b000866fc5a5aff454519a19bf177aea9a5abd388e00219bf1696ba12a9c46866fc5debb6696c655eb800866c055ea2a25e121800433696c051512f0d4d0cdf8bd178aaf5151c47866fc5c2b4b57a7101f380086701da5abd4546818004337e2e81951c42ccc00219bf179ee15151c46
  | 6, 0, 6 => 0x10cdf8abd4547109bb00089afc5db2bd3885998003f1696af50e1c42ccc00219bf16968a8e212b60010cdf8b4b410710b33000866fc5db37757a71180043376ce155e9c4040d0cdf8bb66b6af4e21667866e31a5b0b602af5153800866fc5a2abd4544bda19bc9696c65151661e6e00219bf176cc898c9666866fc5e9bbd76caf4e238007e2ed97e1c42cc0358003f1680af5151c42ccc00219bf176cbf0b30c86
  | 6, 0, 7 => 0x10cdf8bb670a710353000866d2d5422a3585998003f1696af5151c41f2c00219bc9696c65150f360010cdf8bd376ce318cb4337e2ed9a5ab738857de19bf177ad2d8cabd454f0cdf8b4b632af5151797866fc5f23c5696af4e238007e2af5151c42cc1298004337e2f4de2bb6632d19219bf1786ed95e9c470010cdf8bd376c59828b4337e2ed9a5ab7388599c004337e2d2d78aa2454c00219bd376cc64b30206
  | 6, 0, 8 => 0x10cdf8b4b57a8a8863000866fc5db2bd2cc329a31c33696c655122a2cce00219bf176caf4d014660010cdf8bb65f2710b334337e2f8ddb34b388519c003f1764af4e216601ac001e4bb657a710b300d60010cda5b0157a8a8963000866d2d5ea2a25e1518004337e2ec95ea74388c00219bb6696c055e92f60010cdf8bb257a5986434337e2ed99c2b7388599e19bf1718d2d88abd454e00219bc976caf4b30c86
  | 6, 0, 9 => 0x8c90cde4bb657a710b33800866ed97e2f8388599a19bd5792d2d5ea2a388f0ce18bbd76cd2d5e9c470010cdf8bd375c710b33000866d2d5ea2a388501a19bf175ad2d5e9c42ccf0cddb34b616c055e9667001191f8bbd76caf4e234337e2f4ddb319454519c004337e2ed95e9f6388c001f8bb657a6ecb300d67e2ef5db34b57aac0e23800866d2d78abd4540818003f1696af4e2166138c00219bf176caf4df1666
  | 6, 0, 10 => 0x10cdf8bb65f8710a33000866fc5e6bb6632599a19bf17a2e155ea2a388f0cdf8bb6696c4d5e96670010cdf8b6b57a8a90034337e2f45beabd454711c004337aef25a5b19454c00219bf15e2af5150486866fc5db36057a9f0e23800866d2d8ca2a2cc0958004337e2d2d78a2a0d4c00219b4b602af51512f60010cdf8b4b57a9250033f16fad2d942bd454711c004337a6ed98cb012ccc00219bc9696c653e22a6
  | 6, 0, 11 => 0x10ce1634b57a8a8d0b000866fc5db39a5f85998004337e2ed988abd2ccc00219b4b602af51513260010cdf83b657a710b33000866fc5a5abd45415da19bf176cd895e9c42cce00219bf176caf4e20416866f25db3a157a710b33800866fc5db3195f85999f8bbd696af55822a388f0cdf8bb6696c455e9667000fc5a5abd45459866b000866d2d5ea153885998004337e2af4e2166054c00219bf17a6cc98c9666
  | 6, 0, 12 => 0x10cdf8bd376cc64b334337e2ed97e1c42cc3cdc004337e2e5dc2abd454c00219bf1764af4e214660010cdf8bd363259814b000866f25db2bd3885198004337e2d2d8cae1454c00219bf176ce155e9c460010cdf8b8557a71014b433792ed95e9c42cc321c00433696c657c22a2ccc00219c07696c657422a60010cdf8b4b4545986cb000866d2d81abd4544f58004337e2af5071c42ccc00219b4b602bc55ea2a6
  | 6, 0, 13 => 0x866fbddb34b632af4b33800866f25a5a2a2cc145a19bf176caf4dd966190e00219bf176caf4e203360010cdf8bb2632af4b33000866af5151c42cc131800433792ed98cabd2ccc00219bf1760af5389c460010cda5abd388598513000866d2d5ea2a356599a19bef76cd2d5e9c428ce00219bf176ce215e9c46866fc5db34b5beaf4e23800866fc5db34b5e2af580034b57a8a8e2166042c00219bf16968a8cb1666
  | 6, 0, 14 => 0x10cdf8b8557a984e234337e2ed9c636057a711c00433792c6515166090d0cdf7bd376caf4e216670010cdf8ba0656c64b33000866fc5db2fc3883cda19bf178aed9b02bd388e00219bc9718d2d8ca2a68d10cdf8bd376cc64b33800866fc5c2abd4c47118004337e2d2d5e9c4246d1a219bf176ce155e9c47866f25db39d57a710b33800866fc5e9bb660a5998004337e2ed95e9bb28cd0cdf8b7d696af5151ce7
  | 6, 0, 15 => 0x10cdf8bb65f85988ab000866d2d80abd25e265a19bf1696af51512f1c6e00219b46632a891516660010cdf8bb657a974e23000866fc5db3193485998004337e2d2d78abd454c00219bf176cd515e9c46000d2d80abd4544bc06b000866fc5aa2bd3880a5a19bf1764af4e21661e6f0cde4bb657a710b30f370010cdf8bd3640bd0b33000866fc5a5abd5209c58004337e2f4dc2b19454c00219bf170ab71151c46
  | 6, 1, 0 => 0x10cde5bb6544710b334337e2f4da5b194da8a9c004337e2af4e216614cd0cdf8bb6696adce214670010cdf8bb65f89f0e23000866fc5d92bd3883cd800433792ed95e9c41e6c00219bf17a6ed98c92f68c90cdf8bd3718c65153800866fc5db2fc3ee7118004337e2d2d5e9c4214c00219c0776ce155e9c460010cda5abd4547107fb4337e2ed9a5b1456e599e19bf176caf4dd9661e6e00219bf1696cad281c46
  | 6, 1, 1 => 0x10cdf8b4b5a69c4e23000866d2d8dabd4544bd8004337e2a71151c42ccc00000433792ed98c9665000fc5e9bb663259806b000866fc55ea2a38840d8003f176ce155e9c401ad0cdf8bb6696ad8e216670010cdf8bb663259811b000866fc5db2bd3763cd8004337e2ed9c2abd190c00219bc976cd2d8c96660010cda5aa84546b0a33000866d2d5122a34e4bda19bf176cd2d8cab72ccf0cdf8bb66c2af4e21667
  | 6, 1, 2 => 0x10cddb2bd38859812b000866d2d80abd4b08a9800433696c055ea2a288c00219bf16e4af5151c460010cdf8b4b6549c4e23000866fc5b9aed57a8a98004337e2db95ea71388c00219bf1764af53e1c460010cde4bb657a9f0e23000866fc5a5abd4544c18004337e2d2d8029d454c00219b4b604af5151666866fc5debb6696af4d1bc337e2f45db2bd388519c004337e2ed95ea76388d0cde6bb6742af4e21667
  | 6, 1, 3 => 0x866fc5db36057a710b33800866fb5a5abd4544bda19bf176cd2d5b9bd2ccf0cdf8b6057a8ece216670010cdf8bb657a9f0ddb4337e2d2d5ea2a388531e19bf176ce155eab0388f0cda5b0157a8a8978c870010cdf8bb6696bd95eb464866fc5e9bb6632599c00433792d2d8ca2a2ccc00219bf1696af52b9c468c90cdf8bcd6328a8b33800866fc5e83b6388599a19bf17a4ed95b9c42cce00219bd7792ed95e9c46
  | 6, 1, 4 => 0xfc5a5ab1454710b33000866fc5a5abd2cc371800433696c055ea2a276c00219bf176ce317e1c460010cdf8b4b5fe8a8b33000866d2d8c2a24545998004337e2ec55e9c42ccc00219bf170ad2d7fa2a60010cdf8bc576cbf0e234337e2ed95b9c4336599c004337e2d2d78abd132c00219bf17a6b65151c46866fc5debb6696af4e23c337e2ed9ae2bd388599c003f1696bc55ea2a01ac00219bb65f8710b30206
  | 6, 1, 5 => 0x10cdd92bd388598103000866fc5d92bd388565a19b4b602af51512f1e6e00219bf176caf4dd1666866fc5db35857a710b33800866fc5cd2bd4547d98004337e2e8195a822ccd17619bf17a6ed8e216670010cdf8b4b5ecaf51530007e2d2d5ea2a36c599a324337e2ed98caa22cce00219bb65f0af4e216660010cdf8b4b57a640b334337e2f49c62bd454711c004337e2f4d76a2a25ec00219bf16968a8e21076
  | 6, 1, 6 => 0x10cde4b4b6328a897b000866fc5d538557a7118004337e2ed9c2b1957ac00219bf176cbf0da16660010cdf8b4b57a8a8f6b000866fc5db35357a7118004336e6d2d80abd454c00219bc978aed95e9c460010cde4bb6632710b33000866fc55ea2a33c599800433696c055ea52454c00219bf17a6ed98c94660010cdf8bb65f8a4cb334337e2ed9a5ab74f8711c004337e2dc17422a388d0cdf8bb670aaf4e20c87
  | 6, 1, 7 => 0x10cdf8bc576caf4ddb000866fc5cd2fc5145998004337e2ed9c2abd340c001f3b4b57a8a8e21666000fc5a5abd4544c006b4337c2f25db2bd388599e19bf178ced9a5abd28ce00219bf1764710b306a60010cdf8bc4764af4e234337deed9a5ab7388599c00433792ed8e21660d4c00219bf1696abd151a160010cddb2bd376598103000866fc5151c42cc1c58004337e2ec9c62bd388c00219bc976ce315e9c46
  | 6, 1, 8 => 0x10cdf8bb657a66c97b4337e2f49db2bd388599c003c9696c651516601ad0cde434b57a8a8e216678c90cdf8bb6718c655ebc337e2d2d8cabd4545e1c004337e2ed95e99d2ccc00219bf176c6ecb306a60010cdf8bd3640c64b33000866fc55e99d2cc0a58004337e2af5151661aac00219bf1696af5389e768c90cdf8bc576cc655eb800866fc5db38c57a6ed8004337e2ed95e9a02ccc00219bf176ce458c9666
  | 6, 1, 9 => 0x219bf176cd695e9c42cce00219bf176cda15e9c460010ce03b4b57a924e23000866fc5a59c42cc2a58004337a6d2d80a2a25ed0cdf8bb6696c655ea6d70010cdf8b4b5dcaf5153000866fc5d932a388599a2f4337e2f4ddb1c42ccf0cdf8bc5696ca55e9c470010cde9bb6602710b334337e2f4ddb3192cc3cdc00433792d2d8c966132d0cdf8bb670aaf4e20f37
  | 7, 0, 0 => 0x10cdf8b4b57a8a8ce96670010cdf8b4b4546ecb306a70010cdf8bb657a710cd96670010cdf8be36968a8e216670010cdf8b4b57a8a8e213e70010cdf8b97696af5150f370010cdf8abd38866cb302970010cdf8b4b57a8a8f39467866fc5bc34b57a8a8e20c88866fc5a5b0c57a8a8b30c880010cdf8b4b57a919151c470010cda32bd5448a8e216678c90cdf8bc576caf5151c480010cda5abd5468a8e21667866fc5a5aa9454710b30c88866fc5e8b4b57a9f1151c48
  | 7, 0, 1 => 0x10cdf8bb657a844e216670010cddb38c696af4e20207866fc5e2b4b57a8a8e209988710cdf8b4b57a8a8e216680010cdf8abd4546ecb304870011a9f334b57a8a8e216670010cdf8b4b618af51514670010cdf8b4b60ab895ea2a7866fc5beb4b57a8a8e20f380010cdf8b4b59e8a8e20e278c90cdf8b8c696c655ea2a80010cda5abd5208a8b302070010cda5b0157a8a8b311570010cdf8b4b5528a8e21467866fc5a5b195448a8b30c888c90cdf8b8c696af5151a18
  | 7, 0, 2 => 0x10ce08b4b57a8a8d39667866fc5c2b4b57a8a8e20f380010cdf8b4b57a8a8cd92f70010cdf8bde79ed2d1516670010cdf8b4b5768a8e216670010cdf8b4b6328a8ca9467866fc5db34b650af4e216680010cdf8b4b632af51512c70010cdf034b57a8a8e216670010cdf8b4b5e6af5151667866fc5e934b57a8a8e216680010cdf8b4b57a8a8e208670010cdf8b4b632a891514678c90cdf8bb6718af5151c480010cdf8bb6696c655e92f70010cda5abd5048a8b30207
  | 7, 0, 3 => 0x866fc5e9b4b6328a8b30f3889f0cdf8bb6696af4e21668866fc5db34b57a710b310080010cdf8b4b3882644306a70010cdf8b4b58e710b308e7866fc5a5abd454710b30f38866fc5a5abd4e28a8e209980010cddb34b3885983502070010cda5abd4543cc6402070010cda5b2b40a710b302070010ce08b4b57a8a8b30d270010cdf8b4b57aa0ce216670010cdf8bb6632af50696670010cda5abd454710b9820700000219bf176cbf0e216668750cdf8b4b57a8a8e21668
  | 7, 0, 4 => 0x10cdf8b4b632aa51516670010cdf8b4b57a8a8e203878c70cdf8b4b57a8a8dd16688bd0cdf8bd36968a8e21668866fc5a5abd454710b30ad80010cdf8b4b57a9a1150c870010cdf8b4b57a750b30997866fc5db34b57a710b301f80010cddb2bd3885982402078bf0cdf8bb6696af4e214680010cdf8b4b57aa4cc696678d10cdf8bb6696af4de96680010cdf8bb657a7102403978c90cdf8b4b57a8a8e217180010cde9b4b6028a8e216670010cdf8b4b5708a8e21667
  | 7, 0, 5 => 0xd2d8cb0157a8a8b300d700111df8b4b57a8a8e214670010cdf8b4b6549f1151c470010cdf8b78696c655ea2a7000d2d5ea2a3883cc1000d700115df8b4b57a868e20f370010cdf8b4b57a931151c470010cdf8b4b57a8a8b311970010cdf8bb6670af4e20f370010cdf8bb6696b2d5e96670010cdf8b4b6328a8c996670010cdf8abd3882644304870010cda5abd454710aa82070010ce03b4b57a8a8e216170010cda5abd4bc8a8e20207866fc5a5abd4da8a8e20c88
  | 7, 0, 6 => 0x10cda5abd454710a38207866fc5db34b57a710a302080010cdf8b9a5f88a8cd9667866fc5a5abd454710b30c58866fc5a5ae257a8a8e20f380010cdf8b9a57a8a8cd8f378c90cdf8bd3718af5151c480010cdf8bb6696af4a30c87000fc5a5abd4d08a8e200d7001129f8bb6696af4e214670010cdf8b4b64c8a8e2166788b0cdf8bb6696af4e216680010ce03b4b5508a8e216670010ce03b4b57a8a8e211470010cdf8b4b55a8a8e216670010cde9a9b454710b30207
  | 7, 0, 7 => 0x10cdf8ba3696af53e1c470010cdf8b4b57a8a8e216c7866fc5a5abd454710a30ac8866fc5a5abd454710b310980010cda5b19602af4b309970010cda5abd454728b302070010cda5b0157a9f1151c47866fc5a5b1957a9f1150f38866fc5a5b1957a8a8b30e380010cda5abd3883cc4c82070010cdf8b4b57a961151c470010cdf8b4b57a8a8e214470010cdf8b8c696af54822a70010cdf8bc576cd2ce206a7866fc5db34b57a710b310180010cdf8abd4547108c0487
  | 7, 0, 8 => 0x867011f8bb6696af4e216680010cdf8b4b57a9a0e209970010ce14b4b57a8a8b30c878c70cdf8b4b57a8a8e214680010cdf8b4b57a988e20f37001191f8bb6752af4e21667000fc5db34b57a710a300d70010cdf8bc576caf4e204870010cdf8b4b57aa75151a17866fc5a5abd454710ac8f680010cdf8b99718af5151c470010cdf8b8c696af54122a7000fc5a5abd4548048a80d78c90cdf8abd454710b309080010cdf8b4b606af51516670011aa0bb4b57a8a8e21667
  | 7, 0, 9 => 0x10cdf8bb6718d2ce206a70010cdf8bb06548a8e216670010cda5b085448a8e216670010cdf8b8c696cad029c470010f1f8b4b57a8a8b30c47866fc5a5abd440710b30c88866fc5a5abd454710b307a80010cdf8b4b632af51116670010cdf8b4b5208a8b306a70010cda5abd454710ac82070010cdf8b68696af5151c478d10cdf8bb657a710cd96680010cdf8b4b57a8a8e203470010cdf8b4b57a904e21667866fc5a5abd454710b30eb80010cdf8b4b65caf5151c47
  | 7, 0, 10 => 0x10a5a5abd454710b300d70010cdf8b4b454710a486a70010cdf8b4b57a8048a8997866fc5a5abd454710b301780010cdf8abd5208a8b304870010cdf8b4b632af536a2a70010cdf8b8c57a8a8e203978c70cdf8b4657a8a8e216680010cda5abd4547101c82070010cdf8b4b5048a8b306a7866fc5ad34b57a8a8e216688c70cdf8b4b57a8a8e215c80010cdf8b4b61aaf51516670010cdf8b4b5c0af5151c470010cdf8b4b57a710bf16670010cdf8b8b696af5151c47
  | 7, 0, 11 => 0x10cdf8b4b57a8a8e1166786701da5abd454710b30c88866fc5c634b57a8a8e210b80010cdf8bc3696af5151c470010cdf8b4b57a8a8f99c470010cdf8b4b57a880e214670010cdf8b4b57a9f1151f170010cdf8abd5048a8b304870010cdf8bb6696af5289c470010cdf8bdd696af51516670010cdf8bb8696af5151c470010cdf8bb6718af4e204870010cdf8baa696af4b30c87866fc5a5af457a8a8b30f380010cdf8b4b57a8a8de96670010cdf8bc2696af5151c47
  | 7, 0, 12 => 0xfc5db34b632af4b300d70010cdf8b3a57a8a8e216670010ce0d34b57a84ce21467001145f8b4b57aa3d1516670010cdf8b7e696af5150c870011aa13b4b57a8a8e21667866fc5db34b632c2d5e9668866fc5db34b57aa80e214680010cdf8bd3718a6d151c470010cdf8b4b57a8a8b30df7866fc5a5b1957a8a8b30ac80010cdf8b4b57a8fd151c47866fc5e9b4b57a9b5151c480010cdf8b4b4543cc6406a70010cdf8b4b57a8a8b30c97866fc5a5abd454710978c88
  | 7, 0, 13 => 0x8c90cdf8bb6742af4e216680010cdf8bb6696af4fb9c47866fc5a5b0b57a8a8cd96680010ce14b4b57a710b309970010cdf8b4b57a8a8b303d70010cdf8bb63885983504870010cdf8bcb696c651516670010cdf8abd4543cc6404870010cdf8b4b57a8a8f19c470010cdf8b4b57a8a8e214e70010cdf8b2b40a710b304878c70cdf8b4b632af51516680010cdf8b4b454710b306e7000fc5d534b57a710b300d7866fe9f8b4b57a8a8e21668866fc5a5ace57a8a8e21668
  | 7, 0, 14 => 0x10cdf8b4b57aa453e1c470010cdf8b4b57a8a8e214b70010cdf8bb057a814e216670010cdf8b4b57a8a8e216470010ce11b8c696a89151c47000fc5a5a2a3883cc3500d70010cdf8bcf76cd2ce216670010cdf8b4b57a8a8b08c870010cdf8b4b470710b306370010cdf8b4b57a710b304078c70cdf8bb657a8a8e21668895101f8b4b57a8a8e21668866fc5db34b57aadce216680010cdf8b4b454710aa86a70010ce03b4b57a8a8e214670010cdf8b4b4bc8a8e206a7
  | 7, 0, 15 => 0x10cdf8bd3454710b3072700117df8b4b454710b306d70010cde2b4b57a8a8e202070010cdf8bd3696c65150f370010cdf8b4b5f88a8e216670010cdfe34b57a8a8e214670010cdf8b4b57a9f0e202970010cde4bb6696af4e216670010cdf8b4b598af5151c470010cdf8b4b57a8a8e20f370010cdf8abd454710aa8487000fc5a5abd4546fcb300d70010cdf8abd45471090848700117df8b4b5609f1151c470010cdf8abd4bc8a8e20487000fc5bf34b57a8a8e200d7
  | 7, 1, 0 => 0xfc5a5abd454710b080d700115df8ba9696af4e216670010cdf8b4b57a9f1231c47866fc5a5abd4546b4b30c880010cdf8b4b632af510166700119214b3f57a8a8e21667866fc5db2bd41a710b30f380010cdf8b4b57a8a8b307470010cdf8b4b57a7101482770010cdf8bcf72ed2d1516670010cdf8b4b57a8a8dd95d70010cdf8b4b57a7104c89270010cdf8bb6696af53e1c470010cdf8bb2696af4e21667000fc55ea2a3883cc2400d7001191f8b7d696af5151c47
  | 7, 1, 1 => 0x1145f8b4b57a8a8da14670010cdf8b4b57a6fcb309970010cdf8b4b57a9f1151a370010ce0d34b632af50996670010cdf8b4b57a93d151c470010cdf8b7e696af4e209970010cdf8b4b57a8a8fc16670010cdf8bd376caf4b30c870010cdf8b4b3883cc4c86a70010cdf8b97696af53e22a70010cdf8b4b57a8a8e20f170010cdf8b4b57a818e216678770cdf8bb6696af4e216680010cdf8bb657a710b302370010cdf8b4b57a8a8b30c770010cdf8bb6696af4e20277
  | 7, 1, 2 => 0x866fc5a5b0c57a8a8b30f380010cdf8b4b57a710b312270010cdf8b4b632af51512f70010ce03b4b632af5151667001191f8baa67eaf4e216670010cdf8bd35b4a6d151c478bf0cdf8bb6696ac0e216680010cda5b1957a8a8a302070010cdc634b57a8a8e202070010cdf8abd3883cc4c84870010cdf8b4b57a8a8d694670010cda5abd4e28a8e20207866fc5a5aa9454710b30f380010ce11aa2454710b304870010cda5abd454710768207866fc5a5abd4f88a8e20db8
  | 7, 1, 3 => 0x1191f8b7e67eaf5151c470010ce0e34b57a991151c4700000219bc976caf4e21666866fc5a5b195448a8b30f380010cdf8b4b632af5150e3700115df8b4b57a710b309d7000fc5e9bb657a710b300d70010cdf8b4b454710b308f70010cdf8b4b57a9f0e208670010cdf8b4b454710ac86a70010cdf8b4b57a710b08997866fc5a5b2a454710b309980010cdf8bc776caf4cd96670010cdf8b4b57a8a8b30617866fc5bc34b57a8a8e20f38866fc5a5abd454710b88068
  | 7, 1, 4 => 0x10cdf8abd4547102403970010cdf8b8c696af5151b370010cdf8b4b57a8a8e215770010cda5abd4f88a86402070010cdff34b57a8a8e214670010cdf8bb6760af4e216670010cda5abd4547103e02070010cdf8bb657a710b300b70010ce1533857a8a8b30c870010cda5a2a3885983502070010cdf8abd454710ac848700000219bf1764af4e216660010cdf8b4b640af4b30c870010cdf8b4b454710350397001145f8b4b57a8a8da1517866fc5a5abd47c710b30ba8
  | 7, 1, 5 => 0x10cdf8b5957a8a8e216670010a99c2bd454710b300d70010cdf8b9a57a8a8fb99b70010cdf8b4b454710b305570010cdf8b4b57a894df9667866fc5a5abd454710b30a58000fc5a5b2057a710b300d70010cdf7bb6696af4e216670010cdf8b4b596af5151667001169f8b4b57a8a8e216670010cdf8b4b5d48a8e216678c90cdf8bb6696af4e214680010cdf8b57696af4b30c870010cd5ea2a3885982402070010cdf8b4b454710b306770010cdf8b4b57a8a8a30517
  | 7, 1, 6 => 0x10cda5b195448a8d39667866fc5a5abd454710b30d38876fc5a5abd454710b309580010cdf8bb6696af4dd96670010cdf8b4b5448a8f89667867065a5abd454710b30c88866fc5c634b57a8a8d08c880010cdfb34b57a8a8e21667000d2d5ea7c4547101000d700115df8b4b57a9f10d1c470010cdf8b4b654a411516670010cdf8ba757a8a8e216670010cdf8b4b5e8af5150f370010cdf8b4b57a8a8e215e7866fc5a5abd454710b307880010cdf8bb6670af53e1c47
  | 7, 1, 7 => 0x10cdf8b4b57a9a5151c470010cdf8b4b656a80e21667866fc5db34b57aac0e214680010cdf8b4b592af51516670010cdf8b8c57a8a8f91c470010cda5ada57a8a8e202070010cdf8b9c696af5151a170010cdf8b4b57a8a8a30c87866fc5c634b632af5150c880010cdf8b4b57a894e216170010cdf8bc7696af4d11667000fc5abb4b57a710b300d7001129f8b4b57a8a8e214670010cdf8b4b57a8a8e205e70010cdf8b4b57a8a8e616670010ce0434b57a991151c47
  | 7, 1, 8 => 0x10cdf8b4b57aa4cb30dd70010cdf8b4b57aa28b30c870010cdf8b4b57a8a8e213670010cdf8b4b57a710b302c70010ce1533857a710b309970010cdf8b4b57a8a8e196670010ce0cb4b57a8a8e214670010cdf8bc56968a8e206a70010cdf8b8c57a8a89a8c870010cdf8b4b57a9f1151af7866fc5a5abd454710b310180010cdf8b9a57a9f11519b78c90cdf8bb657a710b30c880010cdf8b4b57a8a8e213b7866fc5a5abd4da8a8e20f388c90ce14b4b57a8a8e21668
  | 7, 1, 9 => 0x8c90cdf8baa696af4e216688c90cdf8bb6696c655e966800119219bf176caf4e214670010cdf8b4b62eae11516678c90cdf8be576caf4e216680010cdf8b4b57a8a8c30c870010cdf8b4b57a8a8a88c87001191f8ba957a8a8e216670010cdf8b4b57a8a8e215b7000fc5a5abd454710a300d70010cdf8bc557a8a8e20487001111f8b4b57a8a8e214678d10cdf8bb6696af53e1c48866fc5db34b57a710b309580010cdf8b4657a8a8b30c870010cda5abd4f87104c8207
  | 7, 1, 10 => 0x10cdf8b4b6328a8a306a70010cdf8b8c6968a8e206a7000fc5a5abd514710b300d70010cda82bd454710b301d70010cdf8b4b4e28a8e206a70010cdf8b4b4547107686a70010cdf8b4b660af5151c470011a619bf176caf4e21667866fc5a5abd454710b88c8800114df8b4b57a8a8e21667866feda5abd454710b30e780010cdf8b4b4546d4b306a7866fc5db34b560a80e21668000fc5c62bd4547109a80d70010cdf8b4b57a8a8e816670010cdf8b4b57a9f1311c47
  | 7, 1, 11 => 0x10cdf8abd4547107684870010cda5b1957a8a8b301c78c90cdf8b4b57a8a8df9668000fc5a5abd454710a880d70010cdf8abd45466cb302f7866fc5db36057a710b30c880010cdf8b4b5968a8b30bc78c90cdf8b7e696af5151c4800115df8bb057a868e216670010cdf8b4b57a8a86403270010cdf8b4b57a8a8c196670010cdf8b4b63eaf4e2166700000219bf176caf4dd9666000fc5a32bd454710b300d70010cdf8bb657a834e20f370010cdf8b4b57a98d151c47
  | 7, 1, 12 => 0x10cdf8b4b57a9c4e211f70010cdf8b8c57a7109a89970010ce0cb4b632af51516678670a1f8b4b57a8a8e214680010cdf8b4b57aa24e216670010cda5b1b632af5151667000fc5a5abd4545c46400d70010cda5abd45472cb302070010cdf8b4b57a945151c470010cdf8b4b57a8a8e216e70010cdf8b1957a8a8a304870010cdf8b8c57a8a8e20487000fc5a5abd2cc3204c80d70010cdf8b4b57a710a309970010cdf8abd4e28a8e204870010cdf8b8557a8a8e21357
  | 7, 1, 13 => 0x119219bf176cc655e9667000fc5a5b1957a8a8b300d70010cdf8b4b4f88a86406a70010cdf8b4657a710b309970010cdf8bb658aaf4e216670010cdf8b8d696af5151c470010cdf8b4b632af51513270010cdf8b4b618af5150f37000fc5a5abd4547101900d70010cdf8b4b4547103e06a70010cdf8bb057a9b9151c47000fc5a5abd454684b300d7866fc5a5abd440710b30f38866fc5b4abd454710b30e480010cdf8b4b5528a8e20f370010cdf8b4b4545183505f7
  | 7, 1, 14 => 0x866fc5f33b6696af4e214680010cdf8b4b40a710b304e7866fc5a5abd44a710b30c880010cdf8abd4f88a86404870010cdf8ba5696af4e216670010cdf8b5757a710b309070010cdf8b4b632a89150f378c90cdf8bcd57a8a8e21668000fc5a5abd454710b780d70010cdf8abd4547103e0487001191f8b3f57a8a8e214670010cdf8b4b57a8a8fb9c4700119219bf1754af4e216670010cdf8b4b57a8a8d516670010cdf8a2a3885983504870010cdf8b4b57a710a88997
  | 7, 1, 15 => 0x118619bf1696af51512f70010cdf8ba4696af4e216678c90cdf8bd376caf4e216680010cde4b4b57a8a8e21667000fc5a5a7c4547103500d70010cdf8b4b57a684b309970010cdf8b4b608af5151667000fc5a5abd4545982f80d78d10cdf7bb6696af4e21668866fc5a5abd454710978f3886701da5abd454710b30f380010cdf8b4b57a8a8fe1157866fc5d02bd454710b30c880010cdf8bcf6968a8e21667866fc5a5abd4547c4b310880010cdf8b4b6328a8ca8f37
  | 7, 2, 0 => 0x10cdf8bd3696c653e22a7866fc5dbbb6696af4e216680010cdf8bc576cd2d5e9a370010cdf8b4b57a894e214670010cdf8b4b632af4b309970010cdf8b4b57a9f0e213970010cdf8b4b57a9f1151c470010cdf8b4b5b2af5151c47866fc5a5abd4f88f9151c480010ce0d34b57a710b30a370010cdf8b4b57a7104c83278af0edf8b4b57a8a8e216680010cdf8bb657a88ce216670010cde9bc9696c651516670010cdf8bb66e2af4e216670010cdf8b4b57a8a90092f7
  | 7, 2, 1 => 0x10ce0434b632af51513d78770cdf8b4b57a8a8e216680010cdf8b4b6328a8b307070010cdf8ac5454710b304270010cdf8b4b57a8a8e20277000fc5a5abd3885c44c80d70010cdf8b4b62aaf51516670010cdf8b4b6328a8b306670010cdf8ba057a8a8e214670010cda5b2a454710b30207001179f8b4b5608a8e21667000fc55ea7c4547102400d70010cdf8bb6696af54816670010cdf8b4b632af51517170010cdf8b4b5b48a8e206a7001151f8b4b57a868e21667
  | 7, 2, 2 => 0x10cdf8abd2cc3202403e70010da19bf176caf4e216678af0cdf8bb6696af4e216680010cdf8b4657a894e216670010cda5abd454710a30e870010cdf8b4b57a5984c85f70010cda5abd454794e202070010cdf8b4b632bc55ea2a70010cdf8bb6732af4e216670010cdf8ada57a8a8e204870010cdf8b4b57a8a8f51c470010cdfcb4b57a8a8b30c170010cda7b4b57a8a8e216670010cdf8bb6696af54116670010cdf8b4b634c655ea2a70010cdf8b4b57a924e21467
  | 7, 2, 3 => 0x10cdf8bc757a8a8cd9667001139f8b4b57a8a8da16670010ce0034b57a8a8e216670010cdf8bb6696af4798c87866fc5a5abd4546b4b30f380010cdf8abd4f87104c84870010cdf8bb657a9f12c9c470010cdf8b84696af5151c47001191f8b3f632af51516670010cdf8bc1696af5151c47866fc5a5abd454710b30b088cf0cdf8bb6696af4e216680010cdf8b4b57a8a8b311670010cdf8abd3aa710b309970010cdf8b9a70aaf5151c470010cdf8b4b4f87104c86a7
  | 7, 2, 4 => 0x10cdf8b4b57a919150c870010cdf8b4b57a8a8b30c67000fc55e9c42cc1201f00d70010cdf8bc9696c651516670010cdf8b52454710b306570010cdf8bd7696af5151c470010cdf8b4b57aa20e216670010ce14baa696af4e216670010cdf8b4b57a949151c470010cdf8b4b57a8a8e21687866fc5beb4b656af5151c480010cdf8b4b57a710b303e70010cda5abd454710ae82070010cdf8bd3696bd11516670010cdd1b4b57a710b302070010cda5abd454710b301e7
  | 7, 2, 5 => 0x10cdf8bb057a8a8e216670010cdf8ba0632af5151667866fc5a5abd454710b307580010cdf8b4b57a8b4e216670010cdf8b4b57a710b302d70010cdf8bb657a66cb30c87866fc5db34b5ccaf4e21668000fc5a5b0557a8a8b300d70010cdf8b4b57a99d151c470010cdf8bb6696af4e215570010cdf8b4b632af5129667866fc5c634b57a8a8e20bc80010cdf8bb6696af52f1c470010cdf8abd454710b30497866fc5db34b57aa7ce216680010cdf8b4b57a8e5151667
  | 7, 2, 6 => 0x10cdf8bb6684af4e216670010cdf8b4b5a28a8e214670010cdfdb4b57a8a8e20e77866fc5a5abd4dc8a8e209980010cdf8b8c696af5151bc70010cdf8b6b57a8a8e214670010cdf8b4b57a954e214670010cdf8bd376ca6ce216670010cdf8bb65daaf4e216670010ce14b7e696af5151c470010cdf8b73696af5151c470010cdf8bd1718af5151c47000fc5db34b57a7107980d70010cdee34b57a8a8e21667866fc5db34b57a710b310b80010cda5ae9454710940207
  | 7, 2, 7 => 0x10ce11bb6696a88e216670010cdf8b4b60aaf4b309970010cdf8b4b57a710a50997866fc5aeb4b57a8a8e216680010cda5abd4547c4b302070010cda5abd4f8710900207000fc5db2bd38866cb300d70010cdf8b4b57a9e9129c470010cdf8b4b57a8a86408670010cdf7b4b57a8a8e21667000fc5a5abd48c8a8e200d7866fc5a5abd45476ce216680010cdf8b4b57a8a8ee8de7000d2d5eaa3454710b300d70011a9f334b57a8a8b30c87000fc5a5abd434710b30037
  | 7, 2, 8 => 0x10cdf8b4b57a880e20f370010cdf8b4b57aa58e216670010cdf8b6957a8a8e20e470010cdf8b4b5daaf51512f70010cdf8b4b46c710b306a7866fc5c6369696af5151c480010cda5b38632a89151667866fc5a5abd454710b30fc88c90cdf8b4657a8a8e216680010cdf8b8c696ca9151c4700115df8b4b57aa410d16670010cdf8b4b5e8af53e22a78c90cdf8b4b57aa28e216680010cdf8b4b57a8a8dd96670010cdf8baa6fcd2d5e9c470010cdf8b4b45463cb306a7
  | 7, 2, 9 => 0x10cdf8bb6696af4e21597001045a5abd45469cb300d70010cdf8b4b57aa19151667866fc5b034b57a8a8e214680010cdf8b4b57a674b309970010ce0d34b57a84ce20f370010cdf8b4b57aa413722a70010cda5abd454710b3012700117df8b4b5608a8e215970010cdf8b4b5708a8b30c87000fc5a5abd4547104300d78af0cdf8bb6670af4e21668866d2d8cb0157a8a8b30c880010cdf8b4b57a918e209970010cdf8b4b454710b304f70010cdf8b4b57a710b30e17
  | 7, 2, 10 => 0x10cdf8b4b57a8a8e208770010cdf8ba3718d2d5e9c470010cdf8bb6696af4e203970010cda5b19602af51514670011a9f334b57a710b309970010cdf8b9b696af5151c470010ce03b4b57a8a8e20f370010cda5abd3885981482070010cdc634b602af5151c47866fc5c634b632af5150f3800117da5ab0454710b302070010cdf8b9f57a8a8e21667866fc5a5abd4d08a8e20c888c90cdf8b4b57a8a8d09668867065a5abd454710b30f38866fc5c634b57a8a8d08f38
  | 7, 2, 11 => 0x10cdf8abd454794e2048700115df8b4b57a868e215570010cdf8b4b57a7104c88678bb0cdf8bb6696af4e21668000fc5a5abd526634b300d70010cdf6b4b632af51516670010cdf8b8567eaf5151c478c90cdf8bb657a710b30f388bd0cdf8b8c696af5151c48000fc5a5ab8454710b300d78af0cdf8b87696af5151c480010cdf8b4b4547109405870010cddb34b57a710b302070010cdf8b4b454794e206a70010cdf8b2a454710b304870010cdf8b4b57a8a8df9617
  | 7, 2, 12 => 0x10cdf8b4b454710ae86a70010cdf8ba3696710b306a70010cda5abd454710ba16670010cdf8bb66a0af4e216670010cda5b01454710b306a70010cdf8b8c696abd151c470010cdf8bb657a9f1069c470010cdf8b8c6d2af5151c470010cdf8b8c696c015ea2a70010cdb4b4b57a8a8e202070010cdcbb4b57a8a8b302078c90cdf8b4b57a8a8b305f80010ce08b4b57a69cb309970010cdf8b4b57a8a8ec9667866fc5e9bb6742af4e21668866fc5db34b57a710a30c88
  | 7, 2, 13 => 0x10cdf8b4b5529f1151c47001145f8b4b57a8a8da0f370010cdf8aa4454710b30487866fc5a5abd454710c39468866fc5b034b632af51516680010cdf8b4b66292d151c470010cdf8b8c696af5151f170010cdf8b4b57a8a8e211870010cdf8abd454710ae84870010cdf8ba357a710b30487866fc5a5abd454710b88f38866fc5f2bb6696af4e214680010cdf8b4b454710b304370010cdf8b4b570710b309970010cd80abd454710b304870010cdf8b4b57aa01151667
  | 7, 2, 14 => 0x878fc5a5abd454710b30c480010cdf8ae9454710940487000fc5a5abd454710b600d7866fc5a5abd454710b30cb80010cdf8bc576cd2d5e9c478c90cdf8bb657aa88e216680011a9f334b57a894e216670010cdf8b4b57aa5d151c47866fc5db36057a8a8e216680010cdf8b4b618af53e22a70010cdf8bc5696af4e202970010cdf8b4b57a8a8e214d70010cda5b1957a8a87982070010cdf8b4b57a8a8d68f378670a5a5abd454710b30c880010cdf8b4b57a8a8f71667
  | 7, 2, 15 => 0x10cdf8b4b57a884e216670010cdfab4b57a8a8e216670010cdf8b4b57a8a8b308c70010cdf8bb657a7c8e21667866fc5d534b57a710b30c880010cdf8b4b57a8a8e29667866fc5db34b632af4b30c880010cdf8b4b57aa311516670010cdf8b4b6329f11519570010cdf8abd4546a0b304870010cdf8bb6696b6d5e9c470010cdf8b4b4547c4b306a70010cdf8b4b4f87109006a70010ce14b4b57a8a8e214670010cdf8b4b632af53422a70010cdf8b4b632a893e22a7
  | 7, 3, 0 => 0x866fc5a5abd454710b310d80010cdf8bb6696af4e20ed7866fc5a5abd454710b30c980010cdf8b8c696af4e202970010cdf8b4b66caf50516670010cdf8b4b57aa41151667866fc5f434b57a8a8e216680010cdf8b4b57a8a8798517866fc5a5abd454710b31068866fc5a5abd454710b30d8800117df8b8c696ac1151c47866fc5dbb4b57a8a8e216680010cdf8bc5696af5151a370010cdf8abd4547c4b304870010cdf8abd4f87109004870010cdf8b4b638af51512f7
  | 7, 3, 1 => 0x10cdf8b4b570894e2166700115da5abd434710b302070010cdf8b4b57a8a8e211a70010cdf8bb6696adce216670010cdf8bb6718d2d5e9c478790cdf8b8c696af5151c480010ce0434b57a8a8e21617866fc5a5b1957a9f11509988970cdf8bb6696af4e216680010cdf8bb6696af5389c470010ce14b4657a8a8e21667866fc5a5abd44a710b30f388af0cdf8b85696af5151c480010cddb33857a710b30207866fc5debb6696af5151c488c90cdf8b8c696af5151bb8
  | 7, 3, 2 => 0x112a03b4b57a8a8e214670010cdf8b4b57a8a8e214970010cda5abd4547108b82078870cdf8b4b57a8a8e21668866fc5a5abd454710b30cf80010cdf8b4b57a8a8e2035700117e19bf17a6ed8e216670010cdf8b4b60caf51516670010cdf8b4b57a8a8e214f7866fc5a5abd4546fcb30c880010cdf8baa696af4e214670010cdf8b4b57aa09151667866fc5d02bd454710b30f38866fc5bf34b57a8a8e20c880010cdf8b4b57a941151c470010cdf8bb6696c655e9467
  | 7, 3, 3 => 0x866fc5a5abd454710b08c88866fc5a5abd454710b30ea80010cdf8b4b5c48a8e212870010cdf8b4b3885983502970010cdf8b4b57a8a8e217370010cdf8bc0754d2d5e9c470010cdcd2bd45466cb302070010cdf8b4b57a9fd1516670010cdf8bb468caf4e216670010cdf8b4b632af529a2a78cf0cdf8b4b57a8a8e21668866fc5a5abd454770b30f380010cdf8b97718d2d5ea2a7866fc5a5b0b5daaf51516688af0cdf8bd3696c651516680010ce03b4b57a8a8a30c87
  | 7, 3, 4 => 0x866fc5a5abd454710a300680010ce14b4b632af515166700117df8ab0454710b304870010cdf8bb6696af4e207c70010cdf8b4b5f88a8b30c870010cda5abd426710b301170010cdf8bb6696710b306a7866fc5a5abd454710a310e80010cdf8b4b57a8a8798c870010cdf8b4b57a8a8df94670010cdf8b4b656814e216670010cdf8b4b57a8a8e217f70010cdf8b4b5aeaf5151c470010cdf8b8c696af5151a370010cda5abd4dc8a8e202070010cdf8b4b57a8a8a58c87
  | 7, 3, 5 => 0x10cdf8b4b57a979151c470010cdf8b696968a8e206a70010cdf8b976968a8b306a78810cdf8b4b57a8a8e21468866fc5a5abd454710b307480010cdf8b4557a8a8e216670010ce0cb4b57a8a8e20f370010cdf8bb657a710b3048700101da5abd454710a300d70010cdf8b4b57a918e207c70010cdf8b4b57a995151c470010cdf8b4b57a8a8f89157866fc5a5abd454710b30f880010cdf8abd3885982402970010cdf8bb6696af53e0c87866fc5c634b57a8a8e20d28
  | 7, 3, 6 => 0x119219bf176caf4e20f370010cdf8bd35368a8e21667000fc5a5afc454710b300d70010ce1534657a8a8e21667866fc5a5abd4f88a8e20ac8000fc5a5abd4547107980d70010cda5abd454710a301670010cdf8bc576cce15e9c47866fc5a5abd454710b310b8866fc5a5abd454710b30c780010cdf8b4657a8a8df96670010cdf8abd39e5982403e70010cdf8b4b57a8a8e215570010cdf8b4b57a8a8e212170010cda5abd4c4710b302070010cdf8b4b5e4af5151667
  | 7, 3, 7 => 0x8c70cdf8b4b57a9f1151c480010cdf8b4b668af515166788f0cdf8bb6696af4e216680010cdf8b4b5508a8e21467000fc5db34b57a9f0e200d70010cdf8baa696c655e96670010cdf8b3a57a710b309970010cdfbb4b454710b306670010cdf8bd3632bb51516678c90cdf8b8c67eaf5151c4800117e19bf1764af4e216670010cdf8b6957a8a8e204870010cdf8b9757a8a8b304870010cdf8b4b632ba1151667866fc5e9bb657a710b30c880010cdf8b8c5aaaf5151c47
  | 7, 3, 8 => 0x10cdf8b4b57a8a8e217a70010ce11b4b5448a8e216670010cdf8b7e696c655ea2a70010cda5abd4547107d02070010cdf8bd376caf4e214670010cdf8b4b57a8a8e214770010cdf8b4b6328a87986a7866fc5e6bb657a8a8e216680010cdf8b4b644c651516670010cdf8bb6696b695e9c470010ce03b4b57a710a309970011aa0234b57a8a8e216670010cda5b0157aa4d1516670010cdf8b4657a8a8e216170010cdc634b57a8a86402070010cdf8bba76cd2d5e9c47
  | 7, 3, 9 => 0xfc5a5b1957a8a89780d7866fc5a5b2057a710b30c880010cda5a2a2cc320350207000e31a5abd4547101000d700115df8b8c696af50d1c478d10cdf8bc576cd2d5e9c48866fc5a5b1957a8a8b300680010cdbeb4b57a8a8e202070010cdf8b4b57a8a8e516670010cdf8b1957a8a87984870010cdf8b4b5f8710b309970010cda5abd462710b301a70010cdf8bb6718ce15e9c470010cdf8b6c57a8a8cd96670010cdf8b4b57a710798997866fc5a5b1957a8a8b310e8
  | 7, 3, 10 => 0x10cda5b0157a8a8da16670010cdf8b4b57a9c50d1c470010cd5ea2a2cc3202402070010cdf8b93696af51516670010cdf8b4b618a891516670010cdf8b4b57a8a88a8ac70010cdf8abd4543202403978810cdf8b4b632af51516680010cdf8b4b632af51516170010cdf8b4b57a9f1101c47866fc5adb4b57a8a8e216680010cdf8b4b4543cc3505f70010cdf8b4b57a8a8fa9c470010cdf8b516968a8e216670010cdf8abd4547102404170010cdf8b4b57a8a8e207f7
  | 7, 3, 11 => 0xd2d151c42cc1a81000d700115df8b4b434710b306a70010ce1533857a8a8e214670010cdf8bb657a710b30a770010cdf8b4b654814e21667001191f8b3f57a8a8e20f370010ce0d34b57a9f1099c470010ce0db4b57a9f1151c470010cdf8b4b640af4e214670010cdf8bb6670710b306a70010cdf8bd376ca80e216670010cdf8b4b57a971151c470010cdf8b77696af5151c470010cdf8b4b57a8a8e215970010cdc2b4b57a8a8e202070010cdf8b9a718af51519b7
  | 7, 3, 12 => 0xfc55ea2a3881201c80d70010cdf8b4b57a8a8e213f70010ce03b4b57a9f1151c470010cdf8baf696af4e21667000fc5a5abf454710b300a70010cda5abd454710b302078d10cdf8bb6696adce216680010cdf8b4b57a8a4e216678d10cdf8bb6718d2d5e9c480010cdc634b57a7104c82070010ce11b4b5c4a89151c470010cdf8b4b57a8a8e20397001135f8b4b57a8a8e21667866fc5c634b57a8a8d08d480010cdf8b5957a8a8b30c87000fc5db2bd3885980680b7
  | 7, 3, 13 => 0x10cdf8bb657a710b304d7000fc5a5acb57a8a8b300d7866fc5a5abd454710b30a080010cdf8b9a45466cb306a70010cdf8b4b57a8a8e210670010cdf8b8c696af5311c470010cdf8bd376cc655e9667001129f8b4b57a8a8a30c870010cdf8b57696af4e214670010cdf8b4b57a8a8e21677000af5151c42cc1201000d7866fc5a5b3f57a9b5151c4800115df8abd434710b30487866d2d8cb0157a8a8b30f380010cde9b4b6328a8b302070010cdf8b4b632af4978997
  | 7, 3, 14 => 0x10ce0d34b57a894e216670010cdf8b4b57a90d151c470010cdf8b4b57a8a8e203170010cdf8b56696af4e21667866fc5a5b1957a9f11507c80010cdf8abd4dc8a8e204870010cdf8bd35e8a6d151667866fc5db34b57a710b30bc80010cda59c42cc2643502070010cdf8ba057a8a8e20f370010cdf8b8c696bc55ea2a70010cdf8b4b57a894e20f37866fc5a5abd4d08a8e20f380010cdf8b4b4dc8a8e206a70010d1a5abd454710b301f7866fc5a5abd454710a30c88
  | 7, 3, 15 => 0x10cda5b0157a8a8b312f7866fc5db34b57a710a30f38866fc5a5abd454710c30c88866fc5a5abd454710a88c880010cdf8b4b57a9e1151c470010cda5ae257a8a8e202070010cdf8bd36968a8b305170010cd5e9c42cc2642402070010cdf8b4b4c4710b306a70010cdf8b4b57a8a8ee0f37866fc5a32bd454710b30c88000fc5a5abd4545186400d70010cdf8b4b57a8a8d996670010cdf8bd176caf4e216670010cdf8abd388264240397866fc5a5abd514710b30c88
  | 7, 4, 0 => 0x10cdf8b4b57aa28e214670010cda5b1957a9f11502070010cdf8b4b57a8a8e20f870010cdf8b4b57a8a8e208470010cdf8b4b57a9f1151ad7866fc5a5abd454794e20b58866fc5bf34b57a8a8e203480010cdf8abd4c4710b304870010cdf8bd9696af5151c470010ce15338632af5151667001145f8b4b57a9f1151b470010cdf8b8c696af5151ce70010cdf8b4b57a8a8e212e70010cdf8b4b596af4b309970010cdf8b4b640c655e96670010cdf8bbc696af5151c47
  | 7, 4, 1 => 0x866fc5a5abd454710a30e780010cdf8bb6696ca8e21667001129f8b4b57a710a309970010cda5abd4547109e8157866fc5a5abd4dc8a8e207e80010cdf8bb657a710dd96670010cdf8b57696c655e9667866fc5a5abd454684b30c880010cdf8bbf696af5151c470010cdf8b4b60caa5151667866fc5c2b4b57a8a8e204880010cdf8b4657a8a8e214670010cdf8b8c6968a86406a70010cdf8bc5696af4e213970010cdf8bc5696af5151c47866fc5a5abd454710b30058
  | 7, 4, 2 => 0x10cdf8bb66aeaf4e216678670a5a5abd454710b30f380010cdf8b4b4546a4b306a70010cdf8b4b57a945150c870010cdf8b4b5d28a8f892870010cdf8b4b57a710b305070010cdf8b4b632ab11516670010cdf8b4b4547107d06a70010cdf8bb6722af4e21667866fc5a5b1957a8a8b30c88866fc5db369696af4e216680010cdf8b8c57a8a86404870010cdf8b5757a710b30297866fc5a5abd454710a30da80010cdf8b4b57a5186409970010cdf8b4b5b6af5151c47
  | 7, 4, 3 => 0x10cdf8b4b56e8a8e216670010cdf8b8c696af5151c47866fc5c634b57a8f9151c480011a9f334b57a8a8df96670010cdf8b4b57a9c5151c470010cdf8b4b57a7109b09970010cdf8b4b57a8a8e20ed70010cdf8b4b57a8a8d094670010cdf8abd4547107d04870010cdf8b4b57a710b30bb7000fc5c634b4547103500d70010cdf8b4b57a8a8da96670010cdf8b7d6968a8e206a70010cdf8bb6696af4f29c470010cdf8bb657a979069c47866fc5a5abd4da8a8e20998
  | 7, 4, 4 => 0x8c90cdf8bb6696af53e1c48000fc5a5abd4a28a8e200d7000fc5a5abd454710b700d70010cdf8a2a2cc320350487866fc5db34b57a710b30e080010cda5af457a8a8b30207000fc5c62bd4547102400d70010cdf8b8c57a8a8d09357000fc5a5abd3885184c80d78c90cdf8b4b5f88a8e216680010cdf8b7d57a8a8e204870010cdf8bd3718d2d8ca2a7866fc5a5abd4545986405f80010cdf8b4b632af5151467866fc5a5abd454710b301480010cdf8b4b57a9f1150517
  | 7, 4, 5 => 0x8bd0cdf8bb6696af4e216680010cdf8b4b60eaf51516670010cda5abd454710b305470011a9f334b57a8a8e216170010cdf8b4b57a8a8e216d70010cdf8bb657a710b30d670010cdf8bb6696af4e215d70010cdf8b8c632af51513570010cdf8b8a696af5151c47866fc5d534b57a710b30f380010cdf8b856968a8e206a70010cddb34b602af4e21667866fc5db34b632af4b30f380010cdf8b4b57a8a8fb8c870010cdf8b4b57a8a8b308d70010ce0cb4b57a84ce21667
  | 7, 4, 6 => 0x866fc5bf34b57a8a8e20f380010cdf8b4b632af515151786f0cdf8bb6696af4e216680010cdf8bb657a710cc96670010cdf8b4b57a8a8e207c70010cda5ac3454710b302070010cdf8b4b454710b306a70010cde4b4b57a8a8b30c87000fc5c6b4b57a8a8e200d7866fc5f13b6696af4e216680010cdf8b8c6967104c86a70010cdf8b8557a8a8e204870010cdf8b4b57a8a8a305f70010cdf8b46632af51516670010cdf8b4b632af54516670010cdf8bcf6968a8b30c87
  | 7, 4, 7 => 0x10cdf8b4b57a8a8e20ee70010cdf8b4b57a944e209970010cdf8abd454710b304870010cdf8b4b57a8a8e20f670010cdf8b8c57a7104c8487866fc5db34b57aac13e1c480010cdf8b4b5708a8df96670010cdf8b4b57a898e21667000fc5a5abd4547dce200d7866fc5a5b1957a8a8b30da8866fc5a5abd4546fcb30f380010cdf8b4b57a9f1150c87000fc5151c42cc1a82400d70010cdf8bb6696ba4e212870010cdf8bd3640af4e21667866fc5a5b1957a8a8b30e78
  | 7, 4, 8 => 0x10cdf8bb6696af4f89667866fc5a5abd440710b309980010cdf8b4b454710be85c70010cdf8b4b5708a8e216170010cdf8ba6696af4e216670010cdf8b4b632af51503270010cdf8abd428710b30487000f25a5abd454710b300d7866fc5a5abd454710b08f380010cdf8b4b57a8a8e215270010cdf8abd454710a404870010ce0cb4b57a9f1151c470010cdf8b4b57a8a8d083270010cd9c2bd454710b300e7000fc5e7b4b454710b300d70010cdf8bd36328a8b30487
  | 7, 4, 9 => 0x10cdf8b4b57a7dce209970010cdf8b4b57a8a8d0146700115df8b4b654868e216670010cdf8b4b57a6a8b309970010cdf89c42cc2643504870010cdf8b4b5f28a8e21667000fc5a5b1957a8a8b880d700119219bf176caf53e1c470010cdf8bba696af5151c47000fc5a5b1957a5984c80d7000fc5a5abd4f88a8e200d7000fc9a5abd454710b300c70010cda5b19602af5150f37866fc5a5abd4545986d05f80010cdf8b4b5448a8e212f70010cdf8b4b57a909151c47
  | 7, 4, 10 => 0xfc5a5ab0454710b300270010cdf8b4b57a8a8e208870010cdf8b4b6329f11506a70010cdf8ae257a8a8e204870010cdf8b4b57a8a8d616670010cdf8b4b57a5986403e70010cdf8bcf696710b309970010cdf8b4957a8a8e21667866fc5a5abd454710b307e8866fc5a5b0557a8a8b30c888c90cdf8bb6760af4e216680010cdf8b4b5b4af5151c470010cdf8b4b57a758e216670010cdf8b4b57aa511516670010cdf8b4b5c48a8e206a70010cddb2bd41a710b30207
  | 7, 4, 11 => 0x866fc5db34b57a710b30c188d10cdf8bc5696af5151c480010cda5aa9454710b30207866fc5a5abd4728a8e21668866fc5a5abd454710b30c680010cdf8b4b6549b9151c47000fc5a5abd4545988b00d7866fc5a5abd454710a310480010cdf8b4b5d292d151c47866fc5e9bb657a710b30f380010cdf8b4b632ab9151667866fc5a5abd454710b310280010cde4b4b57a710b30997000fc5a5abd454710b894670010cdf8abd3885182403e70010cdf8b4b57a710b309b7
  | 7, 4, 12 => 0xfc5a5abd3885981f00d78c90cdf8bb6696af4dd96680010cdf8ba057a945151c470010cdf8b4b664af4e2166700000219b4b602af51512f6866fc5db2bd38866cb30c880010cdbc34b57a8a8e2020700117df8bb6696ac0e216670010cda5b0c57a8a8b302070010cdf8bdf5daaf51516670010cdf8bb057a8a8b30c870010cdf8b8c696bd15ea2a70010cdf8b1957a9f11504870010cdf8b57696af4ce96670010cdf8b4b60aaf51514670010cdf8b4b57a9f0e20997
  | 7, 4, 13 => 0x117df8bce6968a8e216670010cdf8bb657a710cd94670010cda72bd454710b302070010cdf8b4b57a8a8b305370010cdf8b57696af4e208670010cda5b19454654b302070010cdf8bd35408a8e216670010cdf8b4b57a8a8b30ca70010ce0cbb057a8a8e216670010cda5b195448a8b302070010cdf8b4b5a68a8e21667866fc5a5abd454710b309f8001191f8bcf67e8a8e216670010cdf8b4b57aa55151c478790cdf8bb6696af4e216680010cdf8b4b4f88a83505f7
  | 7, 4, 14 => 0x10cdf8b4b58caf4e216670010cdf8b4b57a8a8b891670010cdf8b4b57a9dd151c470010cdf8b4b57a8a8e215a70010cdf8bb66d2d2d5e9c478d10cdf8b8c696af5151c480010cdf8bb672ed2d5e9667866fc5a5abd4547106408680010cdf8b4b5e88a8b306a7001191f8b3f57a9f1151c47000fc5d82bd454710b300d70010cdf8bc576caf5069c470010cdf8b4b57a8ace21667866fc5a5b2057a710b30f380010cdf8b4b57a8a8df1667000fc5a5abd45a710b300d7
  | 7, 4, 15 => 0x10cdf8b4b57a9f1129c470010cdf8abd454710b302e70010cdf8b4b5448a8b30517866fc5a5abd454710b30fd8866fc5a5abd4da8a8e207c80010cdf8b1957a5982403e7866fc5b2b4b57a8a8e21668866fc5db34b57a710b30d280010cdf8abd46a710b303e70010cdf8af457a8a8b304870011a9f334b57a8a8e214670010cdf8b4b57a8a8e59667866fc5a5abd4547109790680010cdf8bb657a710b304470010cdf8bb6696af4d196670010ce14b4b57a8a8e20f37
  | 7, 5, 0 => 0x10ce08b4b602af51516670010cdf8b4b57a8a8c796670010cdf8b4b57a918e20e070010cdf8b52696c6515166700119219bf176caf4dd96670010cdf8bb6718af5069c470010cdf8baa696af4e20f370011a9f334657a8a8e216670010cdf8bb057a710b309970010ce08b4b57a8a8d394670010cdf8ba057a9f1151c47000fc5a5abd4546ecb300d70010cdf8bb6696c655e8f370010cda5abd454734b30197866fc5a5ab8454710b30c880010cdf8b4b454654b30517
  | 7, 5, 1 => 0x10cdf8b4b5708a8e214670010ce0434b5bcaf5151c470010cddb34b57a5986402070010cdf8bde696af5151667866fc5a5abd454710a30f380010cdf8b4b57a8d8e216670010cda5abd4da8a8e202070010cdf8b4b5e8b695ea2a70010cdf8b4b632af52322a70010cdf8abd454710b302b70010cdf8b6e57a8a8e216678c90cdf8bb667eaf4e21668866fc5a5abd454710c096680010cdf8b4b57a8a8fb1c470010cdf8b4b57a8a8de16670010cdf8b4b45474cb305f7
  | 7, 5, 2 => 0x10cdf8b8c696c315ea2a70010cdf8b4b57a6ecb309970010cdf8b4b57a8a90090e70010cda5b3357a8a8e216670010cdf8bb641a710b306a70010ce0134b57a8a8e216670010cdf8b4b57a8a8e20b17866fc5c62bd4547109a8f38866fc5a5abd454710a30ad80010cdf8b8c696aa5151c470010cdf8b4b57a8a8df8f370010cdf8b4b57a3204c8867866fc5db34b57a710b302880010cdf8bb6632af4cd96670010cdf8b4c57a8a8e216670010cdf8b4b57aa4cc69467
  | 7, 5, 3 => 0x10cdf8b4b57a9f0e210b70010ce03b4b5508a8e214670010cdf8b8c696c655122a70010cdf8b4b57a8a8e218578c90cdf8b4b57a8a8fb9c48000ed9a5abd3885981000d7866fc5a5abd454710a88f380010cdf8b4b57a97d151c470010cdf8b465708a8e216670010cdf8abd3885d82403e70010cdf8b4b65cc815e9c47866fc5a32bd454710b30f380010cdf8b4b6548a8e216670010cdf8b4b5d68a8e216670011a9f334b632af5151667866fc5a5abd514710b30f38
  | 7, 5, 4 => 0x10cdf8b786968a8e206a70010cdf8b4b57a8a90011470010cdf8b4b6188a8b306a70010cdfab4b57a8a8b305170010cdf8bcb76caf4e216670010cdf8b4b57a8a8e096670010cdf8b4b632a791516670010cdf8b4b57a710c008670010cdf8b8c696c651519570010cdf8b7b696af5151c470010cdf8abd454710b30aa7000fc5a5abd3882644300d70010cdf8b4b57a8a8f29c470010ce0ab4b57a8a8e216670010cda5afc5f08a8e216670010cdf8b4b632af5150867
  | 7, 5, 5 => 0x10cdf8b4b57a8a8e2182700115e19bf1760af4e216670010cdf8b4b57a8a8d392f70010cdf8b6d57a8a8e216670010cdf8b4b57a880e215970010cdf8aa9454710b304870010cdf8b4b57a8a8e207e70010cdf8bb6696af5371c47001191f8b3f57a8a8dd9667866fc5a5abd454710b30cc80010cdf8bc557a965151c470010cdf8bb670aaf4e21667866fc5a5abd454684b30f388c90cde4b4b57a8a8e216680011a1f8ba9696af4e216670010cdf8bb6734af4cd9667
  | 7, 5, 6 => 0x866fc5a5abd454710b30af80010cda5abd440710b302070010cdf8bb663aaf4e216670011aa19b4b5c4af5151c470010cdf8bd36888a8e216670010cdf8b4b5488a8e216670010cdf8bd376caf4e20f370010cdf8b4b57a8a8e215d70010cdf8ba3696af4e216670010cdf8b7857a8a8e204870010cde9b4b632c051516670010cdf8b4b632ae11516670010cdf8b0c57a8a8b304870010cdf8bc576cd2d5e8c870010cda5b0157a8a8e21667866fc5a5b1957a8a8b30f38
  | 7, 5, 7 => 0x10cdf8b4b57a8a8d416670010ce03b4b57a8a8e213c7000fc5e2bb6696af4e200d70010cdf8b4b55e8a8e216670010cdf8b8c57a965151c470010cdf8b4b600af51516670010cdf8b4b57a950e216670010cdf8abd45481ce216670010cdf8b4b5d28a8e21287866fc5a5abd4545987985f80010cdf8b19454654b304870010cdf8b4b5d08a8e212770010cda5b0b602af51516670010ce16b74696af5151c478ad0cdf8bb6696af4e216680010cdf8b195448a8b30487
  | 7, 5, 8 => 0x8bd0cdf8b4b5c4af5151c48866fc5a5abd454710b310580010cdf8bb6696af4fd1c470010cdf8b4b57a8a8f896670010ce1533857a8a8e20f370010cdf8b4b57a9f0e212070010cdf8b4b5d08a8e21287866fc5b034b57a9f1151c480010ce0cb4b57aa41151667866fc5ed34b57a8a8e216680010cdf8b4b5528a8e211570010cdf8b4b640af4e20f370010cda5abd4547109782070010cdf8b4b57a8a9009917866fc5f734b57a8a8e214680010cdf8bb6718d2d5e8c87
  | 7, 5, 9 => 0x10cdf8b4b656814b30c870010cdf8b57696af4e20f378830cdf8b4b57a8a8e216680010cdf8b4b4da8a8e206a70010cdf8bb66fad2d5e9c470010cdf8b4b632ad1151667000fc5a5abd5208a8b300d7866fc5a5b1957a8a8b30c48866fc5c634b57a8a8e20ac80010cda5b19602af53e22a786701da5abd454710a30c880010cdf8b4b632af52c22a70010cdf8b4b632af5151447866fc5c634b652af5151c480010cdf8bb6696af4e20fa70010cdf8b76696af5151c47
  | 7, 5, 10 => 0x10cdf8b4b57a8a8e208970010cdf8bb657a5986404870010cdf8b4b57a8ece21667866fc5db34b57a9f0e20c880010cdf8b4b65eaf5151c470010cdf8abd4da8a8e20487866fc5a5abd454710b30b58866fc5a5afc454710b30c888af0cdf8b8c696c655ea2a80010cdf8bb63885983506570010cdf8bb6696bdd5e9667000fc5a5abd5048a8b300d78c70cdf8b8c696af5151c480010cdf8bb66965986406a7866fc5a5abd454710a58c88000fc5db38c696af4e200d7
  | 7, 5, 11 => 0x10cdf8b4b5f88a8e214670010cda5abd4546b4b302070010cdf8b4b57a710b30297000fc5db34b3885983500d7000fc5a5abd4543cc6400d70010cdf8b4b57aa40b30997000fc5a5b2b40a710b300d700117df8b4b5608a8e216670010cdf8a9b454710b30237001145a5abd4546d0b3020700115df8b4b57a9b90d1c470010cdf8b4b57a8a8bd05170010cdf8bcd696c651516670010cdf8b4b57a8a8aa8c870010cdf8bb670ad2d5e9c470010cdf8b4b57a979150c87
  | 7, 5, 12 => 0x10cdf8b4b57aa28e20f370010cdf8abd436710b30487000fc5a5abd4bc8a8e200d70010cdf8b4b57a73cb303e7000fc5db2bd3885982400d78ab0cdf8bb6696af4e216680010cdf8b8c696af5101c47866fc5d02bd454710b309980010cdf8b8e57a8a8e216670010cdf8bd376cd2d8c96670010cdf8b4b57aa08b309970010cdf8bb6696af4e21667866fc5db34b57a8f8e216680010cdf8b4b57a7108d09970010cdf8bd35368a8b30c87866fc5a5b0557a8a8b30f38
  | 7, 5, 13 => 0x10cdf8b4b57a710b30647000fc5e9a9b454710b300d7866fc5db2bd38866cb30f380010ce0d38c696af5099c470010ce11b4b5448a8b30c87866fc5a5abd4888a8e216680010cdf8b4b57a8a8f09c470010cdf8b4b57a8a8fc14670010cdf8b69696af5151c470010cdf8b97696af51516670010cde6b3857a8a8e216670010cdf8b4b5f8a28e216670010cdf8b4657a8a8e20f370010ce14bcf6968a8e21667866fc5a5b1957a8a8978c88000fc5a5abd454710aa80d7
  | 7, 5, 14 => 0x10cdf8bb6696b895e9c470011a9f334b5708a8e216670010cdf8b4b454670b306a70010cdf8b4b658af5151c470010cdf8b7057a8a8e216670010cdf8bb667aaf4e216670010ce03b4b632af51514670010ce03b8c696af5151c470010cdf8b4b440710b306a70010cda5abd4545982882070010ce03b4b57a9c5151c470010ce14b4b57a9f1151c47866fc5a5abd454710b30db80010cdf8b4b57a3cc6409970010cdf8b4b57a8a8d196670010cdf8b4b57a710bf8997
  | 7, 5, 15 => 0x10cdf8b4b632bf11516670010cdf8b4b57a8a8ac8c870010ce0d34b426710b306a70010cdf8bb6696af4e215f70010cdf8b4b632af5150f3700108da5aa2454710b300d7866fc5a5abd4547107988680010cdf8abd440710b304870010cdf8b4b57a710aa89970010cda5b0557a8a8d396670010cdf8b4b57a978e209970010cdf8bcf754d2ce216670010cda5ac2454710b302070010ce00b4b5448a8e2166700000219bf176ce155e9c460010cdf8b4b57a8a8d08f37
  | 7, 6, 0 => 0x115619bf176caf4e216670010cdf8b4b4547109786a7866fc5e6b4b57a9f1151c480010ce03b4b454710b306a700000219bf17a6ed98c96660010cdf8b98696af51516670010cdf8baa696af53e1c470010cda5a2a388518350207866fc5b134b57a8a8e216680010cdf8b4b57a8a8e204170010cdf8bb6696c655ea7c70010cdf8bd3536710b309970010cdf8b4b57a8a8e215370010cdf8b4b57a710b303f70011aa19b4b5528a8e21667000fc5a5abd3883cc4c80d7
  | 7, 6, 1 => 0x866fc5a5ab8454710b30f380010cdf834b57a8a8e216670010cdf8abd4547109784870010cdf8b8c682af5151c470010ce03abd454710b304870011aa19b4b632a891516670010cdf8b4b57a8a87985f70010cd5ea2a3885182402070010cda5abd4545986402070010cdf8ba057aa09151667866fc5acabd454710b30c880010cdf8b7a696af5151c470010cdf8bcf6fcd2d151c470010cdf8bb65f88a8e216670010ce0d2bd426710b304870010cdf8b4b57a8a8640397
  | 7, 6, 2 => 0x10cdf8b4b622af51516670010cdc634b632af5150207866fc5a5abd454710b30a480010cdf8b8c696af5151ad70010cda5abd45e710b30207866fc5db34b656af4e214680010cdf8b3857a710b30297866fc5a5abd4f88a8e210e80010cdf8b4b57a8a8e207d7866fc5a5abd454710b309780010cdf8b4b57a9f1151bf70010ce11b4b544710b30997001145f8b8c696af5151b470010cdc634b57a8a8d082070010cdf8b4b596af5151467000fc5a5abd454710ac80d7
  | 7, 6, 3 => 0x1185f8b4b616af51516678c90cdf8bc576cd2d5e9c4800119219bb657a710b302070010cdf8ba36f0d2d5e9c47866fc5a5abd5048a8b307980010cdf8b5e696af51516670010cdf8b9a696bf1151667000d2d5ea2a3885981000d70010cdf8b57696af4e2136700115df8b4b57a868e216670010cdf8bb9696af5151c47866fc5e2bbd76cd2d5e9c48000fc5a5abd4547101c80d70010cdf8bb6670af4e21667866fc5a5abd4f88a8e200680010cdf8ba0656814e21667
  | 7, 6, 4 => 0x10cdf8bb6696af4e20267866fc5a5abd454710aa8f780010cda5b196028a8ca96670010cdf8b4b57a710ac8997001145f8b4b4546d0b306a70010cdf8b4b656880e216670010cdf8b4b454710bd86a70010cda5b19602a891516670010cdf8b4b57a8a8e203b70010cdf8b4b57a8a8cf96670010cdf8b4b57a8a8e2117700114619bf1696af51512f78810cdf8b4b57a9f1151c480010cdf8b4b57a8a8e216970010cdf8bb6696bd15e96670010cdf8b4b57a8a8e21707
  | 7, 6, 5 => 0x10cdf8b4b57a7104c8397001145f8abd4546d0b304870010cdf8b4b57a8a8e20b570010cdf8ba2696af4e216670010cdf8b87696af5151c470010cda5b194545983502070010cdf8b4b57a9b9151c470010cdf8b4b57a8a8e20b870010cda5abd454710b309470010ce03b4b57a8a8d616670010ce16bf1696af5151a170010cdf8b4b57a8a8d796670010cdf8b4b4546b4b306a78bd0cdf8b4b632a891516680010cdf8abd454744b303c70010cdf8b9a57a8a8cd9667
  | 7, 6, 6 => 0x10cda5abd454710b882070010cdf8b6057a8a8b30be70010cd8cabd4545982402070010cde9bc976caf4e216670010cdf8b4b57aa491516670010cdf8b4b57a7109f89978d10cdf8bb6696af4e21668866fc5e2bb6696af5581c480010cdf8abd4546b4b304870010cda5abd3885984c8207866fc5c2b4b57a8a8e203380010cdf8b4b656af5389c470010cdf8b1957a8a82403970010cdf8b8c696af51505170010cdf8bc5696af5150c870010ce03b4b57a8a8e21157
  | 7, 6, 7 => 0xfc5e2b4b57a8a8e200d7866fc5a5abd482710b30f380010cdf8b4b57a8a8e205d70010cdf8b4b5e2af51516670010cdf8b4b57a8a8e21507866fc5a5abd4a28a8e20c880010cdf8b4b60aaf5150f370010cdf8b4b632aa91516670010cdf8bc676cd2d5e96670010cda5a2a2cc1a82f82070010cdf8b4b57a988e216670010cdf8bd376caf53e1c470010cdf8b4b57a8a8b305670010cdf8b4b57a920e216670010cdf8abd3883cc2403e78c90cdf8bb6718d2d5e9c48
  | 7, 6, 8 => 0x10cdf8b4b614af51516670010cdf8b4b632af51513b70010cdf8abd454598288487866fc5a5abd4788a8e216680010cdefb4b602af51516670010cdf8b4b57a8a8e216570010cdf8b4b57a8a8d092870010cdf8b8c696af5150c870011919fabd454710b30207001129f8b4b632af51514670010cdf8b8c696af5150bf70010cdf8b4b57a9c5150c8700119219bf178aed95e9c470010cdf8b4b57a8a8768c870010cdf8b4b57a999151c470010cdf8b4b454598350517
  | 7, 6, 9 => 0x10cdf8b4b6328a8b30da70010cdf8b4b57a8a8e716678d10cdf8bb6696af4e215f80010ce1533857a9f1151c470010cdf8b4b57a8a8d496670010cdf8b4b57a8a8e496670010cdf8bb65f8710cd96670010cdf8b4b57a8a8e20fa70010ce0cb8c696af5151c470010cdf8b4b640af53e1c47866fc5a5abd4547dce20c880010cdf8bb657a710cd8f370010cdf8b4b57a911151c470010cdf8b4b648af4e216670010ce0434b57a8a8e210070010cdf8b4b57a8a8fd1c47
  | 7, 6, 10 => 0xfc5a5b1957a8a8a300d70010cdf8b4b4545986406a70010cdf8b4b5788a8e216670010cda5abd44a710b30207000fc5c634b57a8a8e200d70010cdf8bb6696aa4e216670011a9f334b57a8a8e20f370010cdf8bc976caf4e21667000fc5a5abd4e28a8e200d70010cdf8bc5696af4e2099700117df8b4b618ac11516670010cdf8b7d696af5151c47866fc5e7b4b454710b30c88000fc5a5abd4547107680d7866fc5c634b616af5151c48000fc5a6abd454710b300b7
  | 7, 6, 11 => 0x10ce0cb4b454710b306a70010cdf8b4b654880e216670010cdf8b8c6968a8d086a70010cdf8abd454598640487866fc5a5abd4f88a8e20c880010cdf8bb66f0d2d5e9c470010cdf8bb6696c315e96670010cdf8a2a388518350487866f25a5abd454710b30c880010cdf8b57696af53e1c470010cdd02bd454710b302070010cdf8b4b5eeaf515166700119219bf176ce315e9c470010cdf8b4b57a8a86407c70010ce03b4b57a8a8e213d70010ce1134b5448a8e21667
  | 7, 6, 12 => 0x10cdea38c696af5151c47000fc5a5a2a3885983500d70010cde4b4b57a8a8e214670010cdf8b4b57a8a8ed1c47000fc5a5abd4547107d0ed70010cdf8bb6696c64ca96670010cdf8b4b57aa4d0f1667866fc5a5abd454710b30b480010cdf8b8c696c651506a70010ce08b4b57a8a8d38f3786701da5abd454710a30f380010cdf8b85696af5151c470010cdf8bb6696c655116670010cdf8bcf6968a8e214678c70cdf8ba3696af4e21668000fc5a5abd454710b680d7
  | 7, 6, 13 => 0x10cdf8b8c632af51504870010cdf8b4b57a8a8e216670010cdf8bb657a710b303c7000fc5a5abd4f88a86400d7866fc5a5abd47c8a8e216680010cdf8b4b632af4a309970010cdf8b8c696af4e209970010cdf8b4b57a984e2166700119219bf176c710b306a70010cdf8b4b57a9c4e209978d10cdf8bb6670af4e21668000fc5a5abd4547103e00d70010cdf8b4b57aa28fb9c470010ce0cabd454710b304870010cdf8b4b57a7107689970010cdf8b8c57a8a8d08487
  | 7, 6, 14 => 0x8770cdf8b4b57a8a8e214680010cdf8b4b5b4af5150c870010cdf8b8c6968a83505f70010cdf8abd4547109a83270010cdf8b4b57a8a8e21487866fc5db34b57a9f0e20f380010cdf8b4b57aa4cc68f37000fc55ea2a3885982400d7000fc5a5abd454710a300670010cdf8b4b5708a8e20f370010cdf8b4b632af528a2a70010cdf8bdb696a75151c470010cdf8bd3696c65151667866fc5a5afc454710b30f380010cdf8b4b57a8a8e016670010cdf8b4b5b88a8e21667
  | 7, 6, 15 => 0x10cdf8b194545983504870010cdf8b4b57a7104c87c70010cdf8b4b3885984c86a78af0cdf8bb6696af4e214680010cdf8b88696af5151c47866fc5a5abd3885986403e80010cdf8b4b57a8a8fb9a170010cdf8b4b57a8a8e20f470010cdf8b4b57a96d151c470010cdf8b4657a9f1151c470010cdf8b4b57aa293e1c47866fc5a5abd4f8918e20f380010cdf8b4b57a8a8f816670010cdf8b4b57a8a8e203670010cddb33857aa88e216670010cdf8b4b57a850e21667
  | 7, 7, 0 => 0x1119f8b4b57a8a8e21467866fc5d82bd454710b30c880010cdf8b4b5c4af5151c470010cdf8bcf696c651516670010ce0434b4547109e86a70010ce0034b57a8a8e214670010cdf8abd3885984c8487000fc5a5ada57a8a8e200d70010cdf8bb657a964e21667866fc5a5abd4f88a8e20da80010cdf8b4b57a9f06409970010cdf8b4b57a9f1079c470010cdf8b4b632af5151f770010cdf8b4b454710b886a7866fc5a5abd4f88a8e20e78001191f8b8c67eaf5151c47
  | 7, 7, 1 => 0x10cdf8b8c696af5129c470010cdf8b4b632af53e22a70010ce183a1696af4e216670010ce042bd4547109e84870010cdf8a2a2cc1a82f84870010cde4b4b632af51516670010cdf8b4b57a8a8e215f70010cdf8b4b57a9f1151a170010cdf8b4b57a710a303e70010cda5b0157a8a8e212f70010cdf8b4b630af51516670010cdf8abd454710b88487866fc5a5b1957a8a8978f380010cdf8bb6696af5369c470010cdf8b4b57a8a8e316670010cdf8b4b54e8a8e21667
  | 7, 7, 2 => 0x10cdf8b4b57a901151c470010cda5aa2454710b301070010cdf8bb257a8a8e21667866fc5db34b57a710b30ac80010cdf8bb057a8a8e214670010cdf8bd376ca88e216670010cdf8ba0718af5151c47866fc5db34b652af4e216680010cde4bb657a8a8e216670010cdf8bb66f0ce15e9c478850cdf8b4b57a8a8e21668866fc5db34b57aa893e1c48000fc5a5abd4f87104c80d7001191f8b3f454710b306a70010cda5b36602af51516670010cdf8abd4668a8e20487
  | 7, 7, 3 => 0x10cdf8b4b57a8a8e205a70010cdf8bb657a66cb311570010cdf8b4b57a9f11505f70010cdf8b4b57a9e5151c470010cdf8b4b5beaf5151c478c70cdf8bb6696af4e216680010cdf8b4b57a904e20f370010cdf8bb667caf4e21667866fc5a5abd4546ecb30c8800000219bf1696bc55ea2a60010cdf8bb657a710b300170010cdf8b78696af51519f70010cdf8b4b57a8a8ee0ed70010cdf8b4b5b4af4e209978770cdf8b4b632af51516680010cdf8b4b57a8a8e20337
  | 7, 7, 4 => 0x10cdf8abd44a710b304878910cdf8bb6696af4e216688c90cdf8bc5696af5151c480010cdf8b4b5a48a8e212870010cdf8bd3696c151516670010cdf8b4b57a8a8dd9467000fc5a5abd4545c48b00d70010cdf8b4b57a8a8f892f70010cdf8ba0454710b306a7866fc5a5abd4546fcb30c980010cdf8b4b57a8c9151c470010cdf8b9957a8a8cd96670010cdf8b4b57a8a0e216670010cdf8b4b44a710b306a78af0cdf8baa696af4e216688af0cdf8bb6696c655e9668
  | 7, 7, 5 => 0xfc5a5abd45c710b300970010cdf8bb6632bb55e96670010cdf8b73696c655ea2a70010cdf8b4b57a8a8e208170010cdee34b632af51516670010cdf8b4b5868a8e216670010cdf8bb0632af51516670010cdf8bb657a710b303e70010cdf8b4b454710be06a70010cda5abd4d08a8e202070010cdf8b4b57a8a8e2026700117df8b4b560880e216670010cdf8b4b632af52922a70010ce17bb6696af4e216670010cdf8b4b632af4b303e70010cdf8b4b5e8af5151667
  | 7, 7, 6 => 0x87f0cdf8b4b57a8a8e216680010cdf8abd4f87102403e70010cdf8bc6696af51516670010cddb34b57a710a30207866fc5db38c696af4e203280010cda5abd4548048a82070010cda5b0157a8a8b3051700118e19bf176caf4e216670010cdf8b4b57a9f10b1c470010cdf8b4b6548a8b30c87000fc59fabd454710b300170010cda5abd454710ba81878c90cdf8b8c696af5151c480010cdf8b4b57a9ad151c470010cda5abd454710b90207866fc5e2b4b57aac1151c48
  | 7, 7, 7 => 0x10cdf8b4b57a8a8e212c70010cdf8b4b57a8a8e396670010cdf8bb657a7dce219b70010cdf8b4b5f88a8e20f370010cdf8b4b454710b306970010cdf8b4b60aaf53e22a70010cdf8b4b57a8a8b307970010ce0cb4b6548a8e216670010cdf8b4b57a8a8f28c87001161f8b4b57a9b5151c478c90cdf8bb6696af4e215d80010cdf8bc5696af4e212070010cdf8b4b57a9f5151c470010cdf8bb6696af4e212f70010ce03bb6696af4e216670010cdf8b4b57a8a8c28c87
  | 7, 7, 8 => 0x10cdf8b4b590af51516670010cdf8b4b57a8a8ae8c870010cdf8ba3696af4b30c870010cdf8b4b57a8a8f396670010cda5b0157a8a8b30c870010cdf8bb657a710c516670010cdf8b4b57a8a8c10c870010cdf8bb657a8a8dd96670010cda5abd454710ba14678770cdf8b4b57a8a8e214a80010cdf8bb657a834e21667000fc5a5b2a454710b300d78af0cdf8bd376caf4e216680010cdf8b8c696af5151a570010cdf8b4b57a710bb03e70010cdf8abd41a710b30297
  | 7, 7, 9 => 0x10cdf8b4b5d28a8940c870010cdf8b4b618af51516670011a9f334b57a9f1151c470010cdc634b632c055ea2a7001145f8bb6696af4da16670010cda5abd454710b304570010cdf8b4b57a8a8e208570010cdf8b4b5528a8e216670010cdf8b4b5acaf5151c47866fc5c6360696af5151c480010cdf8b4b57a9c4e212070010cdf8bb657a9f0e219b7866fc5e2bb6696af4e20c88866fc5a5abd4a28a8e20f380010cdf8b4b54c8a8e21667000fc5a5abd454794e200d7
  | 7, 7, 10 => 0x10cdf8b4b632a891516670010cdf8b4b632af44c886700119219bf176caf4e215d7866fc5a5abd5208a8b30c88866fc5a5abd4547dce20f380010cdd534b57a710b30207000fc5a5abd454710ae80d7000fc5d1b4b57a710b300d70010cddb34b632af4b30207000d2d80abd454710b300d70010cdf8bb6696af4d6966700118df8b3f57a8a8e216678710cdf8b4b57a9f1151c480010cdf8b4b654710b30997866fc5a5ada57a8a8e205b80010cdf8b78696af5151c47
  | 7, 7, 11 => 0x866fc5db34b57a710a304880010cdf8b4b57a9f10e9c470010cdf8b4b57a9f0900c870010cda5a2a3883cc3502070010cdf8b4e57a8a8e216670010ce08b4b57a9f1151a77866fc5a5abd5048a8b30c880010cdf8b4b57aa5d451c47866fc5e7b4b454710b30f380010cdf8b4b57a7109007c7866fc5db38c696af4e20c880010cdf8b4b6328a8ca96670010cdf8b4b57a710b307670010cdf8b4b57a794e209970010cdf8b4b57a8a8e215670010cdf8b4b57a8a8f01c47
  | 7, 7, 12 => 0x10cda5b0157a710b309970010cd5ea2a3883cc240207866fc5a5abd4f88a8e20f38866fc5a5abd454710b30e380010cdf8b4b5c4aa5151c470010cdf8b4b57aa411514670010cda5abd4546fcb30207866fc5a5abd454710b30b38866f25a5abd454710b30f380010cdbf34b57a8a8e20207000fc5a5ae94547109400d70010cda5b196028a8b306a70010cdf8bb6644af4e216670010cdf8b4b5d28a8e210878770cdf8b4b57a8a8e20868866fc5a5abd4bc8a8e20838
  | 7, 7, 13 => 0xfc5a5abd4547c4b300d7000fc5a5abd4f87109000d70010cdf8bd3640a6ce216670010cda5abd454710b08207866fc5db34b57a710b30e580010cdf8b4b596af5150f370010cdf8abd45473cb304870010cdf8b54696af5151c470010cdf8b4b57aa091514670010cdf8b4b57aa4d3e18d70010cdf8bb6696af4b305170010ce0f34b57a8a8e216670010cdf8b4b57a710ae89970010cdf8b4b4d08a8e206a70010cd8cb0157a8a8b304870010cdf8b4b5709f1151c47
  | 7, 7, 14 => 0x10cdf8bc576cd2d8cabd787d0cdf8b4b57a8a8e216680010cdf8b4b57a8a8f11c470010cdf8b4b57a8a8e203a70010cdf8b4b55a9f1151c470010cdf8b4b57a888e216670010cdf8b4b5d27109409970010edf8b4b57a710b3095700115df8b4b57a9b5151c470010cdf8b4b57a8ecb30c870010cdf8abd4d08a8e204870010cdf8b4b632b895122a70010cdf8b4b6328a8d21667866fc5b1b4b57a8a8e216680010cdf8b4b57a8a8e212a70010cdf8b4b57aa49101667
  | 7, 7, 15 => 0x10cdf8abd4548048a84870010cdf8bb6696af4b30c87866fc5c634b57aad1151c48866fc5b234b57a8a8e21668001191f8b3f57a8a8e215d70010cdf8b4b57a9b5151c470010ce14b8c696af5151c470010cdf8b4b57a5986402970010cdf8bb6696710a306a700117df8b4b5608a8b30c870010cdf8b4b656814e21467866fc5a5abd454710aa8c88866fc5a5abd4bc8a8e20c880010cdf8b4b4548048a86a70010cdf8b4b57a975151c47866fc5a5abd454710a31088
  | 7, 8, 0 => 0x866fc5a5abd454710b30ac80010cdf8b4b62eaf51516670010cdf8b69696af5150c87866fc5a5abd454710a310b80010cdf8b4b5b0af5151c470010ce0cbb6696af4e216670010cdf8b4b5f88a8b311570010cdf8bb6718d2d5e9a17866fc5a5b1957a8a8b310680010cde9bb657a710b302070010cdf8b4b57a7c4b309970010cdf8b4b5968a8b30517866fc5a5abd3885987983e80010cdf8bb657a710a304870010cdfab4b632af51516670010cdf8bb657a710b30657
  | 7, 8, 1 => 0x1195f8b7d696af5151c47866fc5a5abd454710b30ec80010cdf8b4b57a86ce216670010cda5b195888a8b30207866fc5a5abd454710a88f888c70cdf8b4b57a8a8e21668000fc5db34b57a710b300d7866fc5d82bd454710b30f380010cdf8baa718d2d5e9c470010ce14b4b454710b306a70010cdf8b4b632ba11514678b70cdf8b8c696af5151c480010cdf8bd35368a8e214670010cdf8bb6718d2d8cabd7866fc5db34b616af4e21668000fc5a5abd3885981480d7
  | 7, 8, 2 => 0x10cdf8b4b57a8a9009a170010cdf8baa696710b306a700117df8b4b560710b309970010cdf8bb6696c64b306a70010cdf8b4b656c650296670010ce11b4b5448a8e21467866fc5c634b57a8a8e210e80010ce03b4b57a8a8e20fa70010cdf8b8c696af5151bf70010cda5b2057a710b30207000fc5b4b4b57a8a8e200d7000fc5cbb4b57a8a8b300d7866fc5a5b1957a8a8b310880010cdf8b4b57a8a8f21c470010cdf8b8f57a8a8e216670010ce14abd454710b30487
  | 7, 8, 3 => 0x866fc5a5abd4547106403980010cdf8bd378aed95e9c470010cdf8baa57a710b304878810cdf8b8c696af5151c480010cdf8bb6696af4e217170010cdf8bd376cc64e216670010cdabb4b57a710b302070010cdf8b45632af51516670010cdf8b4b57a8a8b30c270010cdf8bb6632af4b304870011a9a5abd454710b30227866fc5a5abd4546ecb30f380010ce17b4b57a8a8e21667866fc5a5abd454710ac8c88000f99a5abd454710b30007866fc5c634b57a8a8e20068
  | 7, 8, 4 => 0x10cdf8bd3632a6d1516670010cdf8b69696af4e209970010cdf8b97696af4b30997000fc5a5b1957a8a87980d70010cdf8b4b4546fcb306a7866fc5a5b1957a8a8b310b80010ce043b6696af4e213d70010cdf8bb66965983505f70010cdf8b4b57a8a8ce16670010cdf8b7e6968a8e206a70010cdf8b4b57a9bd151c470010cdf8b4b632af51515570010cdf8b4b57a8b0e216670010cdf8b4b632af52f22a70010cdf8b4b57a880e21667866fc5a5abd454710a307c8
  | 7, 8, 5 => 0x115df8b4b57a868b30c870010cdf8bcf6968a8e20f370010cdf8b4b454710b086a70010cda5abd454710a30207001191f8bb667eaf4e216670010cdf8b4b57a710b309870010cdf8b80696af5151c470010cdf8bb6670af4b30c870010cdf8abd4546fcb304870010cdf8b7e57a8a8e204870010cdf8b4b5f88a8fb9c470010ce0d34b57a84ce216670010ce0db4b57a8a8e216670010cdf8b6f696af53e1c470010cdf8a2a3883cc3504870010ce03b85696af5151c47
  | 7, 8, 6 => 0x10cdf8b4b632af479899700115e0cb4b57a868e216670010cdf8b4b57a8a8e20e370010cdf8abd454710b084870010cdf8b4b632af51517a70010ce11b4b632a891516670010cdc62bd4547109a82070010cde4b4b57a8a8e20f370010cdf8bd376ce315e9c470010cdf8bd3696c651512f78c90cdf8ba3696af4e21668866fc5af34b57a8a8e216680010cdf8b4b57a8a8e212f70010ce03b4b57a8a8e216670010cdf8b4b57a9b1151c47000d2d5ea2a2cc3201000d7
  | 7, 8, 7 => 0x10cda5abd454710a882070010cdf8bc2760af5151c470010cdf8b9a5daaf5151667866fc5c636957a8a8e20f380010cdf8b8c696bd55ea2a70010cdf8b4b57a91d151c47866fc5a5abd454764b30f380010cdf8b4b57a969151c470010cdf8b4b57a9b9150c870010cda32bd454710b30207000fc5db33857a710b300d70010cda5abd514710b302070010cdf8b4b5f89f1151c470010cdfe34b57a8a8e21667001191f8b9767eaf51516670010cdf8b19454598240427
  | 7, 8, 8 => 0x10cdf8b8c696c815e9c478bf0cdf8bd36968a8e214680010cdf8b4b632af51515970010cdf8bb257a880e21667866fc5b02bd454710b30be80010cdf8b4b57a8a8b30b270010cda5ac1454710b302070010ce0cb4b57a9b9151c47866fc5a5b1957a8a8a305180010cdf8bd376c710b306a7866fc5e2b4b57a8a8e20c880010ce143f176caf4e216670010cda5abd2cc3204c8207000fc5a5abd454710b800d70010cdf8b9a684af51516670010cdf8bb6740af4e21667
  | 7, 8, 9 => 0x8bf0cdf8b7d696af5151c480010cda5b1957a8a8b30207866fc5db34b57a710b302f80010cdf8b4b57a8a8d696670010cdf8b4b57a75cb308b7866fc5a5abd454710a307380010cdf8b64696af5151c470010cda5abd4547101902070010cdf8b4b632af5150397000fc5a5abd4dc8a8e200d7001145f8b4b57a8a8da16670010cda5abd454684b302070010ce1538c670af5151c470010cdf8b4b57a8a8e217b70010cdf8b4b57a988b30c87000fc5cd2bd45466cb300d7
  | 7, 8, 10 => 0xfc5a5abd4c4710b300d70010cdf8b4b640710b306a7866fc5a5b1957a8a8a30c88866fc5c634b57a8a8e20c880010cdf8b4b632af5151067866fc5a5abd4e28a8e20c88866fc5e2bb6696af4e20f38000d2d5ea2a3885c41000d7000fc5a5abd454710b880770010cdf8b8c6aed2d5e9c470010cdf8b4b57a7107983e70010cdf8b8557a8a8e213470010cdf8b4b57a9c1151c47000d2d5e9c42cc2641000d70010cdf8b4b57a8a8e216b70010cdf8b8c696af5150d47
  | 7, 8, 11 => 0x10cdff34b57a8a8e216670010ce12b4b602af5151667001129f8b7d696af5151c470010cdf8b2057a710b304870010cdf8b4b57a9d5151c470010cde5b4b5448a8e216678c70cda5abd5448a8e216680010cdf8b4b57a9b8e209970010cda5a7c4547103502070010cdf8b4b57a8a8b305270010cda5abd4545982f82070010cdf8bb057a8a8e20f370010cdf8b4b57a8a87d0c870010cdf8b9a57a66cb30997001129f8b4b57a8a8e20fa70010ce15338454710b306a7
  | 7, 8, 12 => 0x866fc5db38c696af4e20f38866fc5a5abd454710b30e58866fc5beb4b57a8a8e202080010cd5ea7c454710240207866fc5a5abd5208a8b30f380010cdf8b4b57a8a8b30517866fc5debb6696af4e21668000fc5c634b57a8a86400d70010cdfc34b57a710b30937866fc5a5abd454710b30c08866fc5a5abd454710a30108866fc5b0b4b57a8a8e216680010cdf8b57696710b306a70010cdf8b75696af5151c470010cdf8b7d696af5150c870010cdf8bc5696af5079c47
  | 7, 8, 13 => 0x10cdf8b8c696af5451c470010cdf8b85696af5150c87866fc5a5abd454710b30e98000fc5a5abd4547107d00d70010cdf8bc5696af5151a170010ce11b4b60aa89151667866fc5a5abd454710b309e8866fc5db34b632af5151468866fc5db34b56e8a8e216680010cdf8b5757a710b304870010cdf8b4b5848a8e21667866fc5a5abd5048a8b30f380010cdf8b4b596af53e22a70010cdf8bb657a82ce216670010ce152bd454710b304d78c90cdf8bb6696af4e21668
  | 7, 8, 14 => 0x8bf0cdf8bd16968a8e216680010cdf8b4b6328a8b30237866fc5c634b57a8a8e20e780010cdf8bb9740af5151c470010cdf8bae696af4e21667000fc5a5a2a2cc3203500d70010cdf8b4b57a8a8fb91570010cdf8b4b454710a306a70010cdf8b4b640b695e9c47866fc5e2bb6696af5511c48000fc5beb4b57a8a8e200d70010cdf8b8c68caf5151c470010cdf8bc5696c655ea2a70010cdf8abd4547109484870010cdf8b4b61caf51516670010cdf8b4b57a8a8dd8f37
  | 7, 8, 15 => 0x10cdf8b4b6328a8b305f7000fc55ea2a2cc3202400d70010cdf8abd454710a304870010cdf8b8c4547109a86a700117df8b4b6508a8e216678c70cdf8b78696af5151c480010cdf8b4b57a8a8e21547866fc5a5abd4547108588680010cdf8b8a68caf5151c470010cdf8b4b57a8a8b30c870010cda5abd454710b301c70010cdf8b4b57a8a8b30bf7866fc5c634b57a8a8e20da80010ce04374696af5151c470010cdf8b8c696af4640997000fc5a5abd454720b30087
  | 7, 9, 0 => 0x866fc5a5abd4bc8a8e20f380010cdf8b4b57a8bce216670010cdf8b4b632af5150ed7866fc5a5af457a8a8b305680010cdf8b46454710b306a7866fc5a5ada57a8a8e20c880010cd5e9c42cc1201f02070010ce0cb4b57a8a8e216670010cdf8b8c696af5151a170010cdf8ba057a868e216670010cdf8b4b57a9d1151c470010cdf8b4b514710b306a70010cdf8b4b57a7107d09970010cda5b1b57a8a8e21667000fc5c2b4b57a8a8e200d70010cdf8abd3881201f0397
  | 7, 9, 1 => 0x10cdf8b4b57a8a8e2132700119219bf157a710b30297000fc5c634b57a7104c80d7866fc5e9b4b632c2d1516680010cda5b0557a8a8b302070010cdf8b7d696af4e209970010cdf8b8c696c655ea2a70010cdf8b4b454710a886a7001145f8b4b57a8a8b30ce70010cdf8b4b57a89ce21667866fc5db360696af4e21668866fc5a5abd454710aa8f380010cdf8b4b632b751516670010cdf8b4b632af538a2a70010cdf8b4b57a8a8e20b970010cdf8b89696af5151c47
  | 7, 9, 2 => 0x10cda5b1957a8a8b305470010cdf8abd2cc3204c84870010cdf8b4b57a9cd151c47866fc5c634b57a8a8e203780010cdf8abd454710b304770010cdf8abd454710a8848700000219bc9696c651516660010cddb34b632c055e966700119219bf176caf4e21667000fc5e9b4b6328a8b300d70010cddb34b57a7107982070010ddf8b4b454710b30687866fc5a5abd454710a30a78000fc5a5abd454710b300d70010cdf8abd514710b304870010cdf8b4b2cc3204c86a7
  | 7, 9, 3 => 0x10cdf8b4b57a634b307370010cdf8b4b6328a8b306a7866fc5a5ae257a8a8e202080010cdf8b4b57a8a8d614670010cdf8b4b4547103503270010cdf8bb6696af5341c470010cdf8b8c696af51505f70010cdf8b4b57a8a8ec8f370010cdf8b85696af4e209978730cdf8b4b57a8a8e216680010cdf8b4b57a710b309a70010cdf8b4b54e8a8b30c870010cda5abd48c8a8e202070010cdf8b4b454684b306a70010cdf8b4b5c4af5150c870010cdf8b4b5568a8e21667
  | 7, 9, 4 => 0x10cdf8b1957a8a8b304870010cdf8bb6678af4e216670010cdf8b4b57a710b309970010cdf8abd454710240327001159f8b4b57a868e216670010cdf8abd388638b30487000fc5a5a2a3885c43500d7866fc5e9bb657a8a8e214680010cdf8abd4688a8e216670010cdf8b4b57a8a8b306070010cdf8abd454684b304870010cdea34b57a8a8e21667000fc5a59c42cc2643500d70010cdf8b4b632af51507c7866fc5a5abd454710ae8f580010cddb2bd38866cb30207
  | 7, 9, 5 => 0x10cdf8b4b634af5151c470010ce0434b57a8a8e213d70010cdf8b4b4545983505f70010cdfa2bd454710b30447866fc5db34b57a9f0e20998866fc5e8b4b57a8a8e21468000fc55ea2a3885c42400d78c90cdf8bb6752af4e216680010cdf8bb6696af50091570010cdf8b4b594af5151667000fc5a5ae257a8a8e200d7000fc55e9c42cc2642400d70010cdf8b4b57a8a8e217170010cdf8b4b57a9d9151c470010cdf8b4b57a8f51516670010cdf8bd3696c64b30997
  | 7, 9, 6 => 0x1191f8b3f57a8a8e216670010cdf8b4b57a8a8e215870010cdf8a7c4547103504870010cdf8bb3696af4e216670010cdf8abd4545982f8487866fc5a5abd454710ac8f380010cdf8b4b6328a8ca92f7000fc5a5b1957a9f11500d70010ce0834b57a8a8d396670010cdf8b4b57a8a8b30d070010cdf8b4b632a891512f70010cdf8b4b5e2af5151c470010cdf8b4b57a8cd151c470010cdf8bb66c0af4e216670010cda5abd4547104302070010cdf8b4b5a68a8e21467
  | 7, 9, 7 => 0x10cdf8b4b5528a8d696678670adf8b4b57a8a8e216680010cde4b4b57a9f1151c47866fc5db34b57aad0e216680010cdf8bc576caf4e219b70010cda5abd526634b302070010cdf8b8c57a7102403e70010cda5ab8454710b302070010ce14bb6696af4e216670010cdf8b4b5c4af4e209970010cdf8bcf6969f1151c47866fc5a5abd454710798398866fc5a5abd454710b310f80010cdf8b4b632b695ea2a70010cdf8bb5696af4e216670010cda5abd4547107d0e87
  | 7, 9, 8 => 0x866fc5a5abd454710b30f780010cdf8b4b57aa09150f370010cdf8ba057a8a8e216670010cdf8b4b57a8a8ef9c470010ce14b97696af5151667866fc5a5abd454710b30f280010cdf8b4b454710b30247866fc5a5abd454710b305980010cdf8b4b57a894e216670010cdf8abd454710bb04870010cdf8b4b632af53e09970010cdf8b8c696c155ea2a70010cdf8b4b57aa41150f370010cdf8bbd76cd2d5e9c470010ce1638c696af5151c470010cdf8b8c676af5151c47
  | 7, 9, 9 => 0x10cdf8bb057a84ce216670010cdf8b4b57a8a8ee1667866fc5a5b2a454710b30c880010cdf8b4b66aca91516670010cdf8b4b57a9f0ef1c470010cdf89c42cc1a82403e70010cdf8b6e57a8a8e214670010cdf8b4b57a8a8e216370010cdf8b4b57a924e216678b70cdf8bb6696af4e21668866fc5a5abd4547c4b30b288770cdf8b4b57a9f1151c48001115f8b4b57a8a8e214670010cdf8b4b664c655e96670010ce0db4b57a9b5151c47000fc5a5af457a8a8b300d7
  | 7, 9, 10 => 0x10cda5abd454710b30257866fc5a5abd454710b30798866fc5a5abd454794e20c880010cdf8baa72ed2d5e96670010ce0134b57a8a8e214670010cdf8b4b632af51515a70010cdf8bb66967107986a70010cdf8b4b656814e20f370010cdf8b4b57a8a8e217c7866fc5a5abd454710c28c88866fc5a5abd454710b308080010cdf8b4b60a8a8b306a70010cdf8bb6718af4e219b78af0cdf8bb6696af53e1c480010cda5abd454710b30e87866fc5e8bb657a8a8e21668
  | 7, 9, 11 => 0x10cdf8b4b6548a8e214670010cdf8bb6686af4e216670010cdf8b4b5e8af4b30997866fc5e2b4b57a8a8e20f380010cdebbc9696af5151c470010cdf8b4b454710b306b7866fc5db34b57a710b310e80010cdf8b0557a8a8b304870011a9f338c696af5151c478c90cdf8b7d696af5151c48866fc5a5b1957a8a8979068866fc5db34b57a710b304680010cdf8bb6696af4df96670010ce153a3670af4e216670010cdf8b4b57a710b309670010cdf8bb66fcd2d5e9c47
  | 7, 9, 12 => 0x10cdf8bb6696af4e21617866d2d80abd454710b30c88866fc5a5abd454710c10c880010cdf8b976fcd2d5ea2a70010cdf8bb638866cb306a7000fc5a5abd4fa8a8e200d70010cdf8b4b62caf51516670010cdf8b4b57a935151c470010cdf8b8c57a8a8e210470010cdf8b4b652af53e1c47866fc5db34b57a710b300680010cdf8b4b48c8a8e206a70010cdf8bb657a71079848786b0cdf8bb6696af4e216680010cdf8b4b57a9f0e203e70010cdf8bb657a834b30c87
  | 7, 9, 13 => 0x866fc5a5abd454710b305b8866fc5a5acd57a8a8e216680010cdf8abd4547109f04870010cdf8bb057a9f1151c470010ce08b8c696af5151a778c90cdf8b85696af5151c48000fc5a5abd45471cb300d70010cdf8bd35368a8e20f37866fc5a5ac857a8a8e21668866fc5a5abd454710ae8c880010cdf8bd06968a8e21667866fc5d1b4b57a710b30c880010cdf8abd48c8a8e204878810cdf8bb6696af4e216680010cdf8b4b5f48a8e21667866fc5a5abd454710c21668
  | 7, 9, 14 => 0x8d50cda5abd454710b30e78866fc5c634b57a8a8e20f380010cdf8bcd76caf4e216670010cdf8b78696af5150c87866fc5a5abd4e28a8e20f38866fc5a5aa9454710b302080010cdf8b4b5a28a8e216670010cdf8b4b5d2aa5151c47000fc5db2bd41a710b300d70010cdf8abd454710bb83970010cdf8bb670aaf4e214670010cdf8b6b57a8a8e216670010cdf8b4b57a954e21667866fc5beb4b57aac1151c480011a9f334b454710b306a70010cdf8b4b5528a8b30c87
  | 7, 9, 15 => 0x10ce08b4b45469cb306a70010cdf8b4b57aa051516670010cdf8b4b57a8a8ea16670010ce11b4b5448a8e20f370010cdf6b4b57a8a8e216670010cdf8b4b602af51512f7866fc5db34b57a710b303280010cdf8b8c696af54998d70010cdf8ba3696af4e214670011a9f32bd454710b304878c90cdf8bd3696c651516680010cdf8b4b4547104306a70010cdf8b8c696ae1151c470010ce043f1696af5151a170010cda5b0157a8a8e21467866fc5a5b1957a8a8a30f38
  | 7, 10, 0 => 0x10ce08abd45469cb30487866fc5a5abd4547c4b30c88000fc5bc34b57a8a8e200d70010cdf8bbb746d2d5e9c47000fc5a5b0c57a8a8b300d70010cdf8b4b654c651516670010cdf9b4b57a8a8e216670010cdf8b4b57a9f1151bb70010cdf8b4b57a8a8e207b70010cda5b33632af51516670010cdf8b4b5caaf5151c47000fc5a5aa9454710b300d78690cdf8bb6696af4e21668866fc5a5b195448a8b302080010cdf8abd454710430487866fc5c2b4b57aac1151c48
  | 7, 10, 1 => 0x10cdf8abd526634b304870010cda5abd454710b300f70010cdf8b4b4545988c86a70010cdf8ab8454710b30487000fc5a5b19454654b300d78c90cdf8b4b5c4af5151c480010cdf8b4b54c710b309970010cdf8b4b57a8a8b30307000fc5a5b195448a8b300d70010cdf8b4b632af5151e570010cdf8b4b526634b306a70010cdf8b4b57a8a8e212d70010cdf8b4b5748a8e216670010cdf8b4b57aa611519178a10cda5abd5448a8e216680010cdf8b4b57a8a8d29667
  | 7, 10, 2 => 0x10cdf8ba3696c655e96670010cdf8b78696af4e209970010cda5b19602af51516670010cda5afc454710b302070010cdf8b4b618af4b309970010cdf8b83696af5151c470010ce153b6670af4e21667866fc5a5abd476710b30c880010cda5abd4547107982070010ce09b4b57a8a8e216670010cdf8abd4547102403870010cdf8b4b57a7104c88570010cdf8b4b552710b309970010cdf8b4b57a8a8f89467866fc5b034b57a8a8e216680010ce11b4b454710b30707
  | 7, 10, 3 => 0x86f0cdf8b4b632af51516688a90cdf8bb6696af4e21668866fc5db34b57a710b30c880010cdf8b4b57a8a8e20f270010cdf8b4b632654b309970010cdf8b4b57a9a1151c47866fc5a5ada57a8a8e20f38866fc5ae34b57a8a8e216680010cdf8b4b632a88b309970010cdf8b4b57a9b5150c87001129f8b4b57a9b5151c470010cdf8bb65f8af4e216670010ce0434b5528a8e213d70010cddb34b57a9f0e202070010cdf8b4b57a8a8e796670010cdf8b4b632af51515d7
  | 7, 10, 4 => 0xfc5a5abd4da8a8e200d70010cdf8b4b57a8a9009157866fc5cbb4b57a8a8b30c880010cdf8b4b57c8a8e216670010cdf8b4b57a710a30297866fc5a5abd454710b30ae800117df8b4b5608a8e214670010cdf8b4b57a8a8e216070010cdf8b4b57a8a8e21727866ed9d0b4b57aa88e216680010cdf8b4b57a8a8e216a7001145f8b4b616af51516670010cdf8b7f696af5151c470010cdf8b4b632ba51512870010cdf8b6957a8a8e203270010cdf8b4b57a8a8e20f77
  | 7, 10, 5 => 0x10cdf8b4b57a7109509978a30cdf8bb6696af4e21468866fc5f3385696af5151c480010cdf8b4b57aa0928a2a70010cdf8b4b632af53e1207866fc5a5abd454710c396680010cdf8b9a57a8a8b30d670010ce0634b57a8a8e216670010cdf8b9e57a8a8e216670010cdf8b54696af4e20997000fc5db34b57a5986400d70010cdf8bb6696af4e214670010cdcd34b602af5151667866fc5a5abd454710a305880010cda5b1957a8a8978207866fc5a5abd4f88a8e20998
  | 7, 10, 6 => 0x10cdf8b4b57a9b4e209970010cdf8bb6696af4e215170010cdf8bca6968a8e216670010cdf8b4b656945029c470010cdf8b4b57a9c9151c47866fc5b3b4b57a8a8e216680010cdf8bb668caf4e216670010cdf8be5696a80e21667866fc5a5abd454710b30a880010cdf8b4b57a94d151c470010cdf8bb657aa4ccd96670010cdf8b97696af51514670010cdf8b4b57a87ce216670010cdf8b6a696af5151c470010cdf8bb6718af4e213570010cdf8b4b656710b30ab7
  | 7, 10, 7 => 0x10cda5abd45469cb30137866fc5a5abd3885984c83e80010cda5acb57a8a8b302070010cdf8b4b57a880b30c870010cdf8bbd696af5151c47866fc5db3a9696af4e21468866fc5a5abd4748a8e216680010cdf8b4b57a8a8e205b70010cdf8b4b5728a8e216670010cdf8b4b59aaf5151c470010cdf8b7057a8a8e214670010cdf8b4b57a8a8978517866fc5db34b57a710b30da8866fc5db34b57a710b30e780010cd5ea2a3881201c82070010ce14b4b57a8a8e21667
  | 7, 10, 8 => 0x10cdf8b4b57a8a8e209270010cdf8bb6696c655e96670010ce0d34b57a84cb30c870010cdf8b4b57a8a8f316670010cdf8bb6696af4e203270010cdf8b4b57a9d1101c470010cdf8b4b57a710b308270010cdf8bb4696af4e216670010cdf8b4b65aaf4e216670010cda5b05602af51516670010cdf8b4b632af4b302970010cdf8b8c696bf1151c470010cdf8bb6696af4d096670010cdf8b4857a8a8e2166700117df8b4b632ac11516670010cdf8b4b57aa413e22a7
  | 7, 10, 9 => 0x866fc5db33857a710b30c880010cda5abd4545186402070010d9f8abd454710b30467000fc5db34b57a710b880d7001129a5abd454710a302070010cda5abd454730b302070010cdf8b4b6328a8f49667866fc5d82bd454710b309980010ce03b4b454710a306a78af0cde4b4b57a8a8e216680010cdf8baa696af4e216670010cdf8bb657a6d0cd96670010cdf8bac696af4e216670010cdf8bd35da8a8e216670010cdf8b4b57a9f1049c470010cdf8b4b57aa093e22a7
  | 7, 10, 10 => 0x10cdf8b4b57a8a8df96670010cdf8b4b6569f1029c470010cdf8bb6696af4b305f70010cdf8b7e696af5151c47866fc5f23b6696af4e216680010cdf8b4b57aa4cd116670010cdf8b4b57a8a8f796670010cdf8b4b57a915151c470010cdf8b69696c655ea2a70010cdf8b4b4547107986a70010ce03b4b5d2af5151c470010ce03abd454710a304870010cdf8bbe76cd2d5e9c470010cdf8b4b57a8a8978c870010ce03b4b57a8a8b30c87000fc5a5abd440710b300d7
  | 7, 10, 11 => 0x866fc5a5abd4dc8a8e20c880010cdf8b4b6428a8e21667000d2d5ea2a3885181000d78c90cdf8b78696af5151c4800115df8b4b57a868e214670010cdf8b4b5808a8e216670010cdf8afc454710b30487866fc5a5abd454710b300680010cdf8bb6670af4e214670010cdf8abd454710798487866fc5beb4b57a8a8e203280010cda5ac4454710b301b78c90cdf8b4b5528a8e21668001069a5abd426710b300d7866fc5a5abd454710b310e80010cdf8bb66969f0e206a7
  | 7, 10, 12 => 0x1191f8abd454710b304b70010cde9bc95368a8e216678c90cdf8b4b632a891516680010cdf8b4b57a8a8d896670010cdf8b4b6328a8b304270010cda5af857a8a8e216678810cdf8b4b57a8a8e216680010cdf8b4b57a8a8e21617866fc5c634b650af5151c480010cdf8b4b632b2d151667000fc5a5abd4547109780d70010cdf8bb657a9f0e204870010ce03b4b5d0af5151c4787b0cdf8b4b57a8a8e2166800101da5abd454710b300d7866fc5a5b2a454710b30f38
  | 7, 10, 13 => 0x10ce14b3857a8a8e216670010cdf8b4b6328a89786a70010cdf8b4b5508a8e21667866fc5a5abd4c4710b30c88866fc5a5abd454710b30d780010ce03b4b57a8a8d614670010cdc634b4547103502070010cdf8b4b57aa4cf298d70010cdf8bb057aa411516670010cdf8bd35369f1151c470010cdf8b9a57a8a8cd94670010cdf8abd40c710b304870010cda5abd454710b30167866fc5a5abd454710b30b28866fc5a5abd454794e20f38866fc5a5abd4f88a8e210b8
  | 7, 10, 14 => 0x10cdf8bd357a710b302970010cda5abd4a28a8e20207866d2d80abd454710b30f38866fc5c634b57a8a8e20d480010cdf8b4b57a7109789970010ce03b4b57a710b30997866fc5c634b57a8a8e201f88af0cdf8bb6696af4e215580010cdc62bd4547102402078d10cdf8bb6696af4e214680010cda5abd3885184c82070010cdf8b79696af5151c470010cdf8b4b618af51512d70010cdf8b4b5c2af5151c47000fc5a5abd4546d0b30047866fc5c634b57a8a8e21008
  | 7, 10, 15 => 0x10cdf8bb6676af4e216670010cdf8bb6670c655e96670010cdf8b66696af5151c470010cdf8b4757a8a8e216670010cdf8b4b57a988e214670010cdf8b4b57a8a9001157880fc5a5abd454710b30ed80010ce11b4b5449f1151c47866fc5c634b57a8a8e20a580010cdf8bd376caf4e216670010cdf8b8c696b2d5ea2a7866fc5a5abd454710ae8f38866fc5d1b4b57a710b30f380010cdf8b9a57aa28cd96670010cdf8abd3885989104870010cdf8b1957a8a8978487
  | 7, 11, 0 => 0x866fc5ac34b57a8a8e21668866fc5beb4b57a8a8e20c88866fc5a5abd454710b308380010cdf8b4b632b111516670010cda5abd4547dce202070010cdf8b81696af5151c470010cd151c42cc1a82402070010cdf8b4b5eaaf51516670010cdf8b4b57aa4d389c470010cdf8a2a3881a82403970010cdf8b8c57a988e213570010cdf8bb6696c155e9667000d2d8cabd4545981000d700115df8b4b632af50d16670010cdf8baa670af4e21667000fc5a5abd4546b4b300d7
  | 7, 11, 1 => 0x10cdfb34b454710b306a70010ce1533857a8a8e21667866fc5a5abd4f8710900f380010cdf8acb57a8a8b30487001145f8b4b57a6d0b309970010cdf8b4b454748e216670010cdf8b4b632af53722a70010cdf8b4b640af4e216670010cdf8b67696af5151c47001125f8b4b57a8a8e214670010cdf8bb6696af5231c470010cde7b4b454710b302070010cdf8b4b57a8f8b30ba70010cdf8b4b57a8a8dd16670010cdf8b4b5968a8b306a70010cdf8b4b624af5151667
  | 7, 11, 2 => 0x10cdf8b57696af4e216670010cdf8b4b57a8a8b30d47000fc5a5abd4545982880d70010cdf8b4b4545186406a78d10cdf8bb6696c655e9668001129f8b4b454710a306a70010cdf8b4b57a980e216670010cda5b1957a5984c82070010cda5abd4f88a8e20207001141f8b4b57a8a8da1667866fc5c2b4b57a8a8e20c880010cdf8b4b57a6b4b309970010cdf8b4b57a9ed151c470010cdf8b4b632acd1516670010cdf8be376cd2ce21667866fc5a5abd4547c4b30f38
  | 7, 11, 3 => 0x10ce0cb4b57a8a8b30c870010cdf03b6696af4e216670010cdf8bb6696af4e208670010cdf8b4b57a8a8e212970010cdf8b55696af4e216670010cdf8abd454518640487866fc5a5abd454710b30c880010cdf8b4b66aaf5151667001129f8abd454710a304870010cdf8b4b632af53116670010ce0434b57a8a8d693d7866fc5e2bb6696af4e209980010cdfeb4b57a8a8d39667866fc5a5abd454710b30c380011a9f33b6696af4e21667866fc5db34b57a710b30e28
  | 7, 11, 4 => 0x119219bf176caf4b30c87866fc5a5abd5208a8b309980010cdf8bd3696c651514670010cdf8b4b5b88a8e214670010ce0d3a1696af4e216670010cdf8b4b57a8a8e20f57000fc5a5abd4545986400d70010cdf8b82696af5151c470010cdf8b4b57a8a8e21467866fc5a5abd47c8a8e214680010cdf8b4b5f8a4d1516670010cdf8b4b57a5984c85170010cdf8b4b57a984e214670010ce08bb6696af4d39667000fc5a5a2a3885183500d70010ce04b4b57a8a8e21667
  | 7, 11, 5 => 0x10cdf8b4b57a8a8f81467001065a5abd454710b300d7000fc5c634b57a8a8d080d70010cdf8b8c57a8a8e213570010cdf8bb6696ae0e216670010cdf8b7d696af5151a170010cde4b4b6328a8e216670010cdf8b4b57a8a8e703270010cdf8b4b632af5150fa70010cdf8b4b57a8a8e208a70010cda5abd3885981f0207866fc5f734b57a8a8e215d8866fc5db34b57a710b30f380010cda5abd5448a8df9667000fc55ea2a3885182400d70010cdf8b4b57a7101f0397
  | 7, 11, 6 => 0x89d0cdf8bb6696af4e216680010cdf8b4657a8a8e216670010cdf8b4b6548a8e20f37000fc5c634b632af51500d70010cdf8bbb696af5151c470010cdf8b4b57a8a8e215c7866fc5a5aa7454710b30c880010cdf8b4b57aa28e216670010cdf8b7d696c655ea2a7866fc5a5abd454710b30778866fc5a5ae257a8a8e20c880010cdf8abd454740b30487866fc5a5abd4f88a8e207380010cdf8bc0696af5151c47866fc5c634b632c2d5ea2a80010cdf8b4b57a8a8e20ef7
  | 7, 11, 7 => 0x10cdf8b4b5828a8e216670010cdf8b4b57a8a8b88c87000fc5a5abd454710a30ed7866fc5a5b1957a9f1150c88866fc5a5abd454710b30da80010cdf8b4b57a598640997866fc5a5abd454710b30e78001191f8bb657a710b300d70010cdf8b4b4a28a8e206a70010cdf8b4b57a8a8e218670010cdf8b4b57a8a8e215170010cdf8b8c4547103504870010cdd82bd454710b30207866fc5cbb4b57a8a8b30f380010cdf8b4b3885184c86a70010cdf8b53696af5151c47
  | 7, 11, 8 => 0x10ce0cb4b57a710b309970010ce0434b57a8a89e8c870010cdf8b8c696af4d089978af0cdf8bc576cd2d5e9c48866fc5a5abd454710b30fb80010cdf8b4b5a08a8e216678d10cdf8bd376caf4e216680010cdf8abd4a28a8e204870010cdf8b4b57a8a8b30627866fc5a5abd47a8a8e216680010cdf8b85696c655ea2a70010cdf8b4b5f88a8da1667866fc5a5abd454710a301380010cdf8bcf718d2d151c470010cdf8abd3885184c8487866fc5d4b4b57a8a8e21468
  | 7, 11, 9 => 0x10cdf8b4b5d2a75151c47001145f8b96696af51516670010cda5b0157a8a8e20f370010cdf8b4b632af51516670010cdf8b4b4547dce206a7866fc5a5b1957a8f91516680010cdf8b8c696c655e89970010cdf8b4b57a8a8e203270010cdf8bb670aaf5151c470010cdf8b4b57a710c716670010cdf8bb66c0af4b30c870010cdf8b4b640bd15e9667000fc5a5b194545983500d70010cdf8b4b57a8a8d096670010cdf8b4b57a8a8e216270010cde4b8c696af5151c47
  | 7, 11, 10 => 0x10cdf8bd376cc651516670010cdf8abd4547dce204870010cdf8b4b57a8a8e20f078770cdf8b8c696af5151c48001101f8b4b57a8a8e20ed70010cdf8b4b6329f91516670010cdf8b4b57a8a8e216f70010cdf8ba0656af4e21667866fc5db34b57a710b30c48001191f8b3f57a8a8b30c87000fc5a5abd454710b880d7000fc58cabd4545982400d70010cdf8ba3696af4e20f37000fc5a5abd3885984c80d70010cdf8b4b5c6af5151c470010cda5abd4546ecb30207
  | 7, 11, 11 => 0x10cdf8b86696af5151c470010cdf8abd454754e216670010cdf8b4b454710b30bd70010cdf8b4b6325984c86a70010cdf8b4b4f88a8e206a700113a19bf176caf4e216670010cdf8b4b57a8a8b305f70010cdf8bcf454710b304878af0cdf8bb6718d2d5e9c48866fc5a5af457a8a8b30c880010cdf8b4b57a939151c470010cde4b4b454710b306a7001021a5abd4547109e80d70010cdf8b4b57aa4d051667000fc5a5a2a2cc1a82f80d70010cdf8bbe696af5151c47
  | 7, 11, 12 => 0x10cdf8b4b632b895ea2a70010cdf8b4b57a710b889970010cdf8ba057a8a8b30c87866fc5db33857a710b30f380010cdf8b4b656a090296670010cdf8b1957a5984c84870010cdf8abd4f88a8e204870010cdf8b4b46e8a8e21667867019f8b4b57a8a8e216680010cdf8b4b57a8a8fa1c470010cdf8b4b57a894b30c870010cde4abd454710b304878bf0cdf8b8c696ac1151c480010cdf8b4b57a8a8c40b770010cdf8b4b57a8a8e208370010cdf8b4b57a9e9151c47
  | 7, 11, 13 => 0x10cdf8b85696af5151a07866fc5afb4b57a8a8e216680010ce0434b57a7109e89970010ce0cb4b57a894e216670010cdf8b4b2cc2643505f70010cdf8bb6696af4de96670010cdf8b4b612af51516670010cdf8b4b63caf4e21667866fc5a5abd5208a8b307480010cdf8b4b57a8a8f88f370010ce0d34b57a9a1099c470010cda5b19602af51512f70010cdf8b8c696af4e203e7866fc5a5abd454710b30a180010cdf8bcc57a8a8e216670010cdf8b4b5e8af5151467
  | 7, 11, 14 => 0x1191f8b3f57a710b30997000fc5d02bd454710b300d70010cdf8b4b57a8a8d01667866fc5a5abd4dc8a8e20f380010cdf8b91696c651516670010cdf8bd370aaf5151c47000fc5a5abd44a710b300d70010cdf8bb0718af5151c470010cdf8bc376cd2d5e9c47866fc5a5abd454710b30b68866fc5a5abd454710b30e680010cdf8abd454710b309170010cdf8b4b57a8a8e217670010cda5abd3882644302070010ce1637d696af5151c470010cdf8bb876cd2d5e9c47
  | 7, 11, 15 => 0x10cdf8b4b57a7107982970010cdf8b4b57a8a8e214a70010ce15378670af5151c470010ce1634b57a8a8e21667866fc5a5abd4c4710b30f3800117df8b4b5608a8e20f370010cdf8bb0454710b306a70010cdf8b4b57a890e216670010ce03bb6696af4e214670010cdf8abd3885982403e70010cda5abd4608a8e216670010cdf8bb657aa14e216670010cdf8b4b3885983503e70010cdf8b4b57aa513e22a70010cddb35057a710b302070010cdf8b4a57a8a8e21667
  | 7, 12, 0 => 0x10cdf8bb657a834e214670010cde2bb6696af4e202070010cdf8bee76caf4e216670010cdf8b4b57a8a8ec1c470010cdf8bb6696bf0e216670010cdf8bb657a710d216670010cdf8ba057a710b30997866fc5a5abd454710b303480010cdf8bb6696af4e20f37866fc5a5abd454710b30fe80010cdf8b4b57a8a8f59c470010cdf8bab696af4e216670010cdf8b8c696af5151bb70010cdf8b4b60aaf5151667
  | 8, 0, 0 => 0x10cdf8b4b57a8a8e21661c5000219bf1696af51521338851a0004337e2d2d9fa2a388598354000866fc5a5abd454710d38f380010cdf8b4b57a92d151c42cd000219bf1656af5151c42cc122000459866fc5a5abd454710b34000866d2d5ea2a3885d4b3020800000219bf176caf4e219b2cce00219bf1718d2d5ea2a402712000000866fc5a5abd48c8a8e23c337e2d2d5ea2a426710b30c890010cdf8b4b632af549a2a2cd0002324337e2d2d5ea2a2cc3220004337e2d2d95a2a388598354000866fc5a5abd5088a8e21668
  | 8, 0, 1 => 0x866fc5a5abd454710c6966191200219bf157a8a9009c42cc122000000867045a5abd45469cb33800866fc5b034b57a8a8b30c88866fc5a5abd454710b3099091200219c07696af5151c42cc51a0004337e2d2d8cabd4546d0b340008af0cda5abd454710b302080010cdf8b4b454804e21660d5000219c0a7e2d2d5ea2a38859a000000866fc5a5abd454710433800866d2d5ea2a3885981001980010cdf8b3f57a8a8e2166091000219bf1696af55822a2cc3220004647e2d2d5ea2a38859806c0000011a9f334b57a8a8e21667
  | 8, 0, 2 => 0x113a19bf1696af5151c42cd000219bf1696af5151c431a51a0004337e2d2d902bd536710b3446a8bf0cdf8b4b57a8a8e216698a30cdf8b4b57a8a8e21661e7200219bf176cd2d5ea7c38859a000000866fc5a5abd526634b33800866fc5a5abd454710b313980010cdf8b4b454710b306a0b90000004337e2d2d5c22a388599c004337e2e31a5abd4547104cc000866d2d8cb0157a8a8e216680010cdf8b4b57a8a8e21661e70002324337e2d2d5e9c42cc2660004337e2b155ea2a3885982440007e2d2d5eab0454710b300d8
  | 8, 0, 3 => 0xfc5a5abd454710b300d013000219bf1696c655ea2a2cc4be0004337e2af5151c42cc2642440008d50cdf8b4b57a8a8b30c880010cdf8b4b57a8a9009c422b000219b8c696af5151c42cc082219bf1696af54da2a388598644800866d2d5ea2a3885981001880010cdf8b4b57a8a8e21772cd10cdf8b4b670af5151c42cc3ce4004337e2d2d151c42cc264354000867095f8b4b57a8a8e216680010cdf8b4b57aac0e2166133000219bf1696c655ea2a42659a219bf1696af5151c42cc48085c8008670b9f8b4b57a8a8e21668
  | 8, 0, 4 => 0x10cdf8b4b632af51518d2cd000219bf1696af542a2a38859a219bf17ccd2d5ea2a388598104800867069f8b4b57a8a8e20f380011a9f8b4b57a8a8e216601b000219bf17ccd2d5ea2a2cc3220004336a0d2d5ea2a388598104000866fc5a5abd5368a8e214680010cdf8b4b57a8a8e2166249000219bf1696af5151c432a59a0004337e2d2d5ea2a388598624000866fc5a5b2757a8a8e216680010da19bf157a8a8e2166091000219bf176cd2d5e9c42cc4d60004337e2d2d5eaa2454710b3446a866fc5a5abd454710b30209
  | 8, 0, 5 => 0x10cdf8bc5718d2d5ea2a389000219bf1696af51520d38851a0004337e2fb9a5abd454710b344337e2d2d74abd454710b30c890010cdf8b4b5c4af55122a389000219bf1696af5151c42cc49e0004337e2d2d5ea2a388690b34000866d2d5ea2a388598900208000fc5f334b57a8a8e216601b000219bf1696af5151c431259a0004337e2d2d5ea2a34e5988ac000866fc55ea2a3885982403980010ce11bf1696af5151c42cd000219c2d7e2d2d5ea2a38859a219bf1696af51520d3885986448008af0cdf8b8c696af5151c48
  | 8, 0, 6 => 0x10cdf8be6696af4e21661330002254337e2d2d5ea7c4547120004337e2d2d5ea2a388598944000866fc5a5ae957a8a8e214680010cdf8bdb718d2d5ea2a389000219bf1696af5151882cc3220004337e2d2d8cabd5368a8b34000866fc5a5abd454710cd966800115e19bf157a8a8e216609110cdf8b4b57aa4d151c42cc3ce4004337e2d2d5ea2a2cc518644000894fc5a5abd454710b314680010cdf8b4b57aa39151c42cd0002354337e2d2d5e9c42cc2660004337e2ed9a5b1957a710b340008af0cdf8b4b454710b306a8
  | 8, 0, 7 => 0x10cdf8b4b57a8a8e21462690000004337e2d2d7e22a388599c004337e2d2d5ea7c45471006c0000010cdf8b4b57a8a8e20f370010cda5ac457a8a8e2166041000219bf176ce69a5abd38859a0004337e2d2d742bd454710a340007e2d2d5ea2a388598a300d80010cdfcbf1696af51516619100000043380ed2d5ea2a388519c00433854d2d5ea2a3885981040008670c1f8bb6696af4e216680010cdf8b4b57a8a9089c42cd000219b4b57a8a8e216622a082000433696af5151cd388598104000866fc5a5abd454710df9668
  | 8, 0, 8 => 0x10cdf8b4b632ba55ea2a2cd000219bf1718af5151c42cc122000433696af5151c42cc120104000866fc5a5abd388598a309980010cdf8b4b57a8a8e2048073000219bf176cd2d5e9c42cc1aa0004337e2ed95ea2a41a710b34000866fc5a5b2b57a814e216680011aa19bf1696af5129c42cd000219bf1718d2d151c42cc1aa000451866fc5a5abd45471079c0000010cdf8bb6696af53e1c470010ce05bf1696af5151c42cd10cdf8b4b57a8a8e21b42cc3ce4004337e2d2d8cabd454834b34000866fd1f8abd454710b30488
  | 8, 0, 9 => 0x10cdf8b4b650af5151c42cd000219c117e2d2d5ea2a38851a000433842fc5a5abd454710b34000866fc5a5abd4c4710b313580010cdf8b4b57a8a902966191000219bf17a6af54da2a38859a000433696af5151c42cc4f41040000010cdf8b4b632af51512f7866fc5a5abd45484ce21661e7200000433718d2d5ea2a388081c004337e2e31a5abd454710904000866fc5a5abd4f88a8e21a780010cdf8b4b57a8a8e216609d000219bf1696ce15ea2a3883ce219c117e2d2d5ea2a388598644800866fc5a5abd4a28a8e21668
  | 8, 0, 10 => 0x10ce153f1718d2d5ea2a389000219bf1724d2d5ea2a38859a0004337e2af5151c42cc1202140000010cdf8abd4547102403970010cdf8b4b57a8a8e21662010001f8b4b57a8a9029c42cc0360004337e2e31a5abd4547108ac000867021a5abd454710b302080010ce11b4b57aa89151c42cd0000004336968a8e21660d4081c004337e2d2d5ea2a38859851c000866fc5a5a2a3885989006a80010cdf8b8c6e8d2d5ea2a389000219bf1696af5151c42cc04622fc337e2d2d5ea2a388598644800866fc5a5abd4547dce21668
  | 8, 0, 11 => 0x10ce153f16968a8e21660d5000222c337e2d2d5ea2a38859a000433696af5151c42cc0800dc000866fc5a5a2a3885988a86a80010cdf8b4b57a8a8e216624b10cdf8b4b57a8a8e2166190082619bf1696af5151c431a59879c800866d2d5ea31454710b302080010cdf8bb6696cad5e9c42cd11aa324337e2d2d5ea2a38859a400000866fc5a5acb57a8a8b33800866fc5a5abd454710b301f800000219abd454710b3048040e00219bf1696af53e22a38859a00045f866fc5a5abd454710a34000866fc55ea2a388598900488
  | 8, 0, 12 => 0x10ce03bf1696af5151c42cd000219c2a7e2af5151c42cc1220004337e2d2d5ea2a3885181040007e2d2d5ea2a388598068088000fc5a5abd454710b30c801b000219bf1718d2d5ea2a3881220004337e2af5151c42cc454244000866fc5a5abd5268a8e20f3800000219bf1696af515146190e00219bf176cd2d9fabd38859a2324337e2f99a5abd454710b34800867069f8b4b57a84ce21668000002253f1696af5151c428ce00219bf1696af5151c436e59a000433822fc5a5b1957a8a8b34000866fc5a5abd40a710b30998
  | 8, 0, 13 => 0x10cdf8b4b57a8a8e21b41e70001f8bb6696af5151c42cc036000433834fc5a5abd4f88a8e24000866fc5a5abd3885986409980010cdf8b4b454710b306a091000219c047e2d2d5ea2a38859a000451866fc5a5abd4545988ac4337e2d2d5ea9b454710b30f390010cdf8b8c696af5151c427b0000003f1696af5151c428c035c0045f866fc5a5b1957a8a8b34000866fc5db34b57a804e216680010cdf8b97696cfd5ea2a2cd000219bf1696af5151c42cc4d600046e866fc5a5abd454710b34000866fc5db34b57a8a8b30c88
  | 8, 0, 14 => 0x10cdf8abd454710b313d091000219bf1696af5151c42cc02a219bf1696af51520d38859879cc337e2d2d5ea2a388598640b790010cdf8b4b632af5151660410000004337e2d2d5ea51454711c004337e2d2d8cabd454710b340000010cdf8b8c57a8a8e2048700000219bf1696af4e2146132e00219bf1740af51520538859a0004337e2d2d151c42cc4f4354000866fc5a5abd4547f4e216680010cdf8b4b57a8a8e21a12cd000219b4b57a8a8e216604006a000433810fc5c634b57a8a8e240000010cdf8b8c6968a8e206a7
  | 8, 0, 15 => 0x10ce043f157a8a8e2166091000219c307e2d2d5ea2a38859a000000866fc5a5abd4547dce238000010cdf8a2a388598350487866fc5a5ae957a8a8e21661e7200219bf1696af5151c42cc17e0000007e2d2d8cabd45459806b800867021f8b4b454710b306a80010cdf8b4b57a8a9099c41e7000219c127e2d2d5ea2a38859a0004337e2f4da5abd454598644000866fc5a5abd454880e216680010cdf8b4b632c2d5ea2a2cd000219bf1696af5151c42cc08e0004337e2ed9a5abd3885984cc000866fc5a5ae457a8a8e21668
  | 8, 1, 0 => 0x10cdf8b4b57a8a90d166191000219bf1696af5151c42cc02e000000866fc5a5b1957a5984cb8000010cdf8b4b57a9f1151c470010cdf8b4b57a710b309910d000219bf1696af51521e38859a000000866f25a5abd454710b33800866fc5a5abd454710b31458000fc5e9b4b57a8a8e216601b000219bf1734d2d5ea2a38859a000000866fc5e7b4b454710b33800866fc5a5b3157a9f1151c480010cdf8b4b5baaf5151c42cd000219c1a696af51521338859a0004337e2d2d5eab5454710b34000866fe1f8b4b57a710b30998
  | 8, 1, 1 => 0x117e19bf1696ac1151c42cd000219bf1696af5151c42cc4ea0003f1696af51521a38859806c000867065f8b4b57a8a8e216680010cdf8b4b670af53e22a389000235c337e2d2d5ea2a38859a0004337f6fc5a5abd454710b34000867021f8b4b57a8a8e2115800115e19bf176cd2d5e9c42cd000219bf17a6d2d5e9c42cc266000433832d2d5ea2a434710b34000866fc5a5abd454710c68f380010ee19bf1696af5151c42cd000219bf1696af5151c42cc1aa000451866fc5a5abd4f88a8e24000866fc5d834b57a8a8e21668
  | 8, 1, 2 => 0x10cdf8b4b454710b306a0d1117e19bf1696af5151c42cc3ce400464866fc5a5abd454710a34000866fc5a5abd434710b3099800000219bf1760af5151c42cce002354337e2d2d5ea2a3885860004337e2d2d5ea9b45471079c464866fc5a5abd454710b30c8900119619bf1718d2d5ea2a38910ce08bf1696af5151c42cc3ce4004337e2f15db34b57a710b340008d50ce1534b57a8a8e2166800000219bf1696af4e216607ce002354337e2d2d5ea2a37e59a0004337e2d2d82abd454710b34000866fc5a5abd454710b311e8
  | 8, 1, 3 => 0x10cdf8b8c696af51520f389000219bf1696af5151661e63220004337e2d2d5ea934f88a8e24000866fc5a5abd5608a8e2146800112a19b4b57a8a8e2166041000219bf1696cfd5ea2a38859a000433822d2d5ea2a38869cb344337e2d81a5abd454710b30c8900000219bf1696af5151bb2cce00219bf1696af51520d3883ce000433810fc5a5abd4547109ec464866fc5db34b57a8a8e216690011a619bf1696af5151c42cd10cdf8b4b57aac1151c42cc3224004337e2ed9c634b57a710b34000866fc5a5b2b57a8a8e21668
  | 8, 1, 4 => 0x10cdf8b4b57a8a8e214623f000219bf1696af5151c42cc5560004337e2d2d5ea5e454710b34000866fc5be34b57a8a8e216680010cdf8b4b58aaf5151c42cd000219bf1696af5151c42cc2560004337e2d2d5ea2a402710b340008c30cdf8b4b57a8a8e216680010cdf8b4b57aa4ce218d2cd000219bf1696af51521938859a219bf176cd2d5eab0454710b34c337e2d2d5ea2a3885987982090010cdf8b4b5d2af5151c41e7000219bf1696af53e26d4547120004337e2d2d5ea984f88a8e24000866fc5a5abd454710cd1668
  | 8, 1, 5 => 0x8c90cdf8bd3696af5151c42cd200219bf1696af53e22a3886d20004337e2d2d5ea2a3885982e40000010cdf8b4b57a7104c886700119219bf176caf5151c42cd000219bf1696af5151c428c452000458866fc5a5abd454710b34000866fc5a5abd4547b0e2166800000219bb6696af4e2166040e001f8b4b57a8a8e21661e60360004337e2ed9a5abd388598904000866d2d5ea2a3885981000d800115e19bf1696af50d1c42cd000219bf1696af5151c42cc01e00046a867021a5abd454710b340008c90cdf8b4b632af5151668
  | 8, 1, 6 => 0x866fc5f334b57a8a8e2166191200219bf1696ca95ea2a38859a0004337e2d2d5ea2a3885984cc000866fc5db34b57a710b311580010cdf8b4b57a8a8e21b92cd000219bf1696af4e21661e6266219bf1696af55122a388598104800866fc5a5ae757a8a8e216680010cdf8b4b57a8a8ca966191000219bf1696af515166190312000433696af5151c434e598104000866fc5a5b1957aac11516680010cdf8b4b57aa8915166191000219bf1696af51522338859a0004337e2dc5a5abd454710b3446a866fc5a5abd454710b30c89
  | 8, 1, 7 => 0x112a19bf1718d2d5ea2a3890000004337e2f15db34b57a711c004337e2d2d5ea2a388598acc0007e2d2d5ea2a388654b300d80010cdf8b3f670af5151c42cd000219bf1696af53e22a4267120003f1696af55122a38859806c000866fc5a5ac757a8a8e216680010da19bf1696af5151c42cd000219c237e2d2d5ea2a2cc322228c337e2d2d5ea2a3885984cc80086f0cdf8b4b454710b306a80010cdf8b99696af5151c42cd0002354337e2d2d5ea2a38851a0004337e2d2d5ea2a38859849c0008670a9f8bb6696af4e21668
  | 8, 1, 8 => 0x10cdf8b4b57a8a9011c42cd000219bf176cd2d5e9c42cc1220004337e2d2d5ea2a3885d4b340008930cdf8b4b57a8a8e2166800108df8b4b57a8a8e216601b000219bf1696af5151c42cc4c60004337e2d2d5ea2a3885981cc000866fc5efb4b632af51516680010ce00bf1696af5151c42cd000219bf1696af5151c42cc4f200046a866fc5a32bd454710b34000866fc5a5abf57a8a8e216680010cdf8b4b57a8a8e2166239000219bf1696af53e2594547120004337e2f99a5abd454710a34000867045f8b4b57a8a8e20f38
  | 8, 1, 9 => 0x10cdf8bd3696a6d151c42cd000219bf1696bb55ea2a38859a000000866fc5db38c696af4e23c337e2d2d5ea2a388620b30c890010cdf8b4b57a8a8b3128191000219bf1696af4e21952cc26600045f866fc5a5abd45471079c000866fc5c634b57a8a8e200d80010cdf8b4b57a929151c42cd10cdf8b4b57a8a8e216628c32240044a866fc5a5a2a3885983540000010cdf8b4b57aa411516670010cdf8b4b57a8a8cd966191000219bf1696af5511c42cc2660004337e2fb1a5abd454710b34000866fc5a5a2a3885f4b306a8
  | 8, 1, 10 => 0x10cdf8b4b454710b306a01b0001f8b4b57a8a8e219b2cc0360004337e2d2d5ea2a3885987244337f2fc5a5abd454710b30c890010ce11bf1696af4e216613300022bc337e2d2d5ea2a38859a0004337e2d2d5ea7c454710c6c000866fc55ea2a3885982404480010cdf8bb6696af4e216627b0002254337e2af5151c42cc12200046a866fc5a5b1957a8a8b34000866fc5a5b4257a8a8e216680010cdf8b4b57a8a8e21660330000004337e2d2d5ea82454599c004337e2d2d74abd454710944000866fc5a5abd454894e21668
  | 8, 1, 11 => 0x10cdf8bc5696af5151c42cd000219bf1696c6580abd45459a0004337e2af5151c42cc12006c000866fc5c637d696af5151c480010cdf8b4b57a8a8e216624d000219bf1696af5151c41e60820004337e2d2d5ea2a400710b34000867021f8bb6696af4e2166800000219bf176cd2ce21660d4e00219bf1718d2d5ea2a38869e000000866fc5a5abd4543cc643800866fc5a5abd454720e2166800000219bf1696cad029c42cce00219bf17ccd2d8cabd45459a0003f1696af5151c42cc4a006c000866fc5a5abd454710b31088
  | 8, 1, 12 => 0x10cdf8bdb696af5151c42cd0000004337e2f4d4da2a388599c004337e2d2d5e9c42cc4a04cc000866fc5a5a2a38869cb306a8000001f8b4b57a8a8e20f301ae00219bf1696af54da7c4547120004337e2d2d5ea2a38859885c000866fd1f8b4b57a8a8e216680010cdf8b4b57a710cd966133000219c1a696af5151c42cc0820004337e2d2d732bd454710b340000010cdf8b4b57a8a8e215570010cdf8b4b57a8a8e21661170000004337e2d2d5ea5e454711e2bc337e2d2d9c2bd454710b348000010cdf8bb657a710b30487
  | 8, 1, 13 => 0x10cdf8b4b57a9f11520d389000219bf1696cd98cabd45459a000000866fc5a5abd3883cc4cb800866fc5a5abd4547a4e2166800000219c23696a89151c42cce00219bf1696af5151e838859a219bf1696af515205388598644800866fc5a5b1957a8a8e212f80010cdf8b4b632af51516628d119219bf1696af5151c42cc3ce4004337e2e31a5abd454710b34000866fc5a5abd4e28a8e216680010cdf8abd454710d3966091000219bf1696af5151c42cc06200045f7e2d2d5eab0454710b34000866fc5a5abd454710b30ed8
  | 8, 1, 14 => 0x10cdf8b4b57a8a8e2166241119219bf1696af55122a38859a4004337e2d2d5ea2a3885982140000010cdf8b4b57a8a8e203970010cdfbbf16968a8e21660d5000219bf1696b2d5ea2a38859a000433844fc5a5abd454710b34000866fc5a5b1c57a8a8e2166800000219bf1696af5151c42b2e00219bf1696ba55ea7c454712000433852fc5a5abd454710b34000866fc5a5abd4f88a8b30c88866fc5a5abd5608a8e21661e7200219bf1696af5151c42cc1f20004337e2d2d5ea2a40a710a34000866fc5a834b57a8a8e21668
  | 8, 1, 15 => 0x10cdf8b4b632af5152052cd000219bf1696af51516626a322219bf176cd2d5ea2a388598644800866fc5ba34b57a8a8e216680010cdf8b4b59eaf5151c42cd000219bf1696af53e2644547120004337e2d2d5ea8d454710b34000866fc5a5abd4547c8e216680010cdf8b4b5b4af5151c42cd000219bf1696af5151c428c322000433834fc5c634b57a8a8e240008a30cda5abd454710b3020800119a19bf1696af5151c42cd10cdf8b4b57a8a9099c42cc2664003f1696af53e22a38859806c0000010cda5abd454710b30207
  | 8, 2, 0 => 0x10cdf8b4b57a8a8e2166097000219bf1696b115ea2a38859a219bf1696af515201388598564800866fc5db34b57a8a8e214688d50cdf8b4b57a8a8e21661e720022fc337e2f4da5a2a38859a000433834fc5a5a2a388598354464866fc5f734b57a8a8e216690010cdf8b4b57a9f0e2166133000219c2a7e2d2d5ea2a38859a0004337e2fada5abd454710b34000866fc5a5b1957a8a8b305180010cdf8b4b57a8a8e2166283000219bf1696af5151c42cc4560004337e2d2d5ea2a39a710b34000866d2d9c2bd454710b30208
  | 8, 2, 1 => 0x219bf1696af5151c41dae00219bf1696af4e216626a266000433838fc5a5abd454710b34000866fc5a5abd454710b304880010cdf8b4b632af515166191000219bf1696af559a2a38859a0004337e2d2d5ea9345469cb344337e2f99a5abd454710b30f390010ce08bf1696af53e22a389000219bf1696b515ea2a38859a2324337e2d2d5ea2a38866cb348000010cdf8bc5696af5151c470010cdf8b4b57a8a8e21660e7000219c1a7e2af5151c42cc1220003f1696af5151c42cc4d406c0008d50cdf8b4b5708a8e21668
  | 8, 2, 2 => 0x10cdf8b4b57a8a8da1a72cd000219bf1754d2d5ea2a38859a0004337e2ed9a5b1957a8a8b340007e2d2d5ea2a3885980680a800114619bf1718d2d5ea2a389000219bf1696af5151c42cc4f60003f1696c655ea2a38859806c000866fc5a5abd4547f8e2166800117e19bf1696af53e22a38910cdf8bd3696af5151c42cc322400000866fc5a5b1957a8a8a338008c90cdf8b4b57a8a8e20f3800000219bf1718d2d5ea2a388e00219bf1696af5151c42cc04200044b866fc5a5abd454710b340000010cdf8b4b57a9c5151c47
  | 8, 2, 3 => 0x10cdf8b4b57a8a8b30c80d5000219bf1696af53e22a388082000000866fc55ea2a388598243800866fc5a5b1957a710b3099800114619bf16968a8e21660d5000219c2a7e2ce15ea2a38859a000000866fc5a5abd4f88a8643800867021f8b4b57a8a8e216680010cdf8b8c696ce15ea2a389000219bf1696af55822a3883ce000000866fc5a5abd4547103e38000010cdf8b4b454710b306a7866fc5a5abd454710b31461e7200219bf17a6d2d5ea2a38851a0004337e2e69a5abd454598644000866d2d5ea93454710b30208
  | 8, 2, 4 => 0x10cdf8b4b57a8a8e2166037000219bf1696af5151c42cc29e000447866fc5a5abd454710b34000000fc5a5abd4f88a8e200d70010cdf8b4b57a8a8f29c42cd000219b4b57a8a8e21b42cc0820004337e2d2d9c22a388598354000867035f8b4b57a8a8e216680010cdf8bea696af5151c42cd000219bf1696af518a2a38859a2204337e2d2d5ea2a38859879c8008a30cdf8abd454710b304880010cdf8b90696af5151c42cd10cdf8b4b57a8a8ee9c42cc3ce4003f1734d2d5ea2a38859806c4337e2d2d5ea2a434710b30c89
  | 8, 2, 5 => 0x10cdf8b4b57a710b30990d5000219b4b57a8a9099c42cc0820004337e2e31a5abd53a8a8e240000010cdf8b4b57a9f0e209970010cdf8bd376caf5151c42cd000219bf1696af53f22a38859a0004337e2d2d5ea2a388598aec000866fc5a5abd454710b304d80010cdf8bd3696c655ea2a2cd000219bf1734d2d5e9c42cc26600044a866fc5db34b57a710b340000010cdf8b4b5b4af5151c470010cdf8b3857a8a8e21660910001f8b4b57a8a8e21660d40360004337e2d2d5ea2a434710a340007e2d2d5ea2a3885980680b8
  | 8, 2, 6 => 0x10cdf8b4b640af5151c42cd000219bf1696af53e1c42cc4820004337e2d2d5ea2a3885980d4000866fc5f334b57a8a8e20f380010cdf8b4b632af51521a2cd000235433834d2d5ea2a38859a0004337e2d2d95abd454598644000866fc5c634b57aa4d151c480010cdf8b4b454710b306a0cd10cdf8b4b57a8a9029c42cc3ce4004337e2d2d5ea2a42e710b340008770cdf8b4b57a710b309980010cdf8bd1696af5151c42cd000219bf1696ba5151c42cc4a20004337e2ed9a5abd38859806c0008d50cdf8b4b57a8a8e20f38
  | 8, 2, 7 => 0x10cdf8b8c696af5151c4369000219bf1696af5151c42cc1a20004337e2af549a2a3885982444337e2d2d5ea2a388598798c890010cda5abd454710c6966041000219bf1696af52f22a41a712000465866fc5a5abd454710b34000866fc5abb4b57a8a8e216680010ce073f1696af5151c42cd0001f8b4b656af5151c42cc0360004337e2e45a5abd454710b34000866fc5a5a93454710b306a80010cdf8b4b67eaf515166191000219bf176cd2d5e9c434e59a0004337e2d2d5ea2a3886ecb34000866fc5a5abd454710ca1668
  | 8, 2, 8 => 0x10cdf8b4b57a8a8e216626710cdf8bb6696af5151c42cc3ce4003f1696af51520138859806c000866fc5a5a2a3886d0b306a80010cdf8b4b57a8a8e2166225117e19bf1696af5151c42cc2664004337e2d2d95abd3885984cc0008a30cdf8b4b57aa4d1516680010cdf8b4b57a8a8e21661ad000219bf1696af5151c428c3ce219bf1696af5151c434e598694800866fc5a5abd454710b30be80010ce0ebf1696af5151c42cd0001f8b4b67eaf5151c42cc0360004337e2d2d5ea2a402598644000866fc5a5abd454710b30bc8
  | 8, 2, 9 => 0x866fc5a5abd454710b30f31cf30cdf8b4b57aa89151c42cc322400440866fc5a5abd45471079c000866fc5a5abd4ac8a8e216680010cdf8b69696af5151c42cd000219bf1696cfd5e9c42cc2660004337e2d2d5ea8a454710b34000866fc5a5abd454774e20f38000fc5a5abd454710b300d00f0000004337e2d2d9522a388599c004337e2ed9a5abd388688b344337e2d2d5ea46454710b30f390010cda5abd5368a8e2166041000219bf157a8a8e21b42cc1220004337e2d2d5ea2a388664b34000866fc5c634b57a8a9099c48
  | 8, 2, 10 => 0x10cdf8b4b57aa89151c428d000219bf1696af4e21661322560004337e2d2d5ea8b454710b340008a30cdf8b4b57a8a8da16680010cdf8b4b45484ce21660d5000219bf17d2d2d5ea2a38859a0004337e2d2d5ea013885984cc000867021f8b4b5528a8e21668866fc5a5abd454710b3099041200219bf1696af5151661902660004337e2d2d5ea2a41e710b340000010cdf8b4b57a8a8f29c47866fc5a5abd454710ca96619130cdf8b4b57a8a8e21661903124004337e2af5151d1388598244000866fc55ea2a3885982403c8
  | 8, 2, 11 => 0x10cdf8b8c696af5151c431b00022f4337e2d2d5ea2a38859a2324337e2d2d5ea2a388598354800866fc5a5abd454710c01668866fc5db34b57aa89151c42cd2001f8b4b57a8a8e2166132036000000866fc5a5abd454710aeb8000010cdf8ba3696af4e216670010cdf8abd45484ce2166091000219b4b57a8a9069c42cc082000000866d2d80abd454710b33800866fc5a5b1957a8a8b30f380010cdf8b4b57a8a8e219528d0002324337e2d2d5ea7c4547120004337e2d2d5ea2a388598704433846fc5a5abd454710b30c89
  | 8, 2, 12 => 0x10cdf8b4b57aa41151c42cd000219bf1696af5151c432659a219bf1696af5151c432a5986d48007e2d2d5fabd454710b300d8866fc5a5abd454710cd966191200219bf1696af554a2a38859a0004337e2d2d5ea2a388698b34000867095f8b4b632af51516680010cdf8b4b57aac13e22a389000219bf1696af5152053883ce000000866fc5a5ae9454710943800866d2d74abd454710b30208866fc5e9b4b57a8a8e21661e720021bc337e2d2d5ea2a38859a000433834fc5db34b57a710b3400086708df8b4b57a8a8e21468
  | 8, 2, 13 => 0x10cdf8b4b57a8a8e219b28d000219bf1696b1d5e9c42cc2660004337e2af5151c431a598244000866fc5a5b1957aa8915166800115e19bf1696af5151661910000004337e2d2d5ea2a3e2599c00000866fc5a5abd4f8710903800866fc5a5abd5048a8e216680010cdf8b4b57a710b30991270002353f17ccd2d5ea2a38859a0004337e2d2d151c431a5983544337e2d2d5ea2a388598940c89866fc5a5abd5608a8e21660d5200219bf1696af5151c428c49e0004337e2e8da5b3857a710b34000866fc5a5abd454710b306d8
  | 8, 2, 14 => 0x10cdf8b4b57a8a90b1c42cd00022bbf1696af5151c42cc0360004337e2d2d5ea8a38866cb3400086708df8b4b632af51516680010cdf8b4b57a8a8e20f3191000219bf1696af5151c42cc1120004337e2d2d5ea6e454710b344337e2d2d5ea2a434710b30f3900112a19bf1696af5151c42cd000219c117e2d2d5ea2a34e59a0004337e2e51a5abd454710b34000866fc5a5abd454710a312880010cdf8b9c718d2d5ea2a389000219bf1696af5151c42fa59a0004337e2d2d8cabd454654b34000866fc5c634b57aa6d151c48
  | 8, 2, 15 => 0x219bf176cd2d5e9c42cce0021e4337e2d2d5ea2a38859a0004337e2d2d5ea2a3885982c4000866fc55ea9b454710b3048800119219bf1696af5151bb2cd000219bf1696af5151c42cc0360004337e2e31a5abd454834e24000866fc5a5abd454710b3072800000219bf1696af4e2166052e002224337e2d2d5ea2a38859a0003f1696af5151c838859806c00000117df8b4b5608a8e21667866fc5a5abd454710b30f31bd200219bf157a8a8e21660900fa0004337e2d2d4da2a388598354000866fc5a5abd454710b30c18
  | 8, 3, 0 => 0x117e19bf1696af5151c42b3000219bf1696c655ea2a2cc4a2000000866fc5b4b4b57a8a8e238000010cdf8b97696af51516670010cdf8b8c696ba55ea2a389000219bf1696c655ea2a33659a0004337e2d2d5ea4645471079c0008af0cdf8b4b57a710b309980010cdf8b8c696af515166191000228c337e2ed9a5abd38859a000433822d2d5ea2a388598104000866fc5db34b57a8a8e20f388c90cdf8b4b67eaf5151c42cd2002354337e2d2d5ea7c454712000433820fc5a5abd454710b34000866fc5a5ad557a8a8e21668
  | 8, 3, 1 => 0x10cdf8b4b57a8a8e2166287000219bf176cea5a5abd38859a0003f1718d2d5ea2a38859806c000866fc55ea2a41a710b30488866fc5a5abd454710b30f31c520022fc33696af5151c42cc0820004337e2df5a5abd454710b34000866fc5a5abd454710b30d280010cdf8bb6696ce15e9c42cd000219bf1696b695ea9b4547120004337e2d2d5ea2a38869cb34000866fc5db2bd454710cd96680010cdf8b4b57a8a8e21661f5000219bf17ccd2d5ea7c4547120004337e2d2d5ea2a3883cc73c000866fc5a5a2a41a710b306a8
  | 8, 3, 2 => 0x10cdf8b8c696af4e2166133000000433696af515166190081c004337e2d2d5ea2a43a710b34000866fc5a5abd454598900c8800119219bf167eaf5151c42cd000219bf1696b2d5ea2a2cc3220004337e2ba55ea2a388598244000866fc5c2b4b57a8a8e216680010cdf8b9a696af51519b2cd000219bf27e2d2d5ea2a38859a219bf1696af53e22a3885986448000010cdf8b4b632af5150f370010cdf8bcb696af5151c42cd000219bf1696c155eaa245459a0004337e2d2d5e9c42cc26445c000866fc5a5ae9454710b306a8
  | 8, 3, 3 => 0x22bbf1696af50d1c42cce00219bf77e2d2d5ea2a38859a0003f1696af5151c42cc48006c0000010cdf8bb6670af4e216670010cdf8b4b57a8a8e21a22cd000219bf1696af5151c433059a0004337e2d2d5ea2a38859855c000866fc5a5abd5268a8c696680010cdf8b4b57a8b9151c42cd000219bf1696ac15122a38859a0004337e2d2d8eabd454710b34000866fc5a5aec57a8a8e216688c90cdf8b4b57a8a8e2166133200219bf1696c3d5ea2a38859a0004337e2d2d5ea7c454710a34000866fc5e9b4b57a8a8e20f38
  | 8, 3, 4 => 0x10cdf8b4b57a8a8f29c431b000219bf1696af5151c428c4d6000433810fc5a5abd4546b4b340000010cdf8b4b57a9b9151c470010cdf8b4b57a8a90d1c41e7000219bf1696b895ea2a38859a000000866fc5cd2bd45466cb33800866fc5db34b57aa4ce216680010ce03bf1696af5151c428d10ce153f1696af5151c42cc082400433854fc5a5abd454598644000866fc5a5abd4a28a9029c480010cdf8b4b57a8a8b3115191000219c117e2e31a5abd454712219bf1696af5151c42cc4d4644800000d2d5ea2a3885981000d7
  | 8, 3, 5 => 0x10cdf8b4b57a8a8e20f31bd00022b4337e2d2d5ea2a38859a0004337e2d2d151c42cc1a832c0008670a5a5b3f57a8a8e216680010cdf8b4b57a8a8e2166001000219bf1696af51521038859a00042a7e2d2d5ea2a38859806c4337e2d2d5ea2a388654b30f390010cdf8b4b632af53e22a2cd0002344337e2ed9a5abd38859a00045f866fc5c634b57a8a8e240007e2d2d5ea2a3885988a80d80010ce08bf16968a8e21660d5000000433696af4e2166132081e19bf1696af55122a38859879c800866fc5a5abd388598900998
  | 8, 3, 6 => 0x10cdf8b4b632af5151c428d000219bf1754d2d9fabd38859a0004337e2d2d5e9c42cc4544cc000866fc5a5abd4f88a8e219180010cdf8b4b57a8a8e21660450000004337e2e31a5abd454321c004337e2d2d5ea2a3f8710b34000866fc5a5abd4f88a9029c4800117e19bf16968a8e21660d5000219bf176cd2d5e9c436859a219c237e2d2d5ea2a38859879c800866fc5a5abd454598640488866fc5a5b1957a8a8e2166191200219c1a7e2d2d5ea2a38859a000433822fc55ea2a3885982440000010cdf8b4b57a988e21667
  | 8, 3, 7 => 0x219bf16968a8b30c80d4f0cdf8b4b57a8a8e219b2cc3ce4000007e2e31a5abd45471006bc337e2e69a5abd454710b30c890010cdf8b4b57a8a8e20f31c50000004337e2df5a5abd454711c004337e2df9a5b3f57a8a8e24000866fc5a5b1957a8a8b3135800114a19bf1696af5151c42cd000219b4b57aa89151c434e59a000000866fc5a5abd4547107d38007e2d2d5ea2a3885982400d800117e19bf157a8a8e2166091000219bf1696af51516627a3220004337e2e31a5abd4547101040008670a9f8b4b57a710b30998
  | 8, 3, 8 => 0x10cdf8abd46a8a8e2166091000219bf1696cc55ea2a38859a0004337e2d2d5e9c42cc2642440000010cdf8abd454598640487867021f8b4b57a8a8e2166041200219bf1696cf55ea2a38859a0004337e2dbda5abd454710b34000866fc5a5abd4f88a8e20c880010cdf8b4b57a9a9151c42cd000219c087e2d2d74abd45471200046d866fc5a5abd454710b34000866fc5a5a2a388598350208000fc5a5abd454710b313d01b000219c087e2d2d5ea2a2cc3220004337e2ed9a5abd426710b344337e2d2d5ea2a388598940f39
  | 8, 3, 9 => 0x114619bf1696af5151c42cd000219bf1696af5151c428c1aa0000007e2af5151c42cc12006b8008ab0cdf8b4b57a8a8e216680010cdf8b4b57a710b313d1330000004337e2f4da5b19454599c00000866fc5a5abd454710b33800866fc5a5abd47c8a8e21668001021f8b4b57a8a8e216601b0000004337e2e31a5abd388265c000007e2d2d151c42cc1a806bc337e2d2d5ea2a3885986406a90010cdf8abd454710b3048041000219bf1734d2d5ea2a38851a000000866fc5c2b4b57a8a8e23c64866fc5c634b57a8a8e21669
  | 8, 3, 10 => 0x10cdf8b4b57aa89151c41e7000219bf16f0d2d5ea2a38859a0004337e2e69a5b1957a8a8b34000866fc5a5abd454710b314280010cda5abd454710b302003b0000004337e2d2d712bd454711c00464866d2d5ea2a388598104000866fc5a5abd454710b3013800000219bf157a710b3099090e00219bf1752d2d5ea2a38859a0004337e2d2d9c2bd454710b34000867021f8b4b57a710b3099800000219bf1696710b30990d4e00219bf176cd2d5e9c431a59a0004337e2ed9a5abd4f88a8e240008bf0cdf8b4b6568a8e21668
  | 8, 3, 11 => 0x866fc5a5b3f57a8a8e216619130cdf8b4b57a9f1151c42cc3ce4004337e2f4da5abd4f88a8e244648670a9f8b4b57a8a8e216690010cdf8b4b57a8a8e216613b000219c237e2d2d5ea2a3883ce0004337e2d2d5ea2a388598064000866f4de4b4b57a8a8e216680010cda5abd5608a8e2166041000219bf1696af5151c42cc2ea0004337e2ed9a5abd536710b34000866fc5a5b1957a8a8b306a8866fc5a5b2b57a8a8e2166191200219bf1696af5151c432a3ce000000866fc5a5b1957a9f1153c57866fc5a5b4357a8a8e21669
  | 8, 3, 12 => 0x866fc5a5abd454814e2166133200219bf176cd2d5ea0d38859a0004337e2d2d5ea2a2cc3205f4000866fc5a5b3f57a8a8e21468866fc5a5abd454804e21661912000004337e2d2d7a2bd454599c004337e2d2d5ea2a424710b34000866fc5a5abd53a8a8e216680010cdf8b4b57a8a8b30c8179000219bff7e2d2d5ea2a38859a0004337e2d2d5ea2a2cc1a82fc000866fc5a5abd454710b307080010cdf8b4b656af5151c428d000219bf1696af5151c42cc19a0004337e2d2d5ea2a414710b34000866fc5a5abd43484ce21668
  | 8, 3, 13 => 0x11aa19b4b57a8a8e2166041000219bf1696cad8cabd45459a000464866fc5c634b57a8a8e244337e2d2d5ea2a3885989a8f390011a219bf1696af5151c42cd000219bf1792d2d5ea2a38859a00043380afc5a5abd454710b34000866fc5db34b5d2af4e216680010cdf8b4b57a8a9009c428d000219bf1696af53e22a4347120004337e2d2d5ea2a3884a079c000866fc5a5afc454710cd96680010cdf8b4b57a9b5151c42cd000219bf1696af54c22a38859a0004337e2d2d5ea2a38866c79c000866fc5a5abd5268a8e21668
  | 8, 3, 14 => 0x10cdf8b526968a8e21660d5119219c087e2d2d5ea2a38859a4004337e2d2d5ea2a3a2710b34000866f99a5abd454710b302080010cdf8b4b57a8a8e2166079000219bf1718d2d5eab0454712000000866fc5db2bd41a710b33800866fc5a6b4b57a8a8e2166800119219bf16968a8e21660d5000219bf1696cfd8cabd45459a0004337e2d2d5ea2a3886d0b344337e2d2d5ea2a3885986409990010cdf8b4b45474ce21660d5000219bf16aed2d5e9c42cc2660004337e2d2d5ea2a3886b8b34000866fc5a5abd454710d81668
  | 8, 3, 15 => 0x219bf1696c315ea2a2cce00219bf1696af51521338859a0004337e2d2d5822a388598354000866ff5f8b4b57a8a8e21668866fc5db34b57a8a8e2166133200219bf1760af51521a38859a000000866fc5a5aa9454710b33800867091f8b4b57a8a8e216680010cdf8b4b57a9f125a2a389000219bf1696c655ea2a40259a000461866fc5a5b1957a8a8b34000866d2d9c2bd5448a8e216680010cdf8b4b57a8a8e21461330002324337e2af5151c42cc122219bf1696c655ea2a38859879c800866fc5a5abd5048a9029668
  | 8, 4, 0 => 0x10cdf8bd3696a89151c42cd000219bf16f0d2d9c2bd45471222bc337e2d2d5ea2a388598644800866fc5a5abd454710b300280010cdf8b4b57a8a8f89c42cd000219bf1696af5151c42cc4be219bf1734d2d5ea2a38859879c800866d2d5ea2a388598a3020800000219bf1696c65151952cce00219c117e2ed9a5abd38859a000000866fc5a5b195448a8b33800866fc5a5abd454710a313c80010cdf8abd5608a8e2166091000219bf1696af52ca2a38859a0004337e2d2d5ea2a3885984740000010cdf8b78696af5151c47
  | 8, 4, 1 => 0x10cdf8b4b57a8a8e216619d000219bf1696af5151661903060004337e2d2d5ea2a3bc710b34000866fc5a5abd454710c9166800115e19bf1696af5151c428d000219bf1696af51519b2cc4560004337e2d2d5ea2a388634b34000866fc5a5b3e57a8a8e21668866fc5a5abd454710b30f30d5200219bf1696af5151c42cc00600045f866fc5db34b57a710b34000866fc5a5abd388600b309980011aa19bf1718d2d5ea2a3890002254337e2d2d5ea2a2cc3220004337e2d2d8cabd4545984cc000866fc5a5abd4f88a8e20f38
  | 8, 4, 2 => 0x10d219b4b57a8a8e21660410002354337e2af5151c42cc1220004337e2d2d5ea2a3884d479c000866fc5db34b57a710b3020800000219bf176cd2d5e966190e0021e4337e2d2d5ea2a2cc3220004337e2d2d5ea2a400710a340000010cdf8b4b57a9b5151c470011aa19bf16968a8e21660d5000219bf1696af51516619003600044a7e2d2d5ea2a38859806c4337e2d2d5ea2a3885988a90e98af0cdf8bb6696af5151c42cd200219bf1696af5151d738859a0004337e2f99c634b57a8a8e244337f6fc5a5abd454710b30f39
  | 8, 4, 3 => 0x10cda5abd454814e2166041000219bf1696af5151a72cc3220000007e2ed9a5abd38859806bc57866fc5a5abd454710b3003900112a19bf1696af4e2166133000219bf1738d2d5ea2a38859a0004337e2d2d8caed57a8a8b34000866fc5cbb4b57a8a8e216680010cdf8b4b57a8a8e2166159000219bf1696af54da2a38859a0004337e2d2d5ea7c454710cac000866fc5f334b454710b306a80010cdf8b4b652af5151c42cd10cdf8b8c696af5151c42cc3224004337e2d2d5eaa24f88a8e24000866fc5a5abd454710b303e8
  | 8, 4, 4 => 0x8af0cdf8bd3696af5151c42cd200219c267e2d2d5ea2a38859a0003f1696af5151c434e59806c000866fc5a5abd3885984c80d80010cdf8b4b632af5151c41e7000219bf1696af5151f738866e219bf1696cad5ea2a38859879c800866fc5c634b57a8a8e214680010cdf8b4b57a8a8ff9c42cd000219bf1696af5151c431659a0004337e2d2d5ea71454710a3400086708df8b4b57a9f1151c4800115e19bf1696c655ea2a2cd000231c337e2d2d5ea2a38859a219bf1696af51521a3885984cc800866fc5f32bd454710b30488
  | 8, 4, 5 => 0x10cdf8bb6696af5501c42cd000219bf1696af53e22a3884a20004337e2d2d74abd454710b34000866fc55ea2a388598a304880010cdf8b4b57a9f1151c4337000219b4b57a8a8e2166190082219bf1696af5151c42cc4806448000010cdf8b4b57a880e216670010ce0a3f1696af5151c42cd000219bf16968a8e216628c1aa0004337e2d2d5ea2a388628b344337e2d2d9fabd454710b30f39866fc5a5acb57a8a8e2166191318e19bf1696ce15ea2a38859a4004337e2d2d5ea2a3885c406c000866fc5a5abd454834e21668
  | 8, 4, 6 => 0x119219bf1696af5151c42bb0000004337e2d2d5ea2a3884bdc0000086701da5abd454710b33800866fc5cd34b57a8a8e20f380010cdf8b8c696c655ea2a2cd000000433696af5151c428c081c004337e2e31a5abd454710194000866fc5a5abd454710a312080010cdf8abd454710b304808d000219bf1696af4e21a72cc2660004337e2e31a5abd454684b344337e2d2d5ea2a402710b30f3900000219c1a696af5099c42cce001f93f1696af5151c42cc0360004337e2d2d5ea90454868b34000866fc5a5b4157a8a8e21668
  | 8, 4, 7 => 0x10cdf8b4b57a8a8e218c2cd000219bf1718d2d5ea2a40a7120004337e2d2d7a2bd5368a8b34000866fc5a5abd4547107986a80010cdf8b9a57a8a8e219b2cd000219bf1696c895ea2a38859a0004337e2d2d5ea2a3885989a4000866fc5a5b2557a8a8e216680010cdf8b4b57a991151c42cd000219bf1696af51521838859a0004337e2d2d5ea2a388264434433854fc5a5abd454710b30c89000fc5a5abd45c8a8e216601b000219bb6696af5151c42cc082219bf1696af5151c42cc454644800866fc5a5ae857a8a8e21668
  | 8, 4, 8 => 0x219b4b632af515166040e00219bf16968a9029c42cc1aa219c1a7e2d2d5ea2a3885981048000010cdf8b4b57a8a8d696670010cdf8b4b632af51516624110cdf8b4b57a8a8e2166190122400433810d2d5ea2a3885989ec000001145f8b4b57a8a8da16670010ce0d3f1696af515166191000219c0f7e2d2d5ea2a38859a0004337e2d2d8e31957a8a8b34000866fc5a5abd454710b89668866fc5a5abd454710b30f3133200219bfb7e2d2d5ea2a3883ce000433854fc5a5abd454710a34000866fc5a5abd454710a31158
  | 8, 4, 9 => 0x8c90cdf8b4b57a8a8e216601b20022fc337e2d2d5ea2a38859a000433854fc5a5b1957a8a8b340008d50cdf334b57a8a8e2166800000219bf1696af5151660a2e00219bf1696c655ea2a2cc456000433846fc5a5aa2454710b34000866f4da5abd454710b30208866fc5a5abd454710b313d191200219bf1696af5151c428c12200041a7e2d2d5ea2a38859806c000866fc5a5abd454710b306580010cdf8b8c696af5151c4191000219bf178aed9a5abd4547120004337e2af515205388598244000867045f8b4b57a8a8e21668
  | 8, 4, 10 => 0x10ce043f1696af5151c428d000219b4b57a8a90d1c42cc082000000866fc5a5a2a388518353c337e2d2d5ea2a388598798e490010cdf8b4b67eaf5151c41e7115e19bf1696af5151c42cc3ce4004337e2af5151c42cc320244000867069f8b4b57a710b309980010cdf8b4b57a8a9049c42cd000219bf176ce31a5abd454712219c087e2d2d5ea2a3885986448008c90cdf8bb6696af4e216680010cdf8b4b656af5151c41e7000219bf1696af5151c428c4f60004337e2d2d151c42cc320354000866fc5a5abd5348a8e21668
  | 8, 4, 11 => 0x219bf1718d2d5ea2a342e00219c167e2d2d5ea2a38859a0004337e2d2d5ea2a40271079c0008a30cdf8b4b57a8a8b30c880010cdf8bd3696c65151c42cd000219bf1696af5151c42cc0820004337e2d2d8cabd454598244000866fc5a5aa2454710b3128800000219bf157a8a8e2146090e00219bf176cd2d151c42cc1aa0004337e2d2d5ea35454710b34000866fc5db34b57aac0e216680010cdf8b4b6568a9029c42cd119219bf1696af5151c434e59a400000866fc5a5abd454598643800866fc5a5abd47c8a8b30c88
  | 8, 4, 12 => 0x1191f8b4b67eaf5151c42cd000219bf1696ce15ea2a2cc3220004337e2f1ddb34b57a710b3400000119219bf176caf4e216670010cdf8b4b632af51516627b000219bf1696af5151c42cc3760000007e2d2d5ea2a38859806b800866fc5e734b57a8a8e2166800000219bf1718d2d8cabd454e00219bf1696af55622a38859a0004337e2d2d85abd454710b34000866fc5db2bd454710b304880010cdf8b4b57aa85151c42cd000219bf1696af53e22a3884d60004337e2d2d5ea2a3885980240000010ce0cb4b57a8a8e21667
  | 8, 4, 13 => 0x219bf1696af5151c42e2e00219bf1696af5151c41e6266000000866fc58cabd454598243800866fc5a5b1957a9f1151c4800000219bf1696af4e2166132e001f8b4b670af5151c42cc0360004337e2d2d5ea2a388598074000867021f8b4b632af515166800000219bf1696c65151660d4f0cdf8b8c696af5151c42cc3ce4004337e2f4dc634b57a8a8e24000866fc5a5abd454710b313880010cdf8b4b454710b306a0c710cdf8b4b57a8a8e21661e63b64004337e2d2d5ea2a38859889c0008a2fc5a5abd454710b300d8
  | 8, 4, 14 => 0x10cdf8b4b57a8a8e216616f000219bf17a6af5151c42cc1220004337e2d2d91abd454710b34000866fc5a5abd5408a8e216680011aa19bf176cd2d5e9c42cd0002284337e2d2d5ea2a38859a000000867021a5abd4547109eb8008990cdf8b4b57a8a8e2166800000219bf16968a8b306a0bee00219bf17a6d2d151c42cc1aa0004337e2d2d1c22a3885983540008670a1f8b4b57a8a8e2166800114619bf1696af4e2166133000219bf1740d2d5ea2a38859a0004337e2d2d5ea2a2cc3205d4000866fc5a5abd454710b30908
  | 8, 4, 15 => 0x866fc5a5abd454710b3128211200219bf1696af549a2a2cc322219bf1696af5151c42cc3205f4800866fc5a5abd454710b311d80010cdf8b4b5e8af5151c42cd000219bf1734d2d5ea7c454712000433696af5151c42cc3cc1040007e2d2d5ea2a3885980680c8866fc5a5abd454710b30c817930cdf8b4b57a8a8e21662403ce4004337e2f99db34b57a710b34000866fc5a5abd454710b311080010cdf8b4b670af4e21661330000004647e2cfd5ea2a388599c00433806fc5a5abd454710b34000866fc5c634b57a8a90d1c48
  | 8, 5, 0 => 0xfc5a5abd5268a8e216601b000219bf1696af51520b38859a0004337e2ed9d0b4b57a710b344337e2d2d5ea2a3885988a8f3900115e19bf1696af5151c41e7000219bf1696af55722a38859a2254337e2d2d5ea2a388598034800866fc55ea2a434710b304880010cdf8b4b57a9f1151c40d50000004337e2e815ea2a388599c004337e2d2d5ea2a3f2710b344337e2d2d67abd454710b30f3900000219bf1696af5129c42cce00219bf1696af53422a38859a232433834fc5a5abd454710b34800866fc5a5a2a434710b306a8
  | 8, 5, 1 => 0x10cdf8b4b57a8a8e99c42cd000219bf1696af5151fb38859a0004337e2d2d5ea2a38859888c0007e2d2d5ea2a3886d0b300d8866fc5a5abd454710b30f3091200219c23696af5151c42cc0820004337e2d2d5ea933885984cc000866d2d5ea2a388654b302080010cda5abd5448a8e2166041000219bf1696af5151b42cc3220004337e2d2d5ea2a38859817c000866fc5db34b57a710b31468866fc5a5abd4f88a8e2166133200219bf1696af5152012cc4560004337e2d2d5ea2a3883cc724433854fc5a5abd454710b30f39
  | 8, 5, 2 => 0x10cdf8b4b6328a8e21952cd000219bf1696af4e21b42cc2660004337e2d2d842bd454710b34000866fc5a5b195448a8e216680010cdf8b52696af5151c42cd000219bf179ed2d9fa2a38859a0004337e2d2da22bd454710b34000866fc5a5b2b57a9f1151c48866fc5a5abd454710b313d1e7200219bf1696c315ea2a38859a0004337e2d2d5ea2a3885980ec0008c90cdf8b4b57a8a8e216680010cdf8b8c696af5151c41e7000219bf1696af5152132cc3220004337e2d2d5ea2a3883cc76c0007e2d35a5abd454710b300d8
  | 8, 5, 3 => 0x10cdf8b4b57a8a8e21b22cd112a19bf1696af5151c42cc32240046c866fc5a5abd454710b34000866fc55ea2a3885987984880010cdf8bb6696af5029c42cd000219bf172ad2d5ea2a38859a219c087e2d2d5ea2a38859879c800866fc5bf34b57a8a8e216688c90cdf8b4b670af5151c42cd200219bf1696cf15ea2a38859a0004337e2d2d5eab0454710b34000866fc5a5a2a3885987986a80010cdf8b4b67eaf53e22a389000219b4b57a8a8e21662500820003f1696af51521338859806c000866d2d5ea2a38866cb30208
  | 8, 5, 4 => 0x10cdf8b4b57a710b309911d10cdf8b4b57a8a8e2166190306400000866d2d8cb0157a8a8b33800866fc5e3b4b57a8a8e216680010cdf8b4b57a8a8e216623f000219bf1696af5099c42cc2660004337e2d2d5ea9e454710b34000866fc5c634b57a8a8e219580010cdf8b4b5a4af5151c42cd000000433696af5151c41e6081c004337e2d2d5ea2a38848079c000866fc5a5abd454710b316180010cdf8b8c696af55122a389000219bf1696af51518d2cc3220004337e2d81a5abd454710b34000866fc5a5abd4f88a9009c48
  | 8, 5, 5 => 0x10cdf8b4b57aae1151c42cd000219bf1696a89151c42cc1aa0004337e2d2d5ea2a38859804c000866fc5db34b57a710b30c888790cdf8b4b57a8a8e2166191200219bf1696b3d5ea2a3883ce0003f1696af5151c431a59806c000866fc55ea2a3885dcb304880010ce11bf1718d2d5ea2a38910cdf8b4b57a8a8e21661900364004337e2f7da5abd454710b340008670b5f8b8c696af5151c4800000219bf1696af53422a388e00219bf1696af5151c42cc452000458866fc5a5abd4f88a8e240008950cdf8b4b57a8a8e21468
  | 8, 5, 6 => 0x11aa19bf1696af5151c42cd000219c237e2d2d151c42cc1aa000000866fc5db34b57a710a33800866fc5f2bb6696af4e216680010cdf8abd454710ca966091000219bf1696af53e22a388266000000866fc5a5abd4548048ab800866fc5a5abd454710a300d80010ce153f1696af5151c41e7000219bf1696af54da2a2cc3220004337e2af55122a388598244000866fc5a5abd5328a8e216680010cdf8b4b57aac9151c42cd000219bf1696af5151c422a3ce0004337e2d2d9522a434710b34000866fc5a5a2a388654b306a8
  | 8, 5, 7 => 0x10cdf8b4b57a8a8e21a728d000219bf1696af5151c428c3ea0004337e2f99a5abd454710b340008950cdf8b4b632af51516680010cdf8b4b57a75ce2166133000219bf172cd2d5ea2a38859a0003f1696af54da2a38859806c000866fc5c634b57a8a8e212880010ce11bf157a8a8e2166091000219bf1696af51520338859a0004337e2e31a5abd454710cdc43b866fc5a5abd454710b3099900117e19bf1696af5101c42cd000219bf1696af4e218d2cc2660004337e2ed9a5abd38859814c4337e2d2d5ea2a38869cb30c89
  | 8, 5, 8 => 0x10cdf8abd454710cd966091000219bf1696af54d9c42cc2660004337e2d2d8cabd45459806c000866fc5a5ae957a8a8b30c880010cdf8b4b57a869029c42cd000219bf16968a8e21662501aa0004337e2d2d151c4336598354000866d2d5ea2a3885981001f80010cdf8b4b602af5151c42cd000219b4b57a9f1151c42cc0820004337e2d2d5eab4454710b34000866fc5a5abd50e8a8e216680010cdf8b4b57a8a8e20f3091000000433852d2d5ea2a388599c004337e2d2d5ea2a41a598644000866fc5a5b4357a8a8e21668
  | 8, 5, 9 => 0xfc5a5ae957a8a8e216601b000219bf1696af5151c431059a000000866fc5a5a2a3883cc353800866fc5a5abd454710b3146800115e19bf1696af53e22a389000219bf179ad2d5ea2a38859a0004337e2e85a5abd454710b340000010cdf8baa696af4e2166700116e19bf1696af5151c42cd000219bf157a8a8e2166250122000462866fc5a5abd454710b340000010cdf8bb6696c655e9667000fc5a5abd454834e216601b000219bf170ad2d5ea2a38851a0004337e2d2d5ea2a3884f479c000866fc5a5b2b5448a8e21668
  | 8, 5, 10 => 0x10cdfcbf1696af5151c42cd000219bf178ad2d5ea7c4547120004337e2d2d5ea0d3885984cc000866fc5a5abd454710b3006800000219bf157a8a8e20f3090e00219bf1696cd95ea2a38859a0004337e2d2d8cabd45469cb3400086707df8b4b57a8a8e216680010cdf8b8c57a8a8e216626b000219b4b57a8a8e216626a0820004337e2d2d5ea2a388598874000866fc5a5abd454710b3046800000219bf1696af5151bf2cce00219c087e2d2d5ea2a3883ce000000866fc5bf34b57a8a8e23800866fc5e9bb6696af4e21668
  | 8, 5, 11 => 0x10cdf8bb6696af50d1c42cd000219bf1696c315eab045459a00043382efc5a5abd454710b340008a2fc5a5abd454710da16680010ce1534b670af5151c42cd10ce0d3f1696af5151c42cc3224004337e2d2d5ea2a408710b34000867061f8b4b57a8a8e216680010cdf8b4b5d2af4e2166133000219bf1696af5151c4250456000433864fc5a5abd454710b34000866fc5a5abd454710b3151800110219bf1696af5151c42cd0000004337e2d2d5ea2a388585e19bf16d2d2d5ea2a38859879c800866fc5a5abd454774e21668
  | 8, 5, 12 => 0x10ce103f1696af5151c42cd000219c1a7e2d2d5ea2a38851a000434866fc5a5abd454710b340007e2d2d5ea2a3885c4b300d80010cdf8ba3696af5151c42cd0000004337e2f4ddb2bd388599c00433822fc5a5abd454598644000866fc5a5afc57a8a8e216680010cda5b1957a8a8e21660410002234337e2d2d5ea2a38859a0004337e2e31a5abd4f88a8e24000866fc5cd34b57a8a8d39668866fc5a5abd454710b30f31c1200219bf1696af5151c42cc0ca0004337e2d2d5ea2a3886b4b344337e2d2d5ea2a3885984c8959
  | 8, 5, 13 => 0x219bf1696c815e9c42cce00219bf1696af5151c42cc05622bc337e2d2d9fabd454710b34800866e69a5abd454710b302080010cdf8abd4f88a8e2166091000219bf1696cdd5ea2a38859a0004337e2d2d5ea2a38859828c0008c10cdf8b4b57a8a8e216680010cdf8b4b57a9a11521338900022fc337e2d2d5ea2a2cc3220004117e2d2d5ea2a38859806c000866fc5a5abd454710c896680010cdf8b4b57a9f1151c40f9000219bf1696af51520538859a0004337e2d2d3e22a3885983540008d50cda5abd5448a8e21668
  | 8, 5, 14 => 0x115219bf1696af5151c42cd000219bf1696af5151c42cc322219bf1696af51f22a388598644c4a866fc5a5abd454710b30f390010ce08bf1696af4e2166133000219b4b57a8a8e21660d4082000000866fc5abb4b57a710b33c5e866fc5a5abd5448a8e2166900117df8b4b57a8a8e216601b000219bf1696d195ea2a38859a000000866d2d5ea7c454710103800866fc5a5abd5268a8cd96680010cdf8b4b57a9f1151c4241000219c277e2d2d5ea2a38859a0000008670a99c2bd454710b33800866fc5c634b57a8a8e21358
  | 8, 5, 15 => 0x10cdf8b4b57aa45151c42cd000219c2a7e2d2d5ea7c4547120000007e2d2d5ea2a2cc32006b8000010cdf8b4b57a8a8e214670010cdf8b8c696c655ea2a389000219bf17cad2d5ea2a38859a0004337e2d2d5eaaa454710b34000866fc5a5abd4f88a8e211580010cdf8abd454710b3135091000219bf1718d2d5ea2a3886860004337e2d2d5ea2a418710b34451866fc5a5abd454710b30c890010cdf8b4b454710b31350d5000219bf1696af5151661900820004337e2d2d5ea2a388598044000867069f8b4b632af5151668
  | 8, 6, 0 => 0x10cdf8b4b57a919151c42cd0000004337e2d2d5ea8a388599c004337e2d2d5ea6e454868e24000866fc5b634b57a8a8e216680010cdf8bb6696af4e2166273000219bf176cd2d5ea2a38859a000000866fc5c62bd4547109abc337e2d2d9c2bd454710b30c8900114619bf1696af5151c428d000219bf1696af5151c432e59a0004337e2ed9a5abd38859879c0007e2d2d5ea2a3885981000d80010cdf8b4b57a8a8e216605310cdf8b4b57a8a8e21661e60364004337e2d2d5ea2a36866cb340008bf0cdf8b4b57a710b30998
  | 8, 6, 1 => 0x10cdf8b9a718d2d5ea2a389000219bf1632af5151c42cc1220004337e2d2d5e9c42cc264104000866fc5a5abd4f88a8e2048800114619bf1696af5151c42a310cdf8b4b57a8a8e21a72cc3ce4004337f0fc5a5abd454710b34000866fc5a5abd454710b30da800000219bf1696af4b30c8132e00219bf1696ce15ea2a38851a0004337e2d2d5ea2a38859873c0000010cdf8b4b57a8a8e215170010cdf8b4b6328a8e21660d5000219bf16d2d2d5ea2a3883ce000000866fc5a32bd454710b33c57866fc5a5abd454710b30999
  | 8, 6, 2 => 0x10cdf8b4b57a9f1151c427b000219bf176cd2d5eaa238859a0000007e2d2d5e9c42cc26406b800866fc5a5abd454598640b7800000219bf1696c655ea2a2cce00219bf1696af5151c42cc21a0004337e2d2d5ea2a3883cc7040000010cdf8b4b57a8a8e203270010cdf8b4b57a8a8e21b82cd000219bf16968a8e21660d417e000000866fc5a5abd454684b33800866fc5a5abd454710b306380010cdf8b4b57a8a8e2166007000219b4b656af5151c42cc082219bf1696af5151c42cc3205d4800867071f8b4b57a9f1151c48
  | 8, 6, 3 => 0x10ce043f1696af53e22a389000219b4b57a8a9009c42cc0820004337e2d2d5e9c42cc1201f40000010cdf8b4b4f88a8e206a70010ce11bf176cd2d5e9c42cd000219bf1734af5151c42cc122000000866fc5a5abd4545982fb800866fc5e9b4b57a8a8e216680010cdf8b4b57a8e1151c42cd000219bf1696af5151f12cc4a20004337e2e69a5a2a3885983540008a30cdf8b4b632af51516680010cda5b3f57a8a8e2166041000219bf176cd2d5e9c432a59a0000007e2d2d5ea2a3885c406b800866fc5c634b57a8a8e206a8
  | 8, 6, 4 => 0x112a19bf1696af5151c41e7000219bf176cd2d5e9c433659a0004337e2ea1a5abd454710b34000866fc5e7b4b57a8a8e216680011be19bf1696af5151c42cd000219bf1696af549a2a38851a000451866fc5cd34b57a8a8b34000866fc55ea2a38859835048800115df8b4b57a8a90d1c42cd000219bf176cce15ea2a38859a0004337e2d2d5e9c42cc2644840000010cdf8abd4f88a8e204870010cdf8b4b57aa3d151c42cd000219bf1696ced5ea2a38859a219bf1696af549a2a388598644800866fc5a5b38632af5151668
  | 8, 6, 5 => 0x10cdf8b4b57a989151c42cd000219bf1696af5151c41e6036000000866fc5a5b0557a8a8b33c33834fc5a5abd454710b30f390010cdf8b4b57a8a8e21661bd000219bf1696af5151c42cc412000000866fc55e9c42cc1201f3c68866fc5db34b57a8a8e216690010cdf8b8c696cad5ea2a389000219bf1696c655ea2a41459a000433696af5151c42cc2641044337e2d2d5ea2a3886d0b30c890010cdf8b4b5bcaf5151c42cd00022bc337e2d2d5ea2a3885560004337e2ed9a5abd388598944000866fc5a5abd454868e21668
  | 8, 6, 6 => 0x219bf1718d2d9fabd454712000000866fc5db34b57a71079b800866fc5a5abd454710da1468
  | 9, 0, 0 => 0x866fc5a5abd454804e21668866fc5a5b3f57a8a8e21668866fc5a5b2b57a8a8e21668866fc5a5abd454710b306a80010cdf8b4b57a9f1151c47866fc5cd34b57a8a8e21668866fc5a5b1957a8a8e21668866fc5a5abd454710b31358866fc5a5abd4f88a8e216680010cdf8b4b57a8a8e20f37866fc5a5abd454710b31288866fc5a5abd454710cd966886708df8b4b57a8a8e21668866fc5a5abd454710ca9668866fc5a5abd5448a8e21668866fc5a5abd454710b30f38
  | 9, 0, 1 => 0x10cdf8bb6696af4e21667866fc5a5abd454710b300d88950cdf8b4b57a8a8e216680010cdf8abd454710b30487867021f8b4b57a8a8e216680010cdf8b4b454710b306a7866fc5a5abd454710b313d80010cdf8b8c696af5151c47866fc5a5abd454710b304888670a9f8b4b57a8a8e21668866fc5a5abd454710b311580010cda5abd454710b30207866fc5a5abd454710b31208866fc5c634b57a8a8e216688af0cdf8b4b57a8a8e21668866fc5a5abd454710b30998
  | 9, 0, 2 => 0x866fc5a5abd454710b302080010cdf8b4b57a8a8b30c878bf0cdf8b4b57a8a8e21668867045f8b4b57a8a8e21668866fc5a5ae957a8a8e21668866fc5a5abd454834e21668866fc5a5abd5368a8e21668866fc5a5abd454710c69668866fc5a5abd45484ce21668866fc5a5abd454710da1668866fc5a5abd5268a8e21668866fc5a5b3857a8a8e216688a30cdf8b4b57a8a8e216680010cdf8b4b57a8a8e21667867069f8b4b57a8a8e21668866fc5a5abd454710d39668
  | 9, 0, 3 => 0x866fc5a5abd454868e21668866fc5e9b4b57a8a8e216680010cdf8b4b632af5151667866fc5db34b57a8a8e216680010cdf8b4b57a8a8e21467866fc5a5abd454710b30c88866fc5a5abd454814e21668866fc5a5abd454710b31468866fc5f334b57a8a8e216688d50cdf8b4b57a8a8e21668866fc5a5abd5608a8e216688c90cdf8b4b57a8a8e216680010cdf8b4b57a710b30997000fc5a5abd454710b300d7
  | 10, 0, 0 => 0x10cdf8b4b57a8a8e21667
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 37
  | 4 => 59
  | 5 => 70
  | 6 => 81
  | 7 => 92
  | 8 => 103
  | 9 => 92
  | 10 => 81
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 11 0) :: stateWires n (ids >>> 11)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe38e38e336666659667500000001c71c71cc99999a6998a00000001c71c71cc800000000000000000fff03f03c078786187a6000000003ffff003807f81f80610000000fff000fff80007ff801f0000000000ffffff80000007fff00000000000000007ffffffffff
  | 0, 1 => 0x1ffff0000000007ffffffffff001ffff00000000000000007fff0000000ffffffffffffffffffff0000000fffffffff800000000000000000fff0000007ffffff80000000000000fff0007fff8007fe00000000fc0000ffc7f807e07f9e0000000000fc0fc3f87879e7859
  | 0, 2 => 0x1ffc31c71c71cc99999a6998a001ffc30000000007ffffffffff001ffc300000000019999a6998a0001fff0000000000787fff87bf0001e3f000000000078786187a6001ffff0000000007ffffffffff001ffff000000000007f81f806100001ff00000000000007ff801f
  | 0, 3 => 0x1ffff00000000000000000000001fe000000000007ffffffffe000000000000000007ffffff8000001ffc00000000007ffff9e7ff9001fe000000000007fff8007fe000000000000000007f807e07f9e001e1c0000000000787879e7859000003c00000000066666596675
  | 0, 4 => 0xf0003c000e3800300000000061f0fffc30001c700080000000000fffffff000000ffffffffffffffffe01fffff000fff80007ff801fffe01ff000000fff8000000001f001ffffffffffffffffffffffff001fffffffffffff80000000000001ffff0000000007ffffffffff
  | 0, 5 => 0xfe1e3f00003f03c000000007a6fffffff000ffffff8000000007ffffffff000fff003807f81f8061fffffff03ffff003807f81f8061fffffff000ffffff80000007ffffffffff000ffffff8000000007ffffffff000fff00380000000061fffffff00000000000000000000
  | 0, 6 => 0xf0fffff0001c71ccffffffffffff0fffc30001c71cc99999a6998af0fffc3fffffffffffffffffffff0fffc31c71c71cc99999a6998af0fffc3000ffffff80000007ffff0fffc30001c71cc8000000198af0fffc3000000000000000000000fe1e3ffff03f03c078786187a6
  | 0, 7 => 0xfc0000ffc7f807e07f9e0000000000000ffc00000007f9ef01e1c0000fc0fc3f87879e7859f01e1c0000fc0fc3800000078590f0003c000e38e33666665966750f0003ce38e38e33666665966750f0003c000e38e33000000066750f0003c00000000000000000000
  | 0, 8 => 0xfffffff000ffffff80000000000fffffff00000000000000000000ffe0000fffffffff80000000000ffe0000000ffffff80000000000001fe00000fff0007fff8007fe0001fe00000fff00000000007fe00f0003c000e38fff00000007fff0000000000000ffc7f807e07f9e
  | 0, 9 => 0xffe01fffff000fff80007ff801fffe01ff03f000003800001f8001fffffff000fffffffffffffffffffe0000000fffffffffffff8000fffffffffffffffffffffffffffffffffffff0000007ffffff8000fffffff000ffffffffffffffffffffffff000ffffff80000007fff
  | 0, 10 => 0xffffffffff1c71fc8000061998e0fe1e3ffff03f03c000006187a6ffe01fffff000fff8000061801f0fffffffff00003c7ffffffffff0fe1e3ffff00003c078786187a60fe003ffff03f03c078786187a60fe003ffff00003c00000618006fffffff03ffff003800001f8061
  | 0, 11 => 0xf0001c0000000fc3800079e00190f0003ce38e38e33000065966750f0003ce38000e33666665966750f0003ce38000e3300006590015f0fffc31c71c71cc80001a6998af0fffc31c70001cc99999a6998af0e01c31c71c71cc99999a6998af0e01c31c70001cc80001a6800a
  | 0, 12 => 0xffe003cfff000fff80006590015ffe0000fff000fff800000000000000000fff00000000007ff80000000000fc0000ffc00007e07f9e0000000fc0000ffc00007e0001ef01e1c0000fc0fc3800079e7859f01e1c0000000fc3f87879e7859f0001c0000fc0fc3f87879e7859
  | 0, 13 => 0xffffe00fff000fffffff8007fe0ffffffffff000fff9999fff999fffe01ffffffffffffffffffffffffe01ff000fff0007fff8007fe0ffe01fffff000ffffffffffffffffe01fffff000fff80007ff801fffe01fffff000fff80000000000ffe01ff00000000000000000000
  | 0, 14 => 0xfe1e3f03f03f03c000780187a6fffffff03ffff003800780180610fe1e3f03f03f000078786187a60fe1e3ffff03f03c078786187a60fe1e3f03f03f00000078018020ffffffffffffffff80007ffffff001fe00ffffff00000007ffffe0ffffffffff000ffffffffffffff
  | 0, 15 => 0xf0fffc3fffffffffffffffffffff0fffc31c71c71cc99999a6998af0fffc303ffff003807f81f8061f0fffc30071c700080198068000f0fffc300000000000000000000ffe1ffffff03ffff8007fff803f0fe1e3ffff03f03c00078618026ffe1fff03f03f003800781f8021
  | 1, 0 => 0xf0003ce38e38e33666665966750f0003c038e38003006601900610f0003c00000000000000000000f0fffc31c71c71cc80199a6800af0fffc30071c71cc8019806998afffffff007fff00380198068061f0fffc30071c700099999a6998af0fffff0071c7000807f81f8061
  | 1, 1 => 0x1fe00000fff0007fff8007fe0001fe00000fff000007f8000060f01e1c0000fc0fc3807879e0059f01e1c0000fc0fc3f87879e7859f01e1c0000fc0003807801e00410f0003ce38e38e33006665900750f0003c038e38e33006601966750f0003c038e3800366666596675
  | 1, 2 => 0xfffffff03f000000007f81f8000fffffff000fff000007f8000060fffffff00000000000000000000ffe0000fffffffff80000000000ffe000003ffff003800000000000f0003c03fe38003007f81f80610000000fff0000007ffffff8000000000003f000000007f81f8000
  | 1, 3 => 0xfffffff03ffff003807ffff807ffffffff03ffff003807f81ffffffffffffffffffffffffffffffffffffffffc0000ffc7f807e07f9effffffffffffffff807ffff807ffffffff03ffff003ffffffffffffffffff03ffff003807f81f8061fffffff03ffff00380000000000
  | 1, 4 => 0xfffffff03fffffff807f81fffff000000003f000ffc007f81fff9efffffff03ffff1cf807f81f99ebfffffff03ffff03f807f81f87e7fffffff03ffff003fffffffffffffe000003ffff003ff807e07f9efffffff03ffff00399ff9bf99ebfffffff03ffff00387ff87f87e7
  | 1, 5 => 0xe1e3f1c700700c078786187a600e1e031c71c71cc99999a6998a00e1e03fff03f03c078786187a600e1e031c700700c01818208182ffffffffffffffff807ffff807f0000000fff000000007ffff8000001fe00fc0fffffc007ffe0007efffffff1fffff1cf807f9bf806b
  | 1, 6 => 0xf0003ce3803803006060410624fffffff1fffff00f81ff83f81e3f0fffc31c71c700c819982681820fe1e3f1ff03f00c018782181a2f0e1fc31c70071cc81819a6818a0fe1e3ffff00703c01818618186f0fffc31c71c71cc8181820998a0fe1e3f1c703f03c018182087a6
  | 1, 7 => 0xf0003cfff038030078786186240000000fff00000007878618000001fe00000fff00007878007fe00001e0000003f000078780007a00000000fc0000ffc07800607f9e0000000fc000003c078006007860f0003ce38e38033066605906650f0003ce38e38e3306060416675
  | 1, 8 => 0xfe1e3ffff03f03c000000000000fe1e3ffff000000078786180000fe1e3f00003f000078780007a00fe1e3f000000000000000000000fe0000fff03f03c078786180000fe003cfff03f03c060604106240fe0000fff03f03c000000000000001e00fff03f000078786187a0
  | 1, 9 => 0xfe1ffffff03f03c0787fff87bf0fe1e3fffffffffffffffffffff0fe1e3f000fc0fc3f87879e78590fe1e3ffff1ff1fc9f9f9e79fae0fe1e3ffff03ffff8787fff87bf0fe1e3ffffffffff8787861ffff0fe1e3ffff03f03c7ffffffffff0fe1e3ffff03f03c078786187a6
  | 1, 10 => 0xffe1ffffff03f03f878787f87a7ffffffffffffffff8787861fffff01e1c0ffffc0fc38787861f859ffffffffff1ff1fc87878619faeffe1ffffff03ffff878786187bf0fffffffff03f03c7ffffffffff0ffe1c0fff03f03c787879e78590fffffffff03f03c1f9f9e79fae
  | 1, 11 => 0xf01e1c00001c0fc3981879e1819f01e1c00001c01c098181861808fffffffffffff03f87ff87f87e7f01e1c0fc0fc003f87f807e07c7ffffffffff1ff03c879f86787a6ffe1ffffff03ffff8787fff87bff001fc000003ffc38787f9e07b9ffe1ffffff03f1fc87879e787ae
  | 1, 12 => 0xf0e00001c71c71cc80000000000001fe001c71c700019999a6998000000001c70001cc19999a6998a00000001c700000019999a68000f01ffc00001c71c099999861988001fe000001c70001999800198000000001c0000ffc19801a07f9e00000001c00001cc19801a0198a
  | 1, 13 => 0xf0fffc31c00001cc19801a0198af0fffc30001c01c098181861808f0fffc300000000000000000000f0e00001c71c71cc99999a68000f0ffe001c71c71cc99998001980f0e00001c71c71cc99801a0198af0fe1c01c71c71cc98181861808f0e0000fffffffff80000000000
  | 1, 14 => 0xf0fffc31fffff1cf99ff9bf99ebf0fffc3fff1c7fff9999fff999ff0fffc31c7ffffff99999a6fffff0fffc31c71c71ccffffffffffff0fffc31c71c71cc99999a6998af0fffc31c71c71cc80000000000f0fffc31c700000019999a68000f0fffc30001c700019998001980
  | 1, 15 => 0xf0e003c1c71c71cce6666596675f0fffff1c71c71cc9f9f9e79faef0fffff1c71c71cc99ff9bf99ebf0fffff1c71c71cc9999fff999ff0fffff1c71c71cc99999a6fffff0fffc3fffffffffffffffffffff0fffc3e38e38e3366666596675f0fffc3fff1ff1fc9f9f9e79fae
  | 2, 0 => 0xf1fe3ce381c7e331999e591995ffffffffff1c71fc99999e7998efffffff1ff1c71cf99999bf998bfffffff1c7ffffff99999a6ffff0f0003c1c7e38e3319999a6e675fffffff1c71ff1fc99999a69faefffffff1c7fff1cf99999a699ebf0fffff1c71c71ccfffffffffff
  | 2, 1 => 0xffffffffff1fffff9f9ffff9fbfffffffffff1ff1fc9f9f9e79faeffe0000fff1ff1fc80000000000ff1e1fce381f81f09e1e1c71e2cfffffff1fffff1cf99ff9bf99eb0f0003c1f8e381cf19e61b919ebfffffff1ff1ff1cc999f9a799aaffffffffff1c7fff9999fff999f
  | 2, 2 => 0x3c000e00e03666665966750000000000fc0fc3f87879e78590000000000e00e03606061860510000000000000000000000000000000000000e00e03000000000000000000000000000606061800000000000000e00000606000060400000000000000e0060006006010
  | 2, 3 => 0xe00000e30000000000000000000e000000006600640000000000000000000006600000660000e1e031c7e07e0f61e1e38e1d30f0003c038e38e0360666196071f0001c0000e00fc3e06079e60590f0003c000e38e3360606186675
  | 2, 4 => 0xe38000000000000000000000000000000666600000000000000e00e00e3366606586655f0fffc3e071c7e30e619e46e6140000000e00000ffc66006407f9e0f0003ce00e38e33660064066750000000e00000e3066006406614
  | 2, 5 => 0xe38e03666661866710000000000e38000666600066600000000000e00e0360606186051000000000000000000000000000f0e01c31c7e381cce6661a6e66a0f0003c038e38003666601966610f0003c000e38e33666600066750000000000e3800066660006660
  | 2, 6 => 0xf0fffc3e381c71cce666659198a0f0003ce38e38003666665900610000000e38000000666665900000000000000000000000000000000000000e38000000000000000000000000e00e38e33666665866750000000e00e38e30666664066740000000000ffffc3fffff9e7ff9
  | 2, 7 => 0xf0003ce38e38e33006601900610f0003ce38e38e33000000066750f00000e38e38e33000000000000f00000000000000000000000000000000e38e38e03666665966710000000e38e38000666665966600000000e38000e30666665966140000000e38e00e0366666596051
  | 2, 8 => 0xf0003c000000000666665966750f0003c000000000000000000000f00000e38e38e33666665900000f00000e38e38e33666661866710f00000e38e38e33666600066600f00000e38e38e33660064066140f00000e38e38e33606061860510f1ffc3e38e38e3319999a6998a
  | 2, 9 => 0xf0003c000000000606061800000f0003c000e00000606000060400f0003c000000e00600060060100f0003c1c71c71cc99999a6998a0f0003ce38038030060604106240f0003c038e38003006601900610f0003ce38000e33000065900150f0003c000e38e3300000006675
  | 2, 10 => 0xf0003c000000000666600000000f0003ce00e00e33666065866550f0003ce00000e30660064066140f0003ce00000e30000000000000f0003ce00000000660064000000f0003c000000000660000066000f0003c000e00e03606061860510f0003c000e00e0300000000000
  | 2, 11 => 0xf0003ce38000e30666665966140f0003ce38e00e03666665960510f0003ce38000000666665900000f0003ce38000000000000000000f0003ce00e38e30666664066740f0003c000e38e03666661866710f0003c000e38000666600066600f0003c000e3800000000000000
  | 2, 12 => 0xf0003ce38e38e337ffffffffff0f0003ce38e38e33666665966750f0003ce38e38e33666665900000f0003ce38e38e33666600066600f0003ce38e38e33660064066140f0003ce38e38e33606061860510f0003ce38e38e33000000000000f0003ce38e3800066666596660
  | 2, 13 => 0xf0003cfffe38e337ffffffe6750f0003ce38fffe337fffe597ff50f0003cff8e38fff7fe67f97fff0f0003ce38ff8ff3fe7e7df7e7d0f0003cfffe3fe3f67e7e79e7f70f0003ce3ffffe33e67fe5fe6750f0003cfffe38fffe6667ffe67f0f0003ce38ffffffe6666597fff
  | 2, 14 => 0xfffffffe38ffffffe6666597fff0f0003ce38e38fff66666597fff0f1ffffe38e38e337ffffffffff0f1ffff0000000007ffffffffff0f0003ce38e38e337ffffffe6750f0003ce38e38e337fe67f97fff0f0003cffffffffffffffffffff0f0003cfffffffffe6666596675
  | 2, 15 => 0xf0003ce3fe38e33667fe5fe675fffffffe3ffff003e67fe5f8061ffe01fffffe38fffe6667ffe67f0f0003cfffe38e3366667ffe6750f0003cff8e38fff66667f9667f0fe003ffffe38e3f6666679e6770fe003ffff00003c000006180060fe003f00000000000000000000
  | 3, 0 => 0xfe1e3ffff03f03c078786187a60fe003cfffe3fe3f666665966750f0003cfffe38e3367e7e79e6750fe1e3ffff03f03c67e7e7987a60fe1e3ffffe3f03c67e7861e7e60f0003cff8e38e3f67e667967f70fe1e3ffff03fe3c6787e61e7b6fffffffe3ffffe33e67fe5fe675
  | 3, 1 => 0xf0001c0000000fc3f80079e78190000000000000ffc78007807f9e0000000000000fc0780078078180000000000000000000000000000000000000000fc0000000000000000000000000000780078000000000000000000000780000078000fe1e3ffffe3fe3f67e7e79e7f7
  | 3, 2 => 0x1e000000fc0e03787861878510ffe03fffffc003c7878061f846001e000000fc000078780007840001e000000000000000000000000000000000fc0000000000000000000000000000000787800000000000000000e00fc3786079878590fe1e3f03f03ffc07807f81f838
  | 3, 3 => 0xe00e03606061860510fe1e3f00003f03c787879e07a6f01e1c0000fc0003f87879e0041f0001c0000000fc3f87879e00190000000000000000787879e0000000000000000000000000000000000000000000000000000000000001e000000fc0fc078787807858
  | 3, 4 => 0xf000000000fc0fc380000000000f00000000000000000000000000001e000000fc0e03787879e7851001e000000fc0000787879e78400000000000e00fc3787879e78590000000000000fc0787879e78180000000000e00e03787879e60510000000000000000787879e0000
  | 3, 5 => 0xf000000000fc0fc3f8607987859f000000000fc0fc3f8007807818f000000000fc0fc3e0606186051f000000000fc0fc380000000000f001e3f000fc0fc3878786187a6f01e1c0000fc0fc3807801e0041f0001c0000fc0fc3800079e0019f01e1c0000fc0fc380000007859
  | 3, 6 => 0xf01e1c0000e00e0360606186051f01e1c0fff03f03c078786187a6f01e1c0000000fc3800079e0019f01e1c000000000000000000000f000000000fc0fc3f87879e6051f000000000fc0fc3f87879e0000f01e000000fc0fc3f8786187851f01e000000fc0fc3f8780007840
  | 3, 7 => 0xf01e1c0000fc0fc380000000000f01e1c0000fc0000787879e7840f01e1c0000000fc0787879e7818f01e1c0000e00e03787879e6051f01e1c0000000000787879e0000f01e1c000000000000000000000f01e1c0000fc000078780007840f01e1c0000000fc078007807818
  | 3, 8 => 0xf01e1c0000ffffc3fffff9e7ff9f01e1c0000fffffff87879e7ffff01e1c0000fc0fc3ffffffffffff01e1c0000fc0fc3f87879e7859f01e1c0000fc0fc3f87879e0000f01e1c0000fc0fc3f8780007840f01e1c0000fc0fc3f8007807818f01e1c0000fc0fc3e0606186051
  | 3, 9 => 0xf01e1c0000fc0ffff87879e7fdff0fffc3000fc7fcff87879e79dbf01ffff000fc0fc3ffffffffffff01e1c0000fc0fc3ffffffff859f01ffc0000fc0fc3fffff9e7ff9f01e1c0000fc0fc3fff87fe7fdff01ffc3000fc0fc3f9f9fbef9dbf01e1c0ffffffffffffffffffff
  | 3, 10 => 0xfffffff03fffffc3f87ff9ff879fffffff03ffff003f87ff9f8061000000003f000000787ff9f8000f01ffc0000ffffc3f87ff9e7879fffe1ffffffc0ffff8787fff85fffe01fffff000ffff8787ff801ffffffff000fffffff87879e7ffff01ffc0000ffffc3f87879e7ff9
  | 3, 11 => 0xf0003ce38e38e337e666597e750000000e00000ff07e007c07e1cf0fffc31c7fc7fcff9f9fbef9dbf0fffc3000fc0fc3f87879e7859f0fffc31c71c71cc99999a6998af0fffc31c71c71ccf9f9fbe998af01ffc0000fc7fc3f9f9f9e79d9f0fffc31c71c7fccf999fa6f99a
  | 3, 12 => 0xf01e1c0000fc0fc3f87879e7859f01e1c0000fc0fc3fe7879e7e590f0003ce38e38ff37e667d97e7d0f0003c000000fc0780078078180f0003ce38e38e33666665966750f0003c000000000000000000000f0003ce38e38ff3666665966750f0003ce38e38e337e667d96675
  | 3, 13 => 0xf01e1c0000ff8fc3f87879e7859f01e1c0000fc0fc3fe7e79e78590000000000e38e037e7e79e66710f1e03ce38ff8e337e7e6597e750f0003ce38ff8e33666665966750f0003ce38e38e337e7e6596675001e000000ff80007e7e0007e60f01e1c0e00fc0ff3fe787de7e5d
  | 3, 14 => 0xf0003ce38e38e337e7e7df66750f0003c000000000787879e00000f0003ce38e38e33666665966750f0003c000000000000000000000f0003ce38e38e33666665966750000000e380000007e7e7df0000f01e1c0000ff8fc3fe7e79e7e79f01e1c0000fc0fc3f87879e7859
  | 3, 15 => 0xff1e1fce38e38e3366666596675ff1e1fc00000000000000000000ff1e1c0e38ff8ff3f87879e7859ff0003ce38ff8ff3e6666596675ff00000e38ff8ff3800000000000f0003ce38e38ff37e7e7df7e7df01e1c0e38fc0fc3fe7e7df7859f01e1c0000fc0fc3f87879e7859
  | 4, 0 => 0xfffffff000ffffffff800007fff0000000000000ffc7f800007f9e00000000000000007f800007f8000000000000000000000000000000000000000000000000000000000000000000000007f800000000ff1e1fce38ff8ff3fe7e7df7e7dff1e1fc000fc0fc3f87879e7859
  | 4, 1 => 0xfc0000e307f807e06614ffffffffc0fff003ff807e000610000000fc00000007f807e000000000000000000000000000000000000000fc0000000000000000000000000000000fc07f807807f980000000e00000e307f806407f94ffe01ff03f000003ff8001fff81
  | 4, 2 => 0xfc0000ffc780078078180000000fc0000ffc66006406614001fffffc0000ffc007f81f80610000000fc0000ffc00000007f9e0000000fc0000ffc000000000000000000000000000000000000000000000fc00000007f807e07f800000000fc0000fc07f807e07818
  | 4, 3 => 0xfc0780078078180000000e00000e3066006406614000000003ffff003807f81f80610000000000000ffc00000007f9e0000000000000000000000000000000000fc0000ffc7f807e000000000000fc0000ffc7f800007f80
  | 4, 4 => 0xfc0000ffc780078078180000000fc0000ffc660064066140000000fc0000ffc000000000000000000fc00000007f807e07f800000000fc00000007f807e000000000000000000fc07f807807f980000000e00000e307f806407f9400000000000000007f800007f80
  | 4, 5 => 0xfc0000ffc7ffffffff9e0000000ffffffffffffffffffff0000000fff000ffc7ffffffff9e0000000fff000fffff807ffff9f0000000fc0000ffc7ffffffffff0000000fc0000ffc7f807e07f9e0000000fc0000ffc7f807e000000000000fc0000ffc7f800007f80
  | 4, 6 => 0xffe01fffff000fff80007ff801f0000000fff000ffc7f807ffff9effffffffc0ffffffff807e07ffffffffff000ffffff80000007fff0f0003cfc0e38fff7f807e07ffff0fffc3fc01c7ffcff807e07f9e001fffffc0000ffc7ffffffffff001ffff0000000007ffffffffff
  | 4, 7 => 0xf0fffc31c71c71ccff999a6ff8a0fe1e3ffff03fffc7f87fe1ffbe0fe1e3ffff03f03c078786187a60fe1e3ffff03fffc078786187a60000000fff000ffc7f87fe1ff9e0fe1e3ffff03f03c7f87fe187a60fe1e3ffff03f03c7f87861ffa6ffe01fffff000fffff807ffff9f
  | 4, 8 => 0xf0fffc3fffffffffffffffffffff0fffc3fc71c7ffcff99fe6ff9ef0fffc3fc0000ffc7f807e07f9ef0fffc31c71c71cc99999a6998af0fffc300000000000000000000f0fffc3fc71c7ffc99999a6998a0000000fc7000ffc7f99fe6ff9ef0fffc3fc71c71ccff99fe6998a
  | 4, 9 => 0xf0003ce38e38e33666665966750f0003c000000000000000000000f0003ce38e38e33666665966750f0003ce38e38e337fe665966750000000000e380007fe60007fe00000000fc0e00fff7fe07f87fdf0000000fc0000ffc7f807e07f9e0000000fc0000ffc7fe07f87f9e
  | 4, 10 => 0xfc0000ffc7f807e07f9e0000000fc0e38ffc7fe67e07ffe0000000fc0000ffc7f807e07f9e0000000fc0000ffc7fe67e07f9e0f0003ce38e38ff37fe67d97ffd0000000000e38fc37fe67987ff90f0003ce38e38e337fe66597ff50f0003c0000000007f800007f80
  | 4, 11 => 0xf0003cff8e38ff37fe67f97e7d0f0003cff8e38e337fe67f966750f0003cfc00000007f807e000000f0003ce38e38e33666665966750f0003c000000000000000000000f0003cff8e38e33666665966750000000ff80000007fe67f900000000000fc0e38fff7fe67f87fff
  | 4, 12 => 0xf0003cfc0000ffc000000000000f0003ce38e38e33666665966750f0003c000000000000000000000f00000ff8e38fff000000000000f0003cff8e38e337fe67f97ff50000000ff8000ffc7fe67f97f9e0000000fc0000ffc7f807e07f9e0000000ff8000ffc7f807e07f9e
  | 4, 13 => 0xf0003c000e00fc3786079878590f0003ce38e38e33666665966750f0003c000000000000000000000f0003cff8e38fff7fe67f966750f0003cff8e38fff7fe66597ff50f00000ff8e38fff7f807e07f9e0f0003cff8e38fff7e667d97e7d0f0003cff8e38fff66666596675
  | 4, 14 => 0xf0003cff8e38e337fe67f966750f0003cff80000007fe67f900000f0003cfc0e38ffc7fe67e07ffe0f0003ce38e38e337fe66597ff50f0003c000e380007fe60007fe00f0003cfc0e00fff7fe07f87fdf0f0003cfc0000ffc7f807e07f9e0f0003ce38e38ff37e667d97e7d
  | 4, 15 => 0xf01e1c0000fc0fc3fff879e7859001e000000fc00007ff80007fc00f0003cffffffffffffffffffff0f0003cff8e38fff7fe67f97fff0f0003cff8e38fff7f807e07f9e0f0003cff8e38fff666665966750f0003cff8e38fff000000000000f0003cff8000ffc7fe67f97f9e
  | 5, 0 => 0xf01e1c0fc0fc0fc3fff87fe7859f01e1c0000fc0fc3f87879e78590000000fc00000007ff87fe0000001e000fc0fc0ffc7ff87e07fde0000000fc0000ffc7ff87e07f9ef01e1c0000fc0fc3fff879e7fd9f01e1c0000fc0fc3f87879e7859f01e1c0000fc0fc3f87879e7859
  | 5, 1 => 0xf01e1c000000000000000000000f000000fc0fc0fffff807e07f9ef01e1c0fc0fc0ffff87879e7859f01e1c0000fc0fc3f87879e7859f000000fc0fc0fff800000000000000000fc0000ffc7ff87fe7f9e0000000fc0000ffc7f807e07f9e0000000fc0000ffc7f807e07f9e
  | 5, 2 => 0xf0003cff8e38fff7ffe7ff7fff0000000ff8000ffc7ffe7ff7f9e0f0003cff8e38e337ffe7ff6675f01e1c0000ff8fc3fffe79e7ff9f01e1c0fc0fc0ffffff87fe7fdff01e1c0000fc0fc3fff879e7fd9f01e1c0fc0000ffc7f807e07f9ef01e1c0000fc0fc3f87879e7859
  | 5, 3 => 0x1e000000fc00007fff80078400000000000e380007fff8006660ffe01ff000000fffffff800001f00000000000000007fff8000000000000000000000000000000000000000000000000000000000000ff1e1fcff8ff8ffffffe7ff7fff
  | 5, 4 => 0x1e00000fff000078780007a0001fe00000fff000007f800006000001ff000fff00000007ff801f001fe00000fff00000000007fe00000000fffffffff800000000000000000000fff0000000000000000000000000000000000000000000000000000000007fff8007f80
  | 5, 5 => 0xfff0007fff80066600000000000fff0007fff80000000000000000fff0007fe60007fe00000000000fff0007f800007f80001e000000fff0007e7e0007e60001e000000fff000787800078400000000000fff000666600066600000000000fff00000000000000
  | 5, 6 => 0x1fe000000000007fff8007f80001fe0000000000000000000000001fe000000000007fff8000000001fe000000000007f800007f80001fe00000fc000078780007840001fe00000e3800066660006660001fe00fff000fff80007ff801f001fe0000000000000000000000
  | 5, 7 => 0x1fe00ffffffffffffffffffff001fe00000fff0007ffffffffff001fe00000fff0007fff8007fe0001fe00000fff0007fff8000000001fe00000fff0007f800007f80001fe00000fff00078780007840001fe00000fff00066660006660001fe00000fff00000000000000
  | 5, 8 => 0xfffffff03ffff003ffff81fffe1fffffff03ffff003ffff81f8061fffffff000ffffffffff8007fff001ffff000fff0007ffffffffff001fe00000fff0007ffffffffe0001fe00000fff0007ffffe07ffe001ffc0000fff0007ffff9e7ff9001ffc3000fff0007fff9a6ffea
  | 5, 9 => 0xf0fffc31c7fff1ccffff9a6ffeaf0fffc31c71c71cc99999a6998af0fffc31c7fff1cc99999a6998af0fffc31c71c71ccffff9a6998a0fffe3fffffff03c7fff861ffe60fffe3ffff03f03c078786187a60fe1e3fffffff03c078786187a60fe1e3ffff03f03c7fff86187a6
  | 5, 10 => 0xf0003c000000000000000000000f0003ce38e38e33666665966750000000e380000007fffe590000001fe00e00fffe307fffe407ff4001fe00000fff0007fff8007fe0001fe00000fffe037fffe187ff1001fe00000fff0007fff8007fe0001fe00000fff0007fffe187fe0
  | 5, 11 => 0xf0003c000000000000000000000f00000e38fffe3300000000000001fe00e38fff0007fffe597fe0001fe00000fff0007fff8007fe00f0003ce38e38e337fffe597ff50f0003ce38e38e337fffe5966750f0003c0000000007fff80000000f0003ce38e38e3366666596675
  | 5, 12 => 0xf1fe3ce38e38e33666665966750f1fe3c000000000000000000000f0003ce38fffe337fffe5966750f1fe00e38fffe337fff8007fe00f0003ce38fffe337fe66597ff50f0003ce38fffe33666665966750f0003c000fff000000000000000f0003ce38e38e3366666596675
  | 5, 13 => 0xe00e03787879e60510000000000e38e036666618667100000000000000007ffff9e0000001fe00000ffffc07ffff807ff8001fe00000fff0007fff8007fe0001fe00000fff0007ffff807fe00f1fe3ce38fffe337fffe597ff50f1fe3c000fff0007fff8007fe0
  | 5, 14 => 0xf01e1c0000fc0fc3fffff9e7fd90000000000e38fc37ffff9e7ff9f01e1c0000ff8fc3fffff9e7e79f01e1c0000fc0fc3fffff9e7859f01e1c0000fc0fc3f87879e7859f01e1c0000fc0fc3f87879e78590000000000e38e037ffff9e667100000000000000007ffff9e0000
  | 5, 15 => 0x1fe00000fff0007ffff9e7fe00000000000fffe03666661866710000000000fff00000000000000001fe00000fff0007ffff9e7fe0001fe000000000007ffff9e7f80001fe00000fff0007fff8007fe0001fe00000fff0007fff8007fe00000000000fff00000000000000
  | 6, 0 => 0xf01e1c0000ffffc3fff879e7fd9f01e1c0000ffffc3fe7e79e7e79f01e1c0000ffffc3f87879e7859f01e1c0000fc0fc3f87879e7859f000000000ffffc3e6666186671f000000000ffffc380000000000f000000000ffffc380000000000001fe00000fffe037ffff9e7ff1
  | 6, 1 => 0xf01ffc0000fff0007fff8007fe0f01ffc0000fc0fc3fff879e7fd9f01ffc0000ff8fc3fe7e79e7e79f01ffc0000fc0fc3f87879e7859f01ffc000000000000000000000f01e1c0000ffffc3fffff9e7859f01fe00000ffffc3ffffe187ff1f01fe00000ffffc3ffff8007fe0
  | 6, 2 => 0xf01ffc0000ffffc3f87879e7859f01ffc0000ffffc380000000000f01ffc0000fff0007ffff9e7fe0f01ffc0000fc0fc3fffff9e7fd9f01ffc0000000fc07ffff9e7f98f01ffc0000fc0fc3fffff9e7859f01ffc00000000007ffff9e0000f01ffc000000000000000000000
  | 6, 3 => 0xfc0000ffc7f807e07f9e0000000fc0000ffc7f807e07f9e0000000fc00000007ffffe00000ff1fffce38fffff3fffffdf7ffdff00000e38fffff3800000000000f0003ce38e38e337ffffdf6675f01ffc0000ffffc3fffff9e7ff9f01ffc0000ffffc3ffff8007fe0
  | 6, 4 => 0x1fe00fc0fffffc7fff8007fe0001fe00000fff0007fff8007fe00000000fc0fffffc7f807e07f9e0000000fc0000ffc7f807e07f9e0000000fc0fffffc00000000000001fe00fc0fff0007ffffe07fe0001fe00000fff0007fff8007fe00000000fc0000ffc7ffffe07f9e
  | 6, 5 => 0xf0003cff8ffffff666665966750f0003cff8e38fff7fffff97fff0000000ff8000ffc7fffff97f9e0f0003cff8e38e337fffff96675001fe00fc0fffffc7ffffe07ffe001fe00000fff0007fff8007fe0001fe00fc0000ffc7f807e07f9e001fe0000000000000000000000
  | 6, 6 => 0xf01ffc0fc0ffffffffffffe7ffff01ffc0000ffffc3fffff9e7ff9f01ffc0000fc0fc3f87879e7859f000000fc0ffffff800000000000000000fc0000ffc7fffffe7f9e0f1fe3cff8ffffff7fffff97fff0f0003cff8ffffff7fe67f97fff
  | 6, 7 => 0xfff0000007fff80000000000000fff0000007f807e000000000000fff000000787879e00000000000fff000000666665900000000000fff000000007f81f8000001fffffff00000000000007fff0000000fff00000000000000000
  | 6, 8 => 0xfff000000666665900000000000fff0000000000000000000000000000000007ffff9e000000000000000000007fff80000000000000fc00000007f807e000000000000000000000787879e00000000000e38000000666665900000000000000ffffff80000007fff
  | 6, 9 => 0x1ffff0000000007ffffffffff0000000fff0000007ffffffff9e0000000ffffffffffffffffffff0000000fff0000007ffffffffff0000000fff0000007ffffff80000000000fff0000007fff80000000000000fff0000007f807e000000000000fff000000787879e0000
  | 6, 10 => 0xfffffffffffff003fffffff8061fffffff03ffff003807f81f8061fffffffffffff003807f81f80610f0003cfffe380037ffffff8061f0fffc3fff1c7000fffffff8000ffe01fffff000ffffffffff801fffe01fffff000fff80007ff801f001fffffff0000007ffffffffff
  | 6, 11 => 0xfe1e3ffff0000007ffffff80000fe1e3ffff03f03c078786187a60fe0000fff03f03c7ffffff80000fe1e3ffff03f03c078786187a60fe0000fff03f03c000000000000001e00fff03f0007ffffff87a00000000fff00003c7ffffff878600e1e03fff00700c7ffffff8182
  | 6, 12 => 0xf0fffc31c71c71cc99999a6998af0fffc300000000000000000000f0e0000fff1c71ccfffffff8000f0fffc3fff1c71cc99999a6998af0e0000fff1c71cc80000000000001fe00fff1c70007ffffff99800fffffffff03f03c7ffffffffff0fe1e3ffff03f03c7ffffff87a6
  | 6, 13 => 0xfff000e307ffffffe6140000000fff0000007ffffff80000000000fff0000007ffffffe6000000000fffe00e037ffffffe0510000000fff0000007ffffff8000f0fffc3fffffffffffffffffffff0fffc3fff1c71ccfffffff998af0fffc3fff0000007ffffff8000
  | 6, 14 => 0xf0003cfff000000000000000000f0003ce38e38e33666665966750f0003c000000000000000000000f00000fffe38e33000000000000000000fffe38e037ffffffe6710000000fff0000007ffffff80000000000fffe380007ffffffe6600000000fff0000007ffffff8000
  | 6, 15 => 0xf0003c000e00e03787879e60510f0003ce38e38e33666665966750f0003c000000000000000000000f00000fffe38e337ffffff80000f0003cfffe38e337fffe5966750f0003cfffe38e337fe67f966750f0003cfffe38e337e7e7df66750f0003cfffe38e3366666596675
  | 7, 0 => 0xf0003cfff000e307ffffffe6140f0003cfffe00e037ffffffe0510f0003cfff0000007ffffff80000f0003ce38e38e337fffe5966750f0003c000e380007fff80066600f0003cff8e38e337fe67f966750f0003cfc0000e307f807e066140f0003ce38e38e337e7e7df6675
  | 7, 1 => 0xfff0000007ffffff80000000000fff0000007fffffff8000f0003cffffffffffffffffffff0f0003cfffe38e337ffffffe6750f0003cfffe38e337ffffff80000f0003cfffe38e33666665966750f0003cfffe38e33000000000000f0003cfffe380007ffffffe660
  | 7, 2 => 0xf01e1c0000fc0fc3f87879e7859f01e1c000000000000000000000f000000ffffc0fc3fffffff8000f01e1c0ffffc0fc3f87879e7859f01e1c0000fc0fc3f87879e7859f000000ffffc0fc380000000000001e000ffffc00007fffffff8400000000fff000fc07fffffff818
  | 7, 3 => 0xfff0000007ffffff80000000000fff0000007ffffff80000000000fff00000000000000000ff1e1fcfffff8ff3ffffffffe7d0f0003cfffe38ff37fffffffe7df01e1c0ffffc0fc3ffffffff859f01e1c0fff0000007ffffff8000f01e1c0000fc0fc3fffff9e7859
  | 7, 4 => 0xfff0000007ffffff80000000000fff000ffc7ffffe07f9e0000000fff000ffc7ff87fe7f9e0000000fff000ffc7fe67f97f9e0000000fff000ffc7f807e07f9e0000000fc0000ffc7f807e07f9e0000000fff000ffc000000000000000000fff0000007ffffffff80
  | 7, 5 => 0xfc0000ffc7ffffe07f9e00000000000000007fff8007f800000000000000000000000000000000000fc0000ffc7ff87fe7f9e0000000ff8000ffc7fe67f97f9e0000000fc0000ffc7f807e07f9e0000000000000000000000000000000000fff000ffc7ffffff8000
  | 7, 6 => 0xfe1e3ffff03fffc7ffffffffbe0000000fff000ffc7ffffffff9e0000000fff000ffc7ffffff80000000000fff000ffc7f807e07f9e0000000fff000ffc000000000000000000fff0000007ffffffff800000000fff0000007ffffff80000000000fff0000007ffffff8000
  | 7, 7 => 0xf0003cfc0000ffc7f807e07f9e0f0003ce38e38e33666665966750f0003c000000000000000000000f0003cfffe38fff7ffffffe6750f0003cfffe38fff7fe67f97fff0f0003cfffe38fff666665966750f0003cfffe38e337fffffffff5f0fffc3fff1c7ffcfffffffff9e
  | 7, 8 => 0xf01e1c0ffffc0ffffffffffffdff01e1c0000fc0fc3f87879e78590f0003cfffe38fff7ffffffffff0f0003cfffe38e337fffffffff50f0003cfff000ffc7ffffffff9e0f0003cfffe38e337ffffffe6750f0003cfff0000007ffffff80000f0003cff8e38fff7fe67f97fff
  | 7, 9 => 0x1fe00000fff0007fff8007fe0001fe00000000000000000000000000000ffffff0007ffffff80000000000fff0000007ffffff8000001fe00ffffff0007fff8007fe0001fe00000fff0007fff8007fe00000000ffffff000000000000000000000fff00000000000000000
  | 7, 10 => 0xf0003cffffffe33666665966750f0003cffffff000000000000000f0003c000000000000000000000f00000ffffffe3300000000000001fe00ffffff0007ffffffffe0001fe00fff0000007ffffffff80001fe00fff0000007ffffff8000001fe00000fff0007ffff9e7fe0
  | 7, 11 => 0xf01ffc0fffffffc3ffffffffff9f01ffc0000ffffc3fffff9e7ff9f01ffc0000fc0fc3f87879e7859f000000fffffffc3800000000000f1fe3cffffffe337fffffffff50f1fe3cfff0000007ffffff80000f0003cffffffe337ffffffe6750f0003cfff0000007ffffff8000
  | 7, 12 => 0xffe00000000000007ffffffffffffe000000000000000000000000001fe00ffffffffc7fffffffffe001fe00fff000ffc7ffffffff9e001fe00000fff0007fff8007fe0001fe00000000000000000000000000000ffffffffc7ffffffff9e0000000ffffffffc00000000000
  | 7, 13 => 0xffe0000fff000ffc00000000000ffe0000fff00000000000000000ffe0000000ffffc380000000000ffe0000000fff00000000000000ffe0000fc0000ffc00000000000ffe0000000fc0fc380000000000ffe0000e38e38e3300000000000ffe00001c71c71cc80000000000
  | 7, 14 => 0xffe01fffffffffff80007ff801fffe01fffffffffff80000000000ffe003ffffffffff80000618006ffffffffffffffff80000007fffffe01fffffffffff8000000001fffe0000ffffffffffffffffffffffe0000fffffffff80000000000ffe0000ffffff00000000000000
  | 7, 15 => 0xffe0000fffffffffe6006406614ffe0000fffffffff80000000000ffe0000fffffffffe0606186051ffe0000fffffffff80000000000fffffc3fffffffff99999a6998afffffc31c71c71cc99999a6998affe1e3ffffffffff878786187a6ffffffffffffffff807f81f8061
  | 8, 0 => 0xffe003cfffffffff80000000000ffe003cfff00000066666590000ffe003ce38e38e3366666596675ffe003c00000000000000000000ffe0000fffffffffe6666590000ffe0000fffffffff80000000000ffe0000fffffffffe6660006660ffe0000fffffffff80000000000
  | 8, 1 => 0xfffe1c0000fc0fc3f87879e7859fffe1c000000000000000000000ffe0000ffffffffff87879e0000ffe0000fffffffff80000000000fffe000ffffffffff8780007840ffe0000ffffffffff8007807818ffe0000fffffffff80000000000ffe003cfffffffffe6666596675
  | 8, 2 => 0xffe000000000000000000000000ffe0000fffffffffff807e00000ffe0000fffffffff80000000000ffe0000fffffffffff800007f80ffe0000fffffffff80000000000fffe1fcffffffffffe7e7df7e7dfffe1c0ffffffffff87879e7859fffe1c0fffffffff80000000000
  | 8, 3 => 0xffe0000fffffffffffff8000000ffe0000fffffffff80000000000fffe1c0ffffffffffff87fe7fdfffe003cfffffffffffe67f97fffffe003cfffffffff80000000000ffe0000fffffffffff807e07f9effe0000fffffffff80000000000ffe0000fc0000ffc7f807e07f9e
  | 8, 4 => 0xffe000000000000000000000000ffffe00ffffffffffffffe07ffefffffc0ffffffffffffff9e7ff9ffffe3cfffffffffffffe597ff5ffffe00fffffffffffff8007fe0ffffe00fffffffff80000000000ffffe00000fff0007fff8007fe0ffffe0000000000000000000000
  | 8, 5 => 0xffe0000fffffffff80000000000fffe1c0fffffffffffffffff859ffe003cffffffffffffffffe675ffe003cfffffffff80000000000ffe003cfff0000007ffffff8000ffe0000ffffffffffffffff8000ffe0000fffffffff80000000000ffe0000fff0000007ffffff8000
  | 8, 6 => 0xffffffffff000fff80007ff801ffffffff000ffffff80000007ffffffffff000fff00380000000061fffffff0000000007fffffffffffffffff00000000000000000000ffffe00ffffffffffffffffffe0ffe003cfffffffff80000000000ffe0000ffffffffffffffffff9e
  | 8, 7 => 0xfffffff1c71c71cc80000000000fffffff1c700000019999a68000ffffffffff03ffff8787fff87bfffffffffff03f03c078786187a6fffffff03ffff003807f81f8061fffffff03ffff00380000000000fffffff03f000000007f81f8000fffffff0071c700080198068000
  | 8, 8 => 0xfffffffe3800000066666590000fffffff000e3800066660006660fffffffe00000e3066006406614fffffff000e00e0360606186051ffffffffff1ff1fc9f9f9e79faefffffff1fffff1cf99ff9bf99ebffffffffff1c7fff9999fff999ffffffff1c71c71cc99999a6998a
  | 8, 9 => 0xfffffff000000fc0787879e7818fffffff000000000787879e0000fffffff00000000000000000000fffffff000fc000078780007840fffffff000000fc078007807818fffffffe38e38e3366666596675fffffffe38e38e3300000000000fffffffe38000e3066666596614
  | 8, 10 => 0xffffffffc0000ffc7f807e07f9effffffffc0000ffc00000000000ffffffffc00000007f807e00000fffffff0000000007f800007f80fffffff00000000000000000000fffffffe38ff8ff3fe7e7df7e7dfffffff000fc0fc3f87879e7859fffffff000fc0fc380000000000
  | 8, 11 => 0xfffffff000fff0007fff8007fe0fffffff000fff00000000000000fffffff0000000007fff8007f80fffffff00000000000000000000fffffff0000000007fff8000000fffffff00000000000000000000ffffffffc0fc0ffffff87fe7fdffffffffff8e38fff7fe67f97fff
  | 8, 12 => 0xffffffffff000ffc00000000000fffffffffffc0fc3ffffffff859ffffffffffe38e337ffffffe675ffffffffff0000007ffffff8000ffffffffff00000000000000000ffffffffc0fffffc7ffffe07ffefffffff000ffffc3fffff9e7ff9fffffffe38fffe337fffe597ff5
  | 8, 13 => 0xfffffffffffffffffffffff8000ffffffffffffffffffff8007fe0ffffffffffffffffff807e07f9efffffffffffffffff87879e7859ffffffffffffffffe6666596675ffffffffffffffff80000000000fffffffffffff0007ffffffffe0ffffffffff000ffc7ffffffff9e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6186186112222208220000000000c30c30c48888882088000000000c30c30c488888820880000000049201b01402828000280000000001b492001802a80a00000000000249000481800028a0000000000000024925400000002a80000000000000000000000000000
  | 0, 1 => 0x66dd0000000000000000557f00066dd0000000000000000557f00000006db6db6d5aaaaa8a2a8000000006db6db6d5aaaaa8a2a8000000006db492481aaaaa8a000000000004926db2542aaa8002a8000000006c02496d42a802802a8000000002496c06c1a82828a2800
  | 0, 2 => 0xcd830c30c30c499999a6998a000cd830000000001111124910a000cd830000000001111124910a0000fff0000000000505575853f0000e3b00000000005050618526000ab7600000000000550158061000ab760000000000055015806100001ef0000000000000575801f
  | 0, 3 => 0xefff0000000005555575d57f000ef320000000005555575d560000892200000000055555758000000efd400000000055555145579000ee100000000005555000556000044890000000005500560551e000e1c400000000050505145059000227c00000000044444514475
  | 0, 4 => 0x150225400082000200000000061405100000010400000000000000332efff00000092a5555575d57f33200cd249000dab800028a001f33200cd00000092a0000000001f000efff6db6db6d5fffffffffff000efff6db6db6d5fffffffffff000efff0000000005555575d57f
  | 0, 5 => 0x66161900002d03c000000007a677732dd00092492a0000000007f555bb7600092400200550158061555325401bdb6003802a80a00615553254000b6d25600000002ae1555325400092400200000000061555325400092400200000000061555325400092400200000000061
  | 0, 6 => 0x607ffff00014514c5555575ddff607dd8300014514c1111124998a60754816db7df7ddaaaaa8a3b8a60754810c31c71cc8888882198a607548100034d35c00000003b8a607548100014514c0000000198a60754810001041080000000110a066161949203f03c028280007a6
  | 0, 7 => 0x22244896c0249ffc2a802807f9e2224489000249b7c00000007f9e71160c4249fc0fc3a82828a785971160c4000b40b4200000007859170227c000a28a3244444516675170225c618e38e3322222086675170225c000a28a3200000006675170225c00082082200000004475
  | 0, 8 => 0x77776dd000b6db7e00000007fff77776dd00092492a0000000557f77710006dbffffffaaaaa8a2a807771000000b6db7e00000002a804457610492fff2542aaa8007fe04457610000b6d25400000007fe037266dd000a69b7e00000007fff2224489000249b7c55005607f9e
  | 0, 9 => 0x998016626d000483800029f8001998016602d000003800001f8001777ffff000b6db7e5555575ffff7779922000b6db7e5555575aa8077776dd6dbffffffaaaaa8a7fff77776dd6dbdb6dabaaaaa8a557f77776dd000b6db7e00000007fff77776dd000b6db7e00000007fff
  | 0, 10 => 0x6af54ab92414516c0000061998e0ee163b92402d03c000006187a63ba00ef92400092a0000061801f0aaefff9240000285555575d57f0aa0e3b924000028050506185260aa002bdb601b03c028286182860aa002b92400002800000618006ddd337602d924003800001f8061
  | 0, 11 => 0xb1001c4249000d83800079e00191f0227ca28a28e33000065966751b0227ca28000c23444465944751b0006ca28000c2300006590015e0f55831451451cc80001a6998aa0acd8314500018891111a6910aa0a01831c70c31cc88889a6888aa0a018314500018880001a6800a
  | 0, 12 => 0xbba006cb6d000dab80006db0015bba0000b6d000dab800028a00008880122b6d00048180007ff80002224489b40249ffc00007e07f9e2220089b40000da800007e0001ef1161c4249b40fc3800079e7859b10e1c4249000d83d05079e5059b1001c42496c0fc3a82879e2819
  | 0, 13 => 0xbbaee10b6d000dabd55528a5560bbacdefb6d000dab91117ff911fbba01effff6dbfffaaaafffaa9fbba01efdb66dbb7e2aaad75aa9fbba01efb6d000dab80007ff801fbba01efb6d000dab80007ff801fbba01efb6d000dab80007ff801fbba01ef92400092a0000575801f
  | 0, 14 => 0xee1e3b03603f03c000780187a65dd3a76036936002000780180610cc1e3b036036000050786185260cc1a324b603f014028780182a00cc1a3203603600000078018020fff77ffb6db6dfff80007ffffffccd7732b6db6d6d580007ffffe0bbaefffb6d000dabd5557ffd57f
  | 0, 15 => 0xc0d99026df7df6d5aabba8eaa80c0d99020c71c70c488998868880c0d990201f596001803b80e8000c0d990200718600080198068000c0d990200410400000110048000bfe1bffb7f036dab8007fff803f0ee1a3b936036028000786180269dc1b7603f036003800781f8021
  | 1, 0 => 0x1d02274638e38613226621922611d02274038c30003006601900611d0227402082000200440110061e0f998314718618880199a6800ae0fdd830071c714c8019806998ad5dbb560079a600280198068061c0ddd830071860009119926910ac0dbb76007186000805d8178061
  | 1, 1 => 0x445ba10492fff2542aff8002ae0445ba10012db6000007f8000060f11a1c4249d80d83807879e0059d11a144249fc06c3a87829e2841d11a144009d80003807801e00411f0227ca38c30c23006665900751f0227c038e38a33006601966751d0227c038c3000344664594475
  | 1, 2 => 0xdddbb7603fdb6003807f81f8061dddbb76036db6002007f8158061dddbb7602492400200550158061ddd10006fffff6d7aaaaa8a2a80ddd100003fdb6003802a80a00009d8ab7603fcb2003807f81f806188889226ff492481aaffa9f8000888892203f492001807f81f8000
  | 1, 3 => 0xdddbbff03fdb6003807fd7f807fdddffff03fdb6003807f81fd57fdddbb766fffff6d7aaffa9faae1dddbb766e4b6d6d62ad5295aae1dddbb7627fdb6483807fa9f8061dddbb7603fdb6003807f81f8061dddbb7603fdb6003807f81f8061dddbb7603fdb6003807f81f8061
  | 1, 4 => 0xfffffff03ffffb7f807f81fffffaaacdab03f6dbb7d807f81fff9efdffff703fdf714f807f81f99ebdffbf7f03fdbf03f807f81f87e7dddffff03fdb6003d57fd7fd57fddd548903fdb6003d52ad6a551edddfff703fdb6003917f93f916bdddbf7f03fdb6003857f87f8567
  | 1, 5 => 0xe1e3b18600700c058586185a600e1c031c70c70cc89898a2898200e1c0359601f01c0383820838200e1c0318600700c01818208182fffbbffb7fdb6dab807ffff807f8888922b7f492481807ffff8000667ba99b52db6da8007ffe0007efdfbbf717fdb618b807f9bf806b
  | 1, 6 => 0xe00238c3003803006060410624ddfbf771bfdb700f81ff83f81e3c0f9d0318718700c819982681820ce1e331b603700c018782181a2a0e1d831c700718c81819a6818a0ae1c2b9a600702c0181861818660f5c8318614714c0181820998a06e1e1b18602f03c018182087a6
  | 1, 7 => 0xe80a3adb603a030078786186240880822db6012000078786180004457e10492b7f25407878007fe00441e1049203f014078780007a02224489d80249b7c07800607f9e0220409d8000903c078006007861f0227cc38c38033066605906651f0227cc30a38a3206060416675
  | 1, 8 => 0xee1e3bdb603f03c078786187a60ee1e3bdb6036028078786185260ee1e3bdb603f03c078786187a60ee1e3b924024028050506185260ee1822db603f03c078786182800ee1238db603f03c068684106a40ee1000db603f03c028280002800cc1e32db603f014078786187a0
  | 1, 9 => 0xee1fffdb603f03c0787d7587bf0ee1e3bfff6ff6fdafafaebafa60ee1e3bb6d6e46e9ad2d2ebad260ee1e3bdf70ff0fc8f8f8e38fa60ee1e3bfff03f4bd8787aeb87a60ee1e3bdb627f27c0787861afa60ee1e3bdb603f03c078786187a60ee1e3bdb603f03c078786187a6
  | 1, 10 => 0x9fe1f7fdbf03f03f878787f87a77ff7effdb6b7fb7e0787861ffff79968e6db6b52b420787861f8596ef5ebbdb617f17c07878619fae3fe1effdb603f93e078786187bf0eeffffdb603f03c57d7d75d7ff0eef1c4db603f03c52d2d1452d90eedfbbdb603f03c179796597ae
  | 1, 11 => 0xf11c1c42491c0dc3981879e1819e01c1800411c01c098181861808dffbf7fdbfdbf03f87ff87f87e7d33a54dd89d8903f87f807e07c7cef9f3bdb71bf03c879f86787a6bfe1ffffff03fdbf8787fff87bfb541fd46db03fd978787f9e07b9aee1fbbdf703f1bc87879e787ae
  | 1, 12 => 0xe0f10001c71c71cc88888820880c0ddd021c71c70c499999a69980a0acd831c70c31cc99999a6998a80889021c708208099999a68000e05dd800c31c71c499999861988405dc000821c70441999800198022244891c0249bfc19801a07f9e20244811c00411cc19801a0198a
  | 1, 13 => 0xe0fdd831c41451cc19911a4998ae0fdd831451c41c899191a6990ae0fdd831041041081111124910ae0f99021c71c71cc99999a68880e0fdc001c71c71cc99998821980e0f54811c71c71cc99889a2198ae0fd1801c71c71cc98989861888e0f10007df7df7ddaaaaa8a2a80
  | 1, 14 => 0xe0fdd831df5d71cd99bb9ae998ae0fdd833cf1c75cd9999bae998ae0fdd831c73cf3dc99999a6bb8ae0fdd831c71c71cc99999a6998ae0fdd831c71c71cc99999a6998ae0fdd831c71c71cc99999a6998ae0fdd831c718618899999a6910ae0fdd831861c714c1999924998a
  | 1, 15 => 0xe0f327c1c71c71cccccccd34cf5e0fdfbb1c71c71cc9d9d9e79daee0ffff71c71c71cc99dd9b799ebe0fddef1c71c71cc9999df7999fe0fffdf1c71c71cc99999a6ddffe0fdd837df7df7ddbbbbbaebb8ae0fdd8371c71c719333332cb30ae0fdd835d71df1dc9b9b9a69b8a
  | 2, 0 => 0x5b5dc6caaa1c7c671999e591995eafddab9e71c71ec99999e7998ef9fdde71ef1c71cf99999bf998bf7fffdf1c7befbfe99999a6ffff978ab5e1c7aaaab299999a6e675e6fdf9b1c71ef1fc99999a69faef5fffd71c79e71ce99999a699ebe0fffff1c71c71ccdddddf7ddff
  | 2, 1 => 0xfffdffffff1ffdff9f9ffff9fbfeefdfbbdf71ff1fc9f9f9e79faeeef1000df71ff1fc8a8a8820a80ee1c3b8c711f81f09e1e1c71e2cfdffff71ffdf71cf99ff9bf99eb3d266f51f8c711cf19e61b919ebecfdfb31f71f71cc999f9a799aafbfddefbef1c7def9999fff999f
  | 2, 2 => 0x110227c208e00e03646465964751102044249ec0ec3e86869a68511102044208e00e03606061860511102044000800802404041040511100000208e00e03202020820000000000208400401606061800000002000000e00200606000060400000000200200e0060006006010
  | 2, 3 => 0x200008800000820440044044140200000e00208e30220020022000000000e000004006600640000000000004002082106600000660011e3c4738ee07e0f61e1e38e1d31d02274238e30e0360666196071b1021c4249e00f83e06079e6059170225c208e28e3360606186675
  | 2, 4 => 0x402210000820000444400044600400000410e3821022220002200000000041041000066660000000130204ce08e08e3366606586655c2d990ae0738ee30e619e46e6142224489e00249f7c66006407f9e170225ce00a28e32660064066750200008e00208e3066006406614
  | 2, 5 => 0x1502254618e38e13666661866711502254410e38a12666641066711502254208e20e0364646186471150225400082080244444104471a4a2393555e38398e6661a6e66a1d02274438e3821366660196661170225c410e38a32666600066750402210410e3821066660006660
  | 2, 6 => 0x68754a1e3855554d6666659198a1d02274e38c30403666665900610800020e38410401666665900000800020820000000444445100000800000e3841040122222080000170225ce18e38e33666665866750602218e10e38e306666640667415022546dbefbed7eeeee9a6ef1
  | 2, 7 => 0x1f02274e38e38e33226621922611f0225ce38e38e33222220866751f00000e38e38e33222220822001f00000820820822000000000001d02274e38e38e13666665966710c02230e38e38611666665966600a00028e38618e31666665966141902064e38e10e0366666596051
  | 2, 8 => 0x1f0227c820820822444445144751f0227c820820822444445144751f00020e38e38e33666665922001f02254e38e38e33666661866711f02210e38e38e33666620866601f00008e38e38e33662264866141f02044e38e38e33626261862511f0cd83e38e38e33333332cb30a
  | 2, 9 => 0x1f0227ca28c20c23646465944751f0227c820e20a22646445164751f0227ca20a20e22644465164751f0227c8e38e38e6cccccd34cf51f0227cc30838832464645146751f0227c838c30823446645944751f0227ca28820c23444465944751f0227c820a28a3244444516675
  | 2, 10 => 0x1f0227cc30c30822666645144751f0227ce28e28e33666465966751f0227ce20a28e32664465166751f0227ce20a28e32664465166751f0227ce20820c22664465144751f0227cc20a28a32664445166751f0227ca28e20e23646465964751f0227ca28e20e2364646596475
  | 2, 11 => 0x1f0227ce38e38e33666665966751f0227ce38e30e23666665964751f0227ce38c30c23666665944751f0227ce38c30c23666665944751f0227ce30e38e32666665166751f0227ce38e38e33666665966751f0227cc30e38a32666645166751f0227cc30e38a3266664516675
  | 2, 12 => 0x1f0227ce38e38e33666665966751f0227ce38e38e33666665966751f0227ce38e38e33666665966751f0227ce38e38e33666665966751f0227ce38e38e33666665966751f0227ce38e38e33666665966751f0227ce38e38e33666665966751f0227ce38e38e3366666596675
  | 2, 13 => 0x1f0227cefbebaeb3eeeeedb66751f0227cebaefbe776eeee596ef51f0227cef8e79ef76ee66d96ef51f0227ce79ef8ef3ee6e6db6e751f0227cebae3be3766e6e5966f51f0227ce3bebae33e66ee5b66751f0227ce79e38eb3e6666db66751f0227ce38e79e7766666596ef5
  | 2, 14 => 0x7f776fde38f7df7f66666597fff3f266fde38e79f7f66666597fff1f0efffe38e38e33777777df77f1f0efff8208208225555575d57f1f0ab7ee38e38e33777777de6751f066fde38e38e337766779777f1f0227cefbefbef7eeeeedb6ef51f0227cefbefbef7eeeeedb6ef5
  | 2, 15 => 0x9f8ab7ee3febae33e67fe5fe675dddbb76e3fdb6403e67fe5f8061bfa23fff7de38fbbe6667ffe67f9f8237ef7de38eb3e6667ffe6753f222fdf78e38fbb66667f9667f1fa227ff3ce38e3b6666679e6771fa227f92482082a4444471c4771fa227f92482082a4444471c477
  | 3, 0 => 0x1fe3e7fdb683f83e47c7c71c7f71fe327cfbee3fe3f66e6e5966f51f82a7efbee3ae3367e7e79e6750ee1e3bfbe43f43d67e7e7987a60ee3e3bdb6e3f23c67e7861e7e61f2267dfb8e39e3f67e667967f70ee1e3bfb623fe3c6787e61e7b6dfdbb7ee3ffbee33e67fe5fe675
  | 3, 1 => 0xb1041c4249240fc3f80079e78192224489240249ffc78007807f9e2004080240240fc0780078078182004080000000900500050050182000000240240fc0280028028000000000240000480780078000000004000000240240780000078001fe3e7ffbee3fe3f67e7e79e7f7
  | 3, 2 => 0x511e044208fc0e43787861878514abe02b924fc02687878061f846401e000000fc024078780007840401e000000900000505000050404010000000fc02402828000280000080000004800007878000000031060c4248e40fc3786079878592cc5ab2276276fc07807f81f838
  | 3, 3 => 0x9102044249e80e83e86869a605186697192494ad4bdf87879e07a6d11a144249d80483f87879e0041b1081c4249480d83f87879e00198008100249480481f87879e00008008100000000000505051400008000000249480481a82828a0000601e080240fc0fc078787807858
  | 3, 4 => 0xf110000249fc0fc3a82828a2800f11000000090090200000000000d11e144249fc0ec3f87879e7851c01e100249fc06c1f87879e7840b10e1c4249ec0fc3f87879e7859a00c1802496c0fc1f87879e7818910a144249e80e83f87879e6051910a144249c80c83f87879e4051
  | 3, 5 => 0xf1160c4249fc0fc3f86879a7859f114080249fc0fc3f82878a7818f112044249fc0fc3e86869a6851f112044249fc0fc3e86869a6851f110e3b249fc0fc3ad2d2ebad26f11a144249fc0fc3a87829e2841f1101c4249fc0fc3a82879e2819f1160c4249fc0fc3a82828a7859
  | 3, 6 => 0xf11e1c4208f00f03707071c7059f11e1c449291b91652d2d1452d9f11e1c4249900d83d05079e5059f11e1c400090090250505145059f11a144249fc0fc3f87879e6851f118100249fc0fc3f87879e2800f11e044249fc0fc3f87869a7851f11e000249fc0fc3f87828a7840
  | 3, 7 => 0xf11e1c4249fc0fc3f87879e7859f11e1c4249fc0fc3f87879e7859f11e1c4249fc0fc3f87879e7859f11e1c4249f80f83f87879e7059f11e1c4249d80d83f87879e5059f11e1c4249d80d83f87879e5059f11e1c4000fc0b4278785147859f11e1c4240b40fc278507947859
  | 3, 8 => 0xf11e1c46dbfdbfd7fafaf9e7ad9f11e1c4249fc9fd7f87879e7ad9f11e1c4249fc0fc3f87879e7859f11e1c4249fc0fc3f87879e7859f11e1c4249fc0fc3f87879e7859f11e1c4249fc0fc3f87879e7859f11e1c4249fc0fc3f87879e7859f11e1c4249fc0fc3f87879e7859
  | 3, 9 => 0xf33e5cd249fc9ffff87879e7fdff17f5c5249fc5fcff87879e79dbf11efff249fc0fc3fd7d7fffd7ff11e9e6249fc0fc3fd7d7fff859f11efd4249fc0fc3fd7d79e7d79f11e5cd249fc0fc3fd787fe7d5ff11edc7249fc0fc3f9797bef95bf11e1c46dbfdbfd7fafaf9e7ad9
  | 3, 10 => 0xfddfbf627fff6fc3f87ff9ff879dddbb7627fdb6483f87ff9f8061888892227f492481f87ff9f8000f55fbd425bff6fc3f87ff9e7879fbbe1efb6dfc0febf8787fff85fbba81efb6d480dabf8787ff801ff77f7dd249fedffff87879e7ffff55f7d4249fedfd7f87879e7ff9
  | 3, 11 => 0x1f0627ce38e78e737e666597e752204088e40248ff07e007c07e1cf1ffdc73cffc7fcff9f9fbef9dbf1ffdc734dfc4fcbf9797bef95bf1ffdc71c79c79ced9d9db6d9dbe0fdd833cf5c75cdf9f9fbe998af15fdc42cbfc7fc7f9f9f9e79d9e0fdd833c73c7fccf999fa6f99a
  | 3, 12 => 0xf31e1cca49fc0fe3fc787de7c5df11e1c4649fc8fd3fe7879e7e593f062fce78e78ff37e667d97e7d3f062fca60a60fe27c447d17c7d3f062fce38e38f337666759767d3f062fc8208209225444551547d3f0227ce78e78ff36e666d96e751f0227ce78e38eb37e667d96675
  | 3, 13 => 0xf51e1c4659ff8fd3fa7a79e7a59f11e1c4659fd0fc3fe7e79e7859950a354659eb8e93fe7e79e66715f1e27ce38ff8e737e7e6597e755f1227ce38ff8e736e6e6596e751f0a27ce38eb8e337e7e6596675441e210410ff82507e7e0007e60f31e1cce49fc8ff3fe787de7e5d
  | 3, 14 => 0x9f0a37ce79eb8eb3fe7e7df66759f0a37ca69ca0ca3fc7c7df44759f0a37ce38e38e33767675d66759f0a37c820820822545455544759f0227ce79eb8eb3ee6e6db66758808120e79490481fe7e7df0000f51e3d4659ff8fd3fe7e79e7e79f51e3d4249fe0fc3fc7c79e7c79
  | 3, 15 => 0xff1e3fce38f38f33767675d767dff1e3fc8209209225454555547dff1e1c4e79ff8ff3fa7a79e7a59ff1227ce79ff8ff3ee6e6db6e75ff10000e79ff8ff3aa2a28a2a00bf0e3fce79ef8ff3fe7e7df7e7df91e1e4e79fd0fc3fe7e7df7859f91e1e4a69fc0fc3fc7c7df7859
  | 4, 0 => 0x77776dd480b6db7e7f800007fff2224489480249b7c7f800007f9e00044004802492547f800007f8000044000000000005500000550000000004802492542a800002a8000000004800000007f800000000ff1e3fce79ff8ff3fe7e7df7e7dff1e3fca69fe0fe3fc7c7df7c7d
  | 4, 1 => 0x200008fc0208eb07f807e066145553254fc09244827f807e000610000000fc00004807f807e000000000000900000000550056000000000000fc00004802a80280000020044806c0249fd47f807807f980204408e80249e747f806407f9499845664ad249257ff8001fff81
  | 4, 2 => 0x2224080fc0249ffc7a807807a982220008fc0249ffc6e806c06e94222ab76fc0249ffc2ad5295aae12224489fc0249ffc2a802807f9e2220000fc0249ffc2a802802a802220000900000928000000000000004400fc02496d47f807e07f802004080fc0240fc07f807e07818
  | 4, 3 => 0x2224489d80249b7c7f805607f9e2224489b40240fe87d007e07d1e2224489f00208f387700760771e222448991b492929d52ad6a551e2224489900249b7c55005607f9e22244899000009285500560551e2220000fc0249ffc7f807e02a802224400fc0249ffc7f802807f80
  | 4, 4 => 0x2224489fc0249ffc7f807e07f9e2224489fc0249ffc7f807e07f9e2224489fc0249ffc7f807e07f9e2224489fc0249ffc7f807e07f9e2224489fc0000da87f807e0551e2224489fc0249ffc7f807e07f9e2224489f80249f7c7f807607f9e2224489d80249b7c7f805607f9e
  | 4, 5 => 0x222cdabfc0249ffc7fd57f5ff9e2224489fdb6dbffdffaafea7f9e2224489fdb6dbffdffaafea7f9e2224489fc9249ffdff807ea7f9e2224489fc0249ffc7f807e07f9e2224489fc0249ffc7f807e07f9e2224489fc0249ffc7f807e07f9e2224489fc0249ffc7f807e07f9e
  | 4, 6 => 0xbba45efb6d000dabd5007ffd51faaa45abfed249ffdff807ffff9e77776ddfc0b6dffe7f807e07fff77776dd900b6db7e55005607fff37266ddfc0a69ffe7f807e07fff6275489fc034dffc7f807e07f9e222effffc0249ffc7fd57f5ffff222efff9000009285555575d57f
  | 4, 7 => 0xe0fdd835c73cf3dcff999a6ff8a2ee5ebbff627fffc7f87fe1ffbe2ee5ebbdb603f93c5787d61d7be2ee1e3bff627fffc2f87ae1afa62aa4cabff625bffc7f87fe1ff9e0ee1e3bff603f4bc7f87fe187a60ee5e3bdb627f27c7f87861ffa6bba45effed249fffff807ffff9f
  | 4, 8 => 0xe2fdd8bfdf7dfffdffbbfeeff9ee2fdd8bfc73cfffcff99fe6ff9ee2fdd8bfc434dffc7f917e4ff9ee2fdd8b9c71c79ecdd99de6dd9ee2fdd8b9041049285511564d51ee2fdd83fc73cfffcbb99ba6bb8aa2acd8bfc72cbffcff99fe6ff9ee0fdd83fc71c75ccff99fe6998a
  | 4, 9 => 0x1f0667ce38e38e33776665977751f0667c820820822554445155751f0227ceb8e79e776ee66596ef51f0227ceb8e38e337fe665966750406610490e792547fe60007fe033264cdfc8e49fff7fe07f87fdf33264cdfc0a49ffe7fc07f07fdf2224489fc8649ffd7fe07f87f9e
  | 4, 10 => 0x37266ddfc0a69ffe7fc47f07fff2626699fd0e79ffc7fe67e07ffe2626699fc0a69ffc7fc47e07ffe2224489fd0659ffc7fe67e07f9e3f066fcef8e79ff77fe67d97ffd35066d46d8e79fd77fe67987ff91f0667ceb8e79e777fe66597ff51f0667cca0a69a767fc44517ff5
  | 4, 11 => 0x3f062fcff8e78ff37fe67f97e7d1f0227cff8e38eb37fe67f966751f0227cfe0820ca27fc47f144751f0227cf38e38e33776677966751f0227c920820822554457144751f0227cff8e38eb36ee66d966750800020ff84104817fe67f9000037266ddfd8e79fff7fe67f87fff
  | 4, 12 => 0x3f2227cfe0a69ffe6ec46d16ef53f2227cf38e38f3b666665966753f2227c92082092a444445144753f20000ff8e79fff2aa22882a801f0667cff8e79ef77fe67f97ff52a244a9ff8659ffd7fe67f97f9e2a244a9fe0249ffc7fc47f17f9e2a24489ff8659ffd7fa27e87f9e
  | 4, 13 => 0x3f266fdb68e60feb7d647f97d7f3f266fdf38e38f3b7766779777f3f266fd92082092a5544571557f3f2227cff8e79fff7fe67f96ef53f2667cff8e79fff7fe66d97ff53f24489ff8e79fff7fa27e87f9e3f262fcff8e79fff7ee67d97efd3f2227cff8e79fff6ee66d96ef5
  | 4, 14 => 0x3f266fdff8e38fbb7fe67f9777f3f266fdff8c30dab7fe67f9557f3f266fdff0e79ffe7fe67f17fff3f266fdfb8e79f7f7fe67797fff3f266fddb0e79b7e7fe65717fff3f266fdfe8e69fff7fe47f97fff3f266fdfe0a69ffe7fc47f17fff3f266fdf78e78ffb7f667f97f7f
  | 4, 15 => 0xf11e1c46c9fc0fc3fff879e7859401e400480fc92547ff80007fc03f266fdffbefbfffffeeffb7fff3f266fdff8e79fff7fe67f97fff3f266fdff8e79fff7fe67f97fff3f266fdff8e79fff7fe67f97fff3f266fdff8e79fff7fe67f97fff3f266fdff8e79fff7fe67f97fff
  | 5, 0 => 0xf11e1c4fc9fc0fc3fff87fe7859f11e1c4b49fc0fc3fd787fe78598008100fc9480481fff87fe0000623e489fc0fc9ffc7ff87e07fde222c489fc06c9ffc7ff87e07f9ef11e5c46c9fc9fd7fff879e7fd9f11e5c4249fc0fc3fd7879e7d59f11e1c46c9fc9fd7faf879e7ad9
  | 5, 1 => 0xf33e5cd90090092a5550574555ff334489fc9fc9fffffa87ea7f9ef33e1c4fc9fc9ffffaf879e7ad9f33e1c4b49fc0febf87879e7859f330000fc9fc9fffaaa828a2a80a22c589fc96c9ffdfff87fe7f9ea22c589fc0249ffc7fd07f47f9ea224489fc96c9ffdffa87ea7f9e
  | 5, 2 => 0xbf2e7fdff9ef9ffffffe7ff7fffaa2c5a9ff96d9ffdfffe7ff7f9e9f0a37cff9eb8eb3fffe7ff6675f51e7d46d9ff9fd7fffe79e7ff9f33e5cdfc9fc9ffffff87fe7fdff33e5cdfc9fc9ffffff87fe7fdff33e5cdfc0b49ffe7fd07f47fdff33e5cdb49fc0febfd787fe7d5f
  | 5, 3 => 0x4926db2542aaa8002a80401e800492fd22407fff8007840040aa10492eba2107fff800666033288cd49249292a7fff800001f00088004924920007fff800000000088000000000005555000000000000004924920002aaa8000000ff3e7fdff9ff9ffffffe7ff7fff
  | 5, 4 => 0x4451e10492fff2542faf8002fa0445ba10492fff2542aff8002ae044511ef492fff2542aaad75aa9f4457610492fff2542aaa8007fe044510006dbfff6d5aaaaa8a2a804451000492fff2542aaa8002a80445100000092400000000000000000cc004926db2547fff8007f80
  | 5, 5 => 0x445ba10492fff2547fff8006ee04459800492fff2547fff8002a804457610492fff2547fee8007fe04455400492fff2547faa8007f80445f210492fff2547efe8007ee0445f000492fff2547afa8007ac04453210492fff2546eee8006ee04453210492fff2546eee8006ee0
  | 5, 6 => 0x445fe10492fff2547fff8007fe0445fe10492fff2547fff8007fe0445fe10492db60007fff8005560445fe10480b6d2547fd50007fe0445fe10000fe42407d7d0007d60445fe10410f3c21077770007760445fe10249924481d55528a5560445fe1000092400055550005560
  | 5, 7 => 0x445fe106dbfff6d5ffffa8a7fe0445fe10492fff2547fff8007fe0445fe10492fff2547fff8007fe0445fe10492fff2547fff8007fe0445fe10492fff2547fff8007fe0445fe10492fff2547fff8007fe0445fe10492fff2547fff8007fe0445fe10492fff2547fff8007fe0
  | 5, 8 => 0xdddff764bffff257ffff81fffe1dddbb764bfdb6003ffff81f8061777fedd492fffb7e7fff8007fff445ffff492fff2547fffd75ffff445ff32492fff2547fffd75ffe0445fe99492fff2547fffd607ffe445ffd4492fff2547fffd147ff9445ff93492fff2547fff924ffea
  | 5, 9 => 0xe4fff935d7fff3dcffff9a6ffeae4fff931c79e71ccdddd9a6ddeae4fdd835d7fff3dcbbbb9a6bb8ae0fdd835d75d71ccffff9a6998a4effe3bdb6fff27c7fff861ffe64effe3bdb693f03c57d7861d7e64ef1e3bdb6fff27c2faf861afa60ee9e3bdb64bf03c7fff86187a6
  | 5, 10 => 0x1f0aa7c820820822555545144751f0227cebaebae336eeee5966750808820eba4924017fffe590000465fe18e92fffe747fffe407ff4465fe18c92fffa747fffc407ff4555fe5469afffe577fffe187ff1555fe54492fffa567fffc107ff1445fe1069afff6557fffe187fe0
  | 5, 11 => 0x5f5327c820924822444445144755f51000ebafffe772aaaa082a804c5fe30ebafff6557fffe597fe04c5fe30cb2fff2547fffc517fe01f0ee7cebaefbe777fffe597ff51f0aa7cebaebae337fffe5966751f0aa7ccb2cb28227fffc5144751f0aa7ce38e38e3377776596675
  | 5, 12 => 0x5f5fe7ce38f3ce33777765977755f5fe7c820924822555545155755f5ba7cebafffe777fffe596ef55f5fe10ebafffe777fffa087fe05f5767cebafffe777feee597ff55f5327cebafffe776eeee596ef55f5327ccb2fffa766eeec516ef55f5327ce38f3ce3366666596675
  | 5, 13 => 0x950ab54249ea0e83fd7d79e647195022546dbebae93eeeee9a667180089006db492481fffff9e0000645fe906d2ffffd47ffff807ff8645fe90492fffb547fffd007ff8445fe106d2fff6d47ffff807fe05f5fe7cebafffe777fffe597ff55f5fe7ccb2fffa767fffc517ff5
  | 5, 14 => 0xf11edc46dbfdbfd7fffff9e7fd9b50efd46dbefbfd7fffff9e7ff9f51ebd46dbffafd3fffff9e7e79f11e9c46dbfd2fc3fffff9e7859f11e9c4249fc0fc3fd7d79e7859f11e1c46dbfd2fc3fafaf9e7859950ab546dbebae93fffff9e6671950ab546dbcb2c83fffff9e4471
  | 5, 15 => 0xd55ff546dbfffed7fffff9e7ff1d5532546dbfffed7eeeee9a6ef1d5532546dbfffed7eeeee9a6ef1c45ff106dbfff6d5fffff9e7fe0c45ff106dbfff6d5fffff9e7fe0c45ff10492fff2547fffd147fe0c45fe106dbfff6d5ffffa8a7fe0c4510006dbfff6d5aaaaa8a2a80
  | 6, 0 => 0xf55f5c46dbffffd7fffaf9e7fd9f55f3d46dbffffd7fefef9e7ef9f55f1c46dbffffd7fafaf9e7ad9f55f1c4249fe4fc3f87879e7859f5532546dbffffd7eeeee9a6ef1f5532546dbffffd7eeeee9a6ef1f5510006dbffffd7aaaaa8a2a80d55ff546dbfffed7fffff9e7ff1
  | 6, 1 => 0xf55ffd4492fffb567fffd147ff9f55ffd46c9fedfd7fffd79e7ff9f55ffd4659ffcfd3ff7f79e7f79f55ffd4249fe4fc3fd7d79e7d79f55ffd400092490255555145579f55f9c46dbffffd7fffff9e7ad9f55fe546dbffffd7ffffe9a7ff1f55fe106dbffffd7ffffa8a7fe0
  | 6, 2 => 0xf55ffd46dbffffd7fffff9e7ff9f55ffd46dbffffd7fffff9e7ff9f55ffd46dbffffd7fffff9e7ff9f55ffd46dbffffd7fffff9e7ff9f55ffd46dbffffd7fffff9e7ff9f55ffd46dbff6fc3fffff9e7d79f55ffd46dbdb6d83fffff9e5579f55ffd46dbdb6d83fffff9e5579
  | 6, 3 => 0x222cc89fc0249ffc7fd57e07f9e2224489fd26dbffc7faafe07f9e0008800fd24924807ffffe00000ff5fffcefbfffff7fffffdf7ffdff51000efbfffff7aaaaa8a2a809f0ab7cefbebaeb3fffffdf6675f55ffd46dbffffd7fffff9e7ff9f55ffd46dbffffd7fffff9e7ff9
  | 6, 4 => 0x667fe10fd2fffffc7fffa807fe0667fe10d92fffb7c7fff8007fe06675489fd2fffffc7faafe07f9e6675489fc0b6dffc7f807e07f9e6671000fd2fffffc2aaaa802a80445fe10fd2fff6d47ffffe07fe0445fe10d92fff2547fffd607fe0222cc89fd26dbffc7ffffe07f9e
  | 6, 5 => 0x7f7327cffaffffff6eeeed96ef53f2eefdffaefbfff7fffff97fff2a2cca9ffa6dbffd7fffff97f9e1f0aa7cffaebaeb37fffff96675667fe99fd2fffffc7ffffe07ffe667fe99d92fffb7c7fffd607ffe667fe99fc0b6dffc7fd57e07ffe667fe999009249285555560557e
  | 6, 6 => 0x888000092400000000000000000f77ffddfdbffffffffffffe7ffff77ffddfdbffffffffffffe7ffff77ffddb49fe4febfd7d7fe7d7ff771000fdbffffffaaaaa8a2a80a22cd89fdb6dbffdffffffe7f9e7f7fefdffaffffff7fffff97fff7f776fdffaffffff7feeff97fff
  | 6, 7 => 0x8888922924000000555557580008888800fff492481ffffa8a00008880000fff492481ffaafea00008888100fff492481fafaf9e00008880020fff492481eeeeedb00008888922fff492481aaffa9f800088866ddfff492481aaaaa8a557f8880000fff492481aaaaa8a0000
  | 6, 8 => 0x8888922fff492481fffffff80008888922fff492481fffffff80008888922fff492481fffffff80008888922db64920007fffd7580008888922fe40004807fd57f580008888922b6d480481fd7d7ff80008888922f3c410401777777d800088889229242492545555575aa80
  | 6, 9 => 0x888efff9240000005555575d57f888cdabfff492481fffffffd51e8888922fff6db6d5fffffffaa808888922fff492481fffffff80008888922fff492481fffffff80008888922fff492481fffffff80008888922fff492481fffffff80008888922fff492481fffffff8000
  | 6, 10 => 0xdddbb76fffdb6483fffffff8061dddbb7693fdb6003d57fd7f8061dddbb76fffdb6483aaffa9f80619d8ab76fffcb2483fffffff8061c8d9922fff596481fffffff8000bba89effff492dabfffffff801fbba89efb6d000dabd5557ff801f888effffff492481fffffffd57f
  | 6, 11 => 0x8ee9f3bfff4b64a9fffffff85268ee9f3bdb603f03c57d7d7587a68ee9922fff4bf4bdfffffff82808ee1e3bfff4bf4bdafafaeb87a68ee1000fff4bf4bdaaaaa8a02808cc9f32fff4bf495fffffff87a08aa8d2bfff49b4bdfffffff878688e9d23fff49748dfffffff8182
  | 6, 12 => 0xe8fdda39e71c71ccdddddf7998ae8fdda39241041085555575910ae8f9922fff5d75cdfffffff8880e8fdd83fff5d75cdbbbbbae998ae8f1000fff5d75cdaaaaa8a0880c8ddd22fff5d74c5fffffff99808eefffffff4bf4bdfffffffd7ff8ee9f3bfff4bf4bdfffffff87a6
  | 6, 13 => 0x8a8892afff69aeb1fffffffe6148a8892afff492ca1fffffffc4148888922fff69a691fffffffe600998a966fffe92e83fffffffe051998a966fffc92c83fffffffc051e8fdda3fff7df7ddfffffffbb8ae8fdda3fff5d75cdfffffff998ae8fdda3fff596589fffffff910a
  | 6, 14 => 0x9f8227cfffcb2ca3eeeeedb44759f8227cf3ce38e33666665966759f8227c924820822444445144759f80000fffebaeb3aaaaa8a22009d8ab76fffebae93fffffffe6719d8ab76fffcb2c83fffffffc4718c8ab32fffeba691fffffffe6608c8ab32fffcb2481fffffffc460
  | 6, 15 => 0x9f8ab7eb6dea0ea3fd7d7ffe4759f8ab7ef3ce38e33777777de6759f8ab7e9248208225555575c4759f88922fffebaeb3fffffffa2009f8aa7cfffebaeb3ffffedb66759f8227cfffebaeb3ffeeffb66759f8a37cfffebaeb3fefefdf66759f8227cfffebaeb3eeeeedb6675
  | 7, 0 => 0x9f8ab7efffebaeb3fffffffe6759f8ab7efffeb2ea3fffffffe4759f8ab7efffcb2ca3fffffffc4759f8ab7efbeebae337ffff7de6759f8ab7edb6ebaa327fffd75e6759f8ab7effce38eb37ff77fde6759f8ab7efe4a28eb27fd57f5e6759f8ab7ef7deb8eb3ff7f7ffe675
  | 7, 1 => 0xa88c9a2fff492d81fffffffd018888c922fff6d26c1ffffffff8009f8ab7efffefbef7fffffffeef59f8ab7efffebaeb3fffffffe6759f8ab7efffebaeb3fffffffe6759f8ab7efffebaeb3fffffffe6759f8ab7efffebaeb3fffffffe6759f8ab7efffebaeb3fffffffe675
  | 7, 2 => 0xf99e9e6b6dfc0fc3fd7d7fff859f99e9e69249009025555575d059f998922ffffd2fc3fffffffa800f99e1c4ffffd2fc3fafaf9e7859f99e1c4b6dfc0fc3f87879e7859f990000ffffd2fc3aaaaa8a2800c89e922ffffd26c1ffffffff840a88c9a2fff6d2fc1ffffffff818
  | 7, 3 => 0x888cd22fff492481fffffffd5008888922fff6db6d5fffffffaa808880000fff6db6d5aaaaa8a2a80ff9ebfefffffaff3ffffffffe7dbf8ebfefffefaff3ffffffffe7df99e9e6ffffd2fc3ffffffff859f99e9e6fffd92d83fffffffd059f99e9e6ffffd2fc3ffffffff859
  | 7, 4 => 0xaaa8922fff492da9fffffff8000aaacc89fff6dbffdfffffea7f9eaaac589fff6dbffdfffaffe7f9eaaa44a9fff6dbffdffeeffb7f9eaaa4489fff6dbffdffaafea7f9eaaa4489fe4249ffc7f807e07f9eaaa0000fff6dbffdaaaaa8a2a80888cd22fff6db6d5fffffffff80
  | 7, 5 => 0xaaacdabff66dbffc7fffff5ff9eaaacdabdb66dbb7c7fffd75ff9eaaacdabdb66dbb7c7fffd75ff9eaaacdabfed6c9ffdfffd7ffff9eaaacdabffc659ffd7ff77fdff9eaaacdabfe4249ffc7fd57f5ff9eaaacdab9240009285555575d51eaaa8922fff6dbffdfffffffaa80
  | 7, 6 => 0xaeedfbbfff6ffffdfffffffffbeaaacdabfff6dbffdfffffffff9eaaacdabfff6dbffdfffffffff9eaaacdabfff6dbffdfffffffff9eaaacdabfff6dbffdfffffffff9eaaacdabfff6dbffdfffffffff9eaaacdabfff6dbffdfffffffff9eaaacdabfff492da9fffffffd51e
  | 7, 7 => 0xbfaeffffe4a69ffe7fd57f5ffffbfaeffff3ce38f3b777777df77fbfaefff92482092a5555575d57fbfaab7efffefbffffffffffeef5bfa66fdfffefbfffffeeffb7fffbfa227cfffefbfffeeeeedb6ef59f8ef7efffefbef7ffffffffff5eafddabfff7dfffdfffffffff9e
  | 7, 8 => 0xfbbedefffffdbffffffffffffdffbbedefb6dfc0febfd7d7fffd5fbfaeffffffefbffffffffffffffbfaeffffffefbffffffffffffffbfaeffffffefbffffffffffffffbfaeffffffebafbbffffffff77fbfaeffffffcb2dabfffffffd57fbfaefffffce79fff7ff77fdffff
  | 7, 9 => 0xccdff32db6fff2547fffd75ffe0ccdff329249240005555575d560ccd9922ffffff6d5fffffffaa80ccd9922fffdb6481fffffff8000ccdfe10ffffff6d5ffffa8a7fe0ccdfe10db6fff2547fff8007fe0ccd1000ffffff6d5aaaaa8a2a80ccd1000ffffff6d5aaaaa8a2a80
  | 7, 10 => 0xdfd327cffffffef7eeeeedb6ef5dfd327cffffffef7eeeeedb6ef5dfd327c92492482244444514475dfd1000ffffffef7aaaaa8a2a80ccdff32ffffff6d5fffffffffe0ccdff32ffffff6d5fffffffffe0ccdff32fffdb6481fffffffd560ccdff32ffffff6d5fffffffffe0
  | 7, 11 => 0xfddfff6fffffffd7ffffffffff9fddfff6fffffffd7ffffffffff9fddfff6b6dfe4fc3fd7d7fffd79fdd1000fffffffd7aaaaa8a2a80dfdff7effffffef7ffffffffff5dfdff7efffdb6ca3fffffffd575dfdbb7effffffef7fffffffeef5dfdbb7efffdb6ca3fffffffc475
  | 7, 12 => 0xfff100092492492a00000000000fff100092492492a00000000000eefffbbffffffffdffffffffffeeefffbbffffffffdffffffffffeeefffbbdb6fffb7c7fffd75fffeeefffbb9249249285555575d57eeefddabffffffffdfffffffff9eeef1000ffffffffdaaaaa8a2a80
  | 7, 13 => 0xfff1000fffffffffaaaaa8a2a80fff1000fffdb6dabaaaaa8a0000fff1000fffffffffaaaaa8a2a80fff1000db6fffb7e2aaa8002a80fff1000fe4b6dffe2a802802a80fff1000b6dfe4feba82828a2800fff1000f3cf3cf3b22222082200fff10009e79e79ee88888820880
  | 7, 14 => 0xfff11effffffffffaaaafffaa9ffff11effffffffffaaaafffaa9ffff102bfffffffffaaaaaebaa86fff76ddfffffffffaaaaa8a7ffffff10cdfffffffffaaaaa8a2a9ffff1000fffffffffaaaaa8a2a80fff1000fffffffffaaaaa8a2a80fff1000fffffffffaaaaa8a2a80
  | 7, 15 => 0xfff1008fffffffffeeaaeca6e94fff1008fffffffffeeaaeca6e94fff3044fffffffffeaeae9a6ad1fff3044fffffffffeaeae9a6ad1fffdd83fffffffffbbbbbaebb8afffdd839e79e79ee99999a6998afff1e3bfffffffffafafaebafa6fffbb76fffffffffaaffa9faae1
  | 8, 0 => 0xfff327cfffffffffeeeeedb6ef5fff327cfffdb6dabeeeeedb4475fff327cf3cf3cf3b66666596675fff327c92492492a44444514475fff1020fffffffffeeeeedb2a80fff1020fffffffffeeeeedb2a80fff3210fffffffffeeeea8a6ee0fff3210fffffffffeeeea8a6ee0
  | 8, 1 => 0xffff1c4b6dfe4febf87879e7859ffff1c492492492a50505145059fff9100ffffffffffafaf9e2a80fff9100ffffffffffafaf9e2a80ffff000ffffffffffafaa8a7ac0fff5080ffffffffffaaaf8a7a98fff5080ffffffffffaaaf8a7a98fff327cfffffffffeeeeedb6ef5
  | 8, 2 => 0xfff548992492492a5500560551efff1000fffffffffffaafea2a80fff1000fffffffffffaafea2a80fff5400fffffffffffaaa8a7f80fff5400fffffffffffaaa8a7f80ffff3fcffffffffffefefdf7efdffff1c4ffffffffffafaf9e7ad9ffff1c4ffffffffffafaf9e7ad9
  | 8, 3 => 0xfff9800fffffffffffffa8a2a80fff9800fffffffffffffa8a2a80ffff5cdffffffffffffaffe7fdffff76fdfffffffffffeeffb7ffffff76fdfffffffffffeeffb7ffffff5489fffffffffffaafea7f9efff5489fffffffffffaafea7f9efff5489fe4b6dffe7f807e07f9e
  | 8, 4 => 0xfff992292492492a55555758000ffffe99ffffffffffffffea7ffefffffd4ffffffffffffff9e7ff9ffffe7cfffffffffffffedb7ff5ffffe10fffffffffffffa8a7fe0ffffe10fffffffffffffa8a7fe0ffffe10db6fffb7e7fff8007fe0ffffe1092492492a55550005560
  | 8, 5 => 0xfffddabffffffffffffffffff9effff9e6fffffffffffffffffad9fffbb7effffffffffffffffeef5fffbb7effffffffffffffffeef5fffbb7efffdb6dabfffffffc475fff9922ffffffffffffffffaa80fff9922ffffffffffffffffaa80fff9922fffdb6dabfffffff8000
  | 8, 6 => 0xfffffffb6d924dabd5557ffd57ffffffff924b6db7e5555575fffffffffff92492492a5555575d57ffffffff92492492a5555575d57ffffffff92492492a5555575d57ffffff32ffffffffffffffffffe0ffffffffffffffffffffffffffffffddabffffffffffffffffff9e
  | 8, 7 => 0xfffffff9e79e79eedddddf7ddfffffffff9e79a69aadddddf7d57fffffffffff93fdbfd7d7fffd7fffffffffdb693f93e57d7d75d7fffffffff93fdb692bd57fd7fd57ffffffff93fdb692bd57fd7fd57ffffffff93fdb692bd57fd7fd57ffffffff9279a692ad55dd77d57f
  | 8, 8 => 0xffffffff3cd34d2b777777dd57ffffffffd34f3cb3a7777575f77fffffffff24b2cf3a7755775f77ffffffffb2cf24f2b757577df57ffffffffdf79ff9fedfdfdf7dffffffffff9ffdf79efddffdffddfffffffffbef9e7defddddfffddfffffffff9e79e79eedddddf7ddff
  | 8, 9 => 0xfffffffb6dfe4febfd7d7fffd7ffffffffb6dda4dabfd7d7ffd57ffffffffb6dda4dabfd7d7ffd57ffffffff924fe4b6a7d7d575fd7ffffffffb64b64fea7d557f5fd7fffffffff3cf3cf3b777777df77fffffffff3cf3cf3b777777df77fffffffff3cf3cf3b777777df77f
  | 8, 10 => 0xffffffffe4b6dffe7fd57f5ffffffffffffe4b6dffe7fd57f5ffffffffffffe4924daa7fd57f5d57ffffffffda4b6db7e7fd5575fffffffffffda4b6db7e7fd5575ffffffffffff7dffcffbff7f7ffff7ffffffffb6dfe4febfd7d7fffd7ffffffffb6dfe4febfd7d7fffd7f
  | 8, 11 => 0xfffffffdb6fffb7e7fffd75fffffffffffdb6fffb7e7fffd75fffffffffffdb6fffb7e7fffd75fffffffffffdb6fffb7e7fffd75fffffffffffdb6db692a7fffd75d57ffffffffdb6db692a7fffd75d57fffffffffedfedffffffd7fffffffffffffffcf7dfff7ff77fdffff
  | 8, 12 => 0xfffffffffffffffffffffffffffffffffffffff6febffffffffd7ffffffffffffbefbbffffffff77fffffffffffdb6dabfffffffd57fffffffffffdb6dabfffffffd57ffffffffff6fffffe7fffff5fffffffffffffffffffffffffffffffffffffffbeffff7f7ffff7dffff
  | 8, 13 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1136 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_0 : ∀ i, 0 ≤ i → i < 24 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_24 : ∀ i, 24 ≤ i → i < 48 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_48 : ∀ i, 48 ≤ i → i < 72 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_72 : ∀ i, 72 ≤ i → i < 96 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_96 : ∀ i, 96 ≤ i → i < 120 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_120 : ∀ i, 120 ≤ i → i < 144 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_144 : ∀ i, 144 ≤ i → i < 168 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_168 : ∀ i, 168 ≤ i → i < 192 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_192 : ∀ i, 192 ≤ i → i < 216 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_216 : ∀ i, 216 ≤ i → i < 240 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_240 : ∀ i, 240 ≤ i → i < 264 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_264 : ∀ i, 264 ≤ i → i < 288 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_288 : ∀ i, 288 ≤ i → i < 312 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_312 : ∀ i, 312 ≤ i → i < 336 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_336 : ∀ i, 336 ≤ i → i < 360 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_360 : ∀ i, 360 ≤ i → i < 384 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_384 : ∀ i, 384 ≤ i → i < 408 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_408 : ∀ i, 408 ≤ i → i < 432 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_432 : ∀ i, 432 ≤ i → i < 456 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_456 : ∀ i, 456 ≤ i → i < 480 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_480 : ∀ i, 480 ≤ i → i < 504 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_504 : ∀ i, 504 ≤ i → i < 528 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_528 : ∀ i, 528 ≤ i → i < 552 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_552 : ∀ i, 552 ≤ i → i < 576 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 600 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_600 : ∀ i, 600 ≤ i → i < 624 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 648 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_648 : ∀ i, 648 ≤ i → i < 672 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_672 : ∀ i, 672 ≤ i → i < 696 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_696 : ∀ i, 696 ≤ i → i < 720 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_720 : ∀ i, 720 ≤ i → i < 744 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_744 : ∀ i, 744 ≤ i → i < 768 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_768 : ∀ i, 768 ≤ i → i < 792 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_792 : ∀ i, 792 ≤ i → i < 816 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_816 : ∀ i, 816 ≤ i → i < 840 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_840 : ∀ i, 840 ≤ i → i < 864 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_864 : ∀ i, 864 ≤ i → i < 888 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_888 : ∀ i, 888 ≤ i → i < 912 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_912 : ∀ i, 912 ≤ i → i < 936 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_936 : ∀ i, 936 ≤ i → i < 960 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_960 : ∀ i, 960 ≤ i → i < 984 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_984 : ∀ i, 984 ≤ i → i < 1008 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1008 : ∀ i, 1008 ≤ i → i < 1032 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1032 : ∀ i, 1032 ≤ i → i < 1056 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 1032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1056 : ∀ i, 1056 ≤ i → i < 1080 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1080 : ∀ i, 1080 ≤ i → i < 1104 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 1080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1104 : ∀ i, 1104 ≤ i → i < 1128 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1128 : ∀ i, 1128 ≤ i → i < 1136 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 8 1128 = true)
private theorem wjoin_0_48 : ∀ i, 0 ≤ i → i < 48 → wireDOK i = true := range_split wcheck_0 wcheck_24
private theorem wjoin_48_96 : ∀ i, 48 ≤ i → i < 96 → wireDOK i = true := range_split wcheck_48 wcheck_72
private theorem wjoin_96_144 : ∀ i, 96 ≤ i → i < 144 → wireDOK i = true := range_split wcheck_96 wcheck_120
private theorem wjoin_144_192 : ∀ i, 144 ≤ i → i < 192 → wireDOK i = true := range_split wcheck_144 wcheck_168
private theorem wjoin_192_240 : ∀ i, 192 ≤ i → i < 240 → wireDOK i = true := range_split wcheck_192 wcheck_216
private theorem wjoin_240_288 : ∀ i, 240 ≤ i → i < 288 → wireDOK i = true := range_split wcheck_240 wcheck_264
private theorem wjoin_288_336 : ∀ i, 288 ≤ i → i < 336 → wireDOK i = true := range_split wcheck_288 wcheck_312
private theorem wjoin_336_384 : ∀ i, 336 ≤ i → i < 384 → wireDOK i = true := range_split wcheck_336 wcheck_360
private theorem wjoin_384_432 : ∀ i, 384 ≤ i → i < 432 → wireDOK i = true := range_split wcheck_384 wcheck_408
private theorem wjoin_432_480 : ∀ i, 432 ≤ i → i < 480 → wireDOK i = true := range_split wcheck_432 wcheck_456
private theorem wjoin_480_528 : ∀ i, 480 ≤ i → i < 528 → wireDOK i = true := range_split wcheck_480 wcheck_504
private theorem wjoin_528_576 : ∀ i, 528 ≤ i → i < 576 → wireDOK i = true := range_split wcheck_528 wcheck_552
private theorem wjoin_576_624 : ∀ i, 576 ≤ i → i < 624 → wireDOK i = true := range_split wcheck_576 wcheck_600
private theorem wjoin_624_672 : ∀ i, 624 ≤ i → i < 672 → wireDOK i = true := range_split wcheck_624 wcheck_648
private theorem wjoin_672_720 : ∀ i, 672 ≤ i → i < 720 → wireDOK i = true := range_split wcheck_672 wcheck_696
private theorem wjoin_720_768 : ∀ i, 720 ≤ i → i < 768 → wireDOK i = true := range_split wcheck_720 wcheck_744
private theorem wjoin_768_816 : ∀ i, 768 ≤ i → i < 816 → wireDOK i = true := range_split wcheck_768 wcheck_792
private theorem wjoin_816_864 : ∀ i, 816 ≤ i → i < 864 → wireDOK i = true := range_split wcheck_816 wcheck_840
private theorem wjoin_864_912 : ∀ i, 864 ≤ i → i < 912 → wireDOK i = true := range_split wcheck_864 wcheck_888
private theorem wjoin_912_960 : ∀ i, 912 ≤ i → i < 960 → wireDOK i = true := range_split wcheck_912 wcheck_936
private theorem wjoin_960_1008 : ∀ i, 960 ≤ i → i < 1008 → wireDOK i = true := range_split wcheck_960 wcheck_984
private theorem wjoin_1008_1056 : ∀ i, 1008 ≤ i → i < 1056 → wireDOK i = true := range_split wcheck_1008 wcheck_1032
private theorem wjoin_1056_1104 : ∀ i, 1056 ≤ i → i < 1104 → wireDOK i = true := range_split wcheck_1056 wcheck_1080
private theorem wjoin_1104_1136 : ∀ i, 1104 ≤ i → i < 1136 → wireDOK i = true := range_split wcheck_1104 wcheck_1128
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_768_864 : ∀ i, 768 ≤ i → i < 864 → wireDOK i = true := range_split wjoin_768_816 wjoin_816_864
private theorem wjoin_864_960 : ∀ i, 864 ≤ i → i < 960 → wireDOK i = true := range_split wjoin_864_912 wjoin_912_960
private theorem wjoin_960_1056 : ∀ i, 960 ≤ i → i < 1056 → wireDOK i = true := range_split wjoin_960_1008 wjoin_1008_1056
private theorem wjoin_1056_1136 : ∀ i, 1056 ≤ i → i < 1136 → wireDOK i = true := range_split wjoin_1056_1104 wjoin_1104_1136
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_768_960 : ∀ i, 768 ≤ i → i < 960 → wireDOK i = true := range_split wjoin_768_864 wjoin_864_960
private theorem wjoin_960_1136 : ∀ i, 960 ≤ i → i < 1136 → wireDOK i = true := range_split wjoin_960_1056 wjoin_1056_1136
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_768_1136 : ∀ i, 768 ≤ i → i < 1136 → wireDOK i = true := range_split wjoin_768_960 wjoin_960_1136
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_1136 : ∀ i, 0 ≤ i → i < 1136 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_1136
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1136 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_1136 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1136 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 11 0) :: stateWiresD n (ids >>> 11)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 11 0) :: stateWiresS n (ids >>> 11)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 1 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 9 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := z4_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c0 : span (Z 5) 32 0 = true := by decide +kernel
private theorem z5_b0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok z5_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c1 : span (Z 5) 16 32 = true := by decide +kernel
private theorem z5_b1 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok z5_c1
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 48 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5 : ∀ i, 0 ≤ i → i < 48 → Z 5 i = true := z5_m0_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c0 : span (Z 6) 32 0 = true := by decide +kernel
private theorem z6_b0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok z6_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c1 : span (Z 6) 32 32 = true := by decide +kernel
private theorem z6_b1 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok z6_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c2 : span (Z 6) 32 64 = true := by decide +kernel
private theorem z6_b2 : ∀ i, 64 ≤ i → i < 96 → Z 6 i = true := span_ok z6_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c3 : span (Z 6) 32 96 = true := by decide +kernel
private theorem z6_b3 : ∀ i, 96 ≤ i → i < 128 → Z 6 i = true := span_ok z6_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c4 : span (Z 6) 32 128 = true := by decide +kernel
private theorem z6_b4 : ∀ i, 128 ≤ i → i < 160 → Z 6 i = true := span_ok z6_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c5 : span (Z 6) 32 160 = true := by decide +kernel
private theorem z6_b5 : ∀ i, 160 ≤ i → i < 192 → Z 6 i = true := span_ok z6_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c6 : span (Z 6) 32 192 = true := by decide +kernel
private theorem z6_b6 : ∀ i, 192 ≤ i → i < 224 → Z 6 i = true := span_ok z6_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c7 : span (Z 6) 32 224 = true := by decide +kernel
private theorem z6_b7 : ∀ i, 224 ≤ i → i < 256 → Z 6 i = true := span_ok z6_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c8 : span (Z 6) 32 256 = true := by decide +kernel
private theorem z6_b8 : ∀ i, 256 ≤ i → i < 288 → Z 6 i = true := span_ok z6_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c9 : span (Z 6) 32 288 = true := by decide +kernel
private theorem z6_b9 : ∀ i, 288 ≤ i → i < 320 → Z 6 i = true := span_ok z6_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c10 : span (Z 6) 32 320 = true := by decide +kernel
private theorem z6_b10 : ∀ i, 320 ≤ i → i < 352 → Z 6 i = true := span_ok z6_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c11 : span (Z 6) 32 352 = true := by decide +kernel
private theorem z6_b11 : ∀ i, 352 ≤ i → i < 384 → Z 6 i = true := span_ok z6_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c12 : span (Z 6) 30 384 = true := by decide +kernel
private theorem z6_b12 : ∀ i, 384 ≤ i → i < 414 → Z 6 i = true := span_ok z6_c12
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := range_split z6_b8 z6_b9
private theorem z6_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 6 i = true := range_split z6_b10 z6_b11
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 414 → Z 6 i = true := range_split z6_m1_2 z6_b12
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 414 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6 : ∀ i, 0 ≤ i → i < 414 → Z 6 i = true := z6_m3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 32 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok z7_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c2 : span (Z 7) 32 64 = true := by decide +kernel
private theorem z7_b2 : ∀ i, 64 ≤ i → i < 96 → Z 7 i = true := span_ok z7_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c3 : span (Z 7) 32 96 = true := by decide +kernel
private theorem z7_b3 : ∀ i, 96 ≤ i → i < 128 → Z 7 i = true := span_ok z7_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c4 : span (Z 7) 32 128 = true := by decide +kernel
private theorem z7_b4 : ∀ i, 128 ≤ i → i < 160 → Z 7 i = true := span_ok z7_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c5 : span (Z 7) 32 160 = true := by decide +kernel
private theorem z7_b5 : ∀ i, 160 ≤ i → i < 192 → Z 7 i = true := span_ok z7_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c6 : span (Z 7) 32 192 = true := by decide +kernel
private theorem z7_b6 : ∀ i, 192 ≤ i → i < 224 → Z 7 i = true := span_ok z7_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c7 : span (Z 7) 32 224 = true := by decide +kernel
private theorem z7_b7 : ∀ i, 224 ≤ i → i < 256 → Z 7 i = true := span_ok z7_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c8 : span (Z 7) 32 256 = true := by decide +kernel
private theorem z7_b8 : ∀ i, 256 ≤ i → i < 288 → Z 7 i = true := span_ok z7_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c9 : span (Z 7) 32 288 = true := by decide +kernel
private theorem z7_b9 : ∀ i, 288 ≤ i → i < 320 → Z 7 i = true := span_ok z7_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c10 : span (Z 7) 32 320 = true := by decide +kernel
private theorem z7_b10 : ∀ i, 320 ≤ i → i < 352 → Z 7 i = true := span_ok z7_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c11 : span (Z 7) 32 352 = true := by decide +kernel
private theorem z7_b11 : ∀ i, 352 ≤ i → i < 384 → Z 7 i = true := span_ok z7_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c12 : span (Z 7) 32 384 = true := by decide +kernel
private theorem z7_b12 : ∀ i, 384 ≤ i → i < 416 → Z 7 i = true := span_ok z7_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c13 : span (Z 7) 32 416 = true := by decide +kernel
private theorem z7_b13 : ∀ i, 416 ≤ i → i < 448 → Z 7 i = true := span_ok z7_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c14 : span (Z 7) 32 448 = true := by decide +kernel
private theorem z7_b14 : ∀ i, 448 ≤ i → i < 480 → Z 7 i = true := span_ok z7_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c15 : span (Z 7) 32 480 = true := by decide +kernel
private theorem z7_b15 : ∀ i, 480 ≤ i → i < 512 → Z 7 i = true := span_ok z7_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c16 : span (Z 7) 32 512 = true := by decide +kernel
private theorem z7_b16 : ∀ i, 512 ≤ i → i < 544 → Z 7 i = true := span_ok z7_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c17 : span (Z 7) 32 544 = true := by decide +kernel
private theorem z7_b17 : ∀ i, 544 ≤ i → i < 576 → Z 7 i = true := span_ok z7_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c18 : span (Z 7) 32 576 = true := by decide +kernel
private theorem z7_b18 : ∀ i, 576 ≤ i → i < 608 → Z 7 i = true := span_ok z7_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c19 : span (Z 7) 32 608 = true := by decide +kernel
private theorem z7_b19 : ∀ i, 608 ≤ i → i < 640 → Z 7 i = true := span_ok z7_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c20 : span (Z 7) 32 640 = true := by decide +kernel
private theorem z7_b20 : ∀ i, 640 ≤ i → i < 672 → Z 7 i = true := span_ok z7_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c21 : span (Z 7) 32 672 = true := by decide +kernel
private theorem z7_b21 : ∀ i, 672 ≤ i → i < 704 → Z 7 i = true := span_ok z7_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c22 : span (Z 7) 32 704 = true := by decide +kernel
private theorem z7_b22 : ∀ i, 704 ≤ i → i < 736 → Z 7 i = true := span_ok z7_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c23 : span (Z 7) 32 736 = true := by decide +kernel
private theorem z7_b23 : ∀ i, 736 ≤ i → i < 768 → Z 7 i = true := span_ok z7_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c24 : span (Z 7) 32 768 = true := by decide +kernel
private theorem z7_b24 : ∀ i, 768 ≤ i → i < 800 → Z 7 i = true := span_ok z7_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c25 : span (Z 7) 32 800 = true := by decide +kernel
private theorem z7_b25 : ∀ i, 800 ≤ i → i < 832 → Z 7 i = true := span_ok z7_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c26 : span (Z 7) 32 832 = true := by decide +kernel
private theorem z7_b26 : ∀ i, 832 ≤ i → i < 864 → Z 7 i = true := span_ok z7_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c27 : span (Z 7) 32 864 = true := by decide +kernel
private theorem z7_b27 : ∀ i, 864 ≤ i → i < 896 → Z 7 i = true := span_ok z7_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c28 : span (Z 7) 32 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 928 → Z 7 i = true := span_ok z7_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c29 : span (Z 7) 32 928 = true := by decide +kernel
private theorem z7_b29 : ∀ i, 928 ≤ i → i < 960 → Z 7 i = true := span_ok z7_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c30 : span (Z 7) 32 960 = true := by decide +kernel
private theorem z7_b30 : ∀ i, 960 ≤ i → i < 992 → Z 7 i = true := span_ok z7_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c31 : span (Z 7) 32 992 = true := by decide +kernel
private theorem z7_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 7 i = true := span_ok z7_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c32 : span (Z 7) 32 1024 = true := by decide +kernel
private theorem z7_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 7 i = true := span_ok z7_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c33 : span (Z 7) 32 1056 = true := by decide +kernel
private theorem z7_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 7 i = true := span_ok z7_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c34 : span (Z 7) 32 1088 = true := by decide +kernel
private theorem z7_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 7 i = true := span_ok z7_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c35 : span (Z 7) 32 1120 = true := by decide +kernel
private theorem z7_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 7 i = true := span_ok z7_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c36 : span (Z 7) 32 1152 = true := by decide +kernel
private theorem z7_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 7 i = true := span_ok z7_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c37 : span (Z 7) 32 1184 = true := by decide +kernel
private theorem z7_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 7 i = true := span_ok z7_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c38 : span (Z 7) 32 1216 = true := by decide +kernel
private theorem z7_b38 : ∀ i, 1216 ≤ i → i < 1248 → Z 7 i = true := span_ok z7_c38
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c39 : span (Z 7) 32 1248 = true := by decide +kernel
private theorem z7_b39 : ∀ i, 1248 ≤ i → i < 1280 → Z 7 i = true := span_ok z7_c39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c40 : span (Z 7) 32 1280 = true := by decide +kernel
private theorem z7_b40 : ∀ i, 1280 ≤ i → i < 1312 → Z 7 i = true := span_ok z7_c40
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c41 : span (Z 7) 32 1312 = true := by decide +kernel
private theorem z7_b41 : ∀ i, 1312 ≤ i → i < 1344 → Z 7 i = true := span_ok z7_c41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c42 : span (Z 7) 32 1344 = true := by decide +kernel
private theorem z7_b42 : ∀ i, 1344 ≤ i → i < 1376 → Z 7 i = true := span_ok z7_c42
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c43 : span (Z 7) 32 1376 = true := by decide +kernel
private theorem z7_b43 : ∀ i, 1376 ≤ i → i < 1408 → Z 7 i = true := span_ok z7_c43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c44 : span (Z 7) 32 1408 = true := by decide +kernel
private theorem z7_b44 : ∀ i, 1408 ≤ i → i < 1440 → Z 7 i = true := span_ok z7_c44
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c45 : span (Z 7) 32 1440 = true := by decide +kernel
private theorem z7_b45 : ∀ i, 1440 ≤ i → i < 1472 → Z 7 i = true := span_ok z7_c45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c46 : span (Z 7) 32 1472 = true := by decide +kernel
private theorem z7_b46 : ∀ i, 1472 ≤ i → i < 1504 → Z 7 i = true := span_ok z7_c46
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c47 : span (Z 7) 32 1504 = true := by decide +kernel
private theorem z7_b47 : ∀ i, 1504 ≤ i → i < 1536 → Z 7 i = true := span_ok z7_c47
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c48 : span (Z 7) 32 1536 = true := by decide +kernel
private theorem z7_b48 : ∀ i, 1536 ≤ i → i < 1568 → Z 7 i = true := span_ok z7_c48
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c49 : span (Z 7) 32 1568 = true := by decide +kernel
private theorem z7_b49 : ∀ i, 1568 ≤ i → i < 1600 → Z 7 i = true := span_ok z7_c49
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c50 : span (Z 7) 32 1600 = true := by decide +kernel
private theorem z7_b50 : ∀ i, 1600 ≤ i → i < 1632 → Z 7 i = true := span_ok z7_c50
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c51 : span (Z 7) 32 1632 = true := by decide +kernel
private theorem z7_b51 : ∀ i, 1632 ≤ i → i < 1664 → Z 7 i = true := span_ok z7_c51
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c52 : span (Z 7) 32 1664 = true := by decide +kernel
private theorem z7_b52 : ∀ i, 1664 ≤ i → i < 1696 → Z 7 i = true := span_ok z7_c52
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c53 : span (Z 7) 32 1696 = true := by decide +kernel
private theorem z7_b53 : ∀ i, 1696 ≤ i → i < 1728 → Z 7 i = true := span_ok z7_c53
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c54 : span (Z 7) 32 1728 = true := by decide +kernel
private theorem z7_b54 : ∀ i, 1728 ≤ i → i < 1760 → Z 7 i = true := span_ok z7_c54
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c55 : span (Z 7) 32 1760 = true := by decide +kernel
private theorem z7_b55 : ∀ i, 1760 ≤ i → i < 1792 → Z 7 i = true := span_ok z7_c55
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c56 : span (Z 7) 32 1792 = true := by decide +kernel
private theorem z7_b56 : ∀ i, 1792 ≤ i → i < 1824 → Z 7 i = true := span_ok z7_c56
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c57 : span (Z 7) 32 1824 = true := by decide +kernel
private theorem z7_b57 : ∀ i, 1824 ≤ i → i < 1856 → Z 7 i = true := span_ok z7_c57
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c58 : span (Z 7) 32 1856 = true := by decide +kernel
private theorem z7_b58 : ∀ i, 1856 ≤ i → i < 1888 → Z 7 i = true := span_ok z7_c58
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c59 : span (Z 7) 32 1888 = true := by decide +kernel
private theorem z7_b59 : ∀ i, 1888 ≤ i → i < 1920 → Z 7 i = true := span_ok z7_c59
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c60 : span (Z 7) 32 1920 = true := by decide +kernel
private theorem z7_b60 : ∀ i, 1920 ≤ i → i < 1952 → Z 7 i = true := span_ok z7_c60
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c61 : span (Z 7) 32 1952 = true := by decide +kernel
private theorem z7_b61 : ∀ i, 1952 ≤ i → i < 1984 → Z 7 i = true := span_ok z7_c61
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c62 : span (Z 7) 32 1984 = true := by decide +kernel
private theorem z7_b62 : ∀ i, 1984 ≤ i → i < 2016 → Z 7 i = true := span_ok z7_c62
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c63 : span (Z 7) 32 2016 = true := by decide +kernel
private theorem z7_b63 : ∀ i, 2016 ≤ i → i < 2048 → Z 7 i = true := span_ok z7_c63
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c64 : span (Z 7) 32 2048 = true := by decide +kernel
private theorem z7_b64 : ∀ i, 2048 ≤ i → i < 2080 → Z 7 i = true := span_ok z7_c64
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c65 : span (Z 7) 32 2080 = true := by decide +kernel
private theorem z7_b65 : ∀ i, 2080 ≤ i → i < 2112 → Z 7 i = true := span_ok z7_c65
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c66 : span (Z 7) 32 2112 = true := by decide +kernel
private theorem z7_b66 : ∀ i, 2112 ≤ i → i < 2144 → Z 7 i = true := span_ok z7_c66
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c67 : span (Z 7) 32 2144 = true := by decide +kernel
private theorem z7_b67 : ∀ i, 2144 ≤ i → i < 2176 → Z 7 i = true := span_ok z7_c67
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c68 : span (Z 7) 32 2176 = true := by decide +kernel
private theorem z7_b68 : ∀ i, 2176 ≤ i → i < 2208 → Z 7 i = true := span_ok z7_c68
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c69 : span (Z 7) 32 2208 = true := by decide +kernel
private theorem z7_b69 : ∀ i, 2208 ≤ i → i < 2240 → Z 7 i = true := span_ok z7_c69
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c70 : span (Z 7) 32 2240 = true := by decide +kernel
private theorem z7_b70 : ∀ i, 2240 ≤ i → i < 2272 → Z 7 i = true := span_ok z7_c70
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c71 : span (Z 7) 32 2272 = true := by decide +kernel
private theorem z7_b71 : ∀ i, 2272 ≤ i → i < 2304 → Z 7 i = true := span_ok z7_c71
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c72 : span (Z 7) 32 2304 = true := by decide +kernel
private theorem z7_b72 : ∀ i, 2304 ≤ i → i < 2336 → Z 7 i = true := span_ok z7_c72
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c73 : span (Z 7) 32 2336 = true := by decide +kernel
private theorem z7_b73 : ∀ i, 2336 ≤ i → i < 2368 → Z 7 i = true := span_ok z7_c73
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c74 : span (Z 7) 32 2368 = true := by decide +kernel
private theorem z7_b74 : ∀ i, 2368 ≤ i → i < 2400 → Z 7 i = true := span_ok z7_c74
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c75 : span (Z 7) 32 2400 = true := by decide +kernel
private theorem z7_b75 : ∀ i, 2400 ≤ i → i < 2432 → Z 7 i = true := span_ok z7_c75
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c76 : span (Z 7) 32 2432 = true := by decide +kernel
private theorem z7_b76 : ∀ i, 2432 ≤ i → i < 2464 → Z 7 i = true := span_ok z7_c76
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c77 : span (Z 7) 32 2464 = true := by decide +kernel
private theorem z7_b77 : ∀ i, 2464 ≤ i → i < 2496 → Z 7 i = true := span_ok z7_c77
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c78 : span (Z 7) 32 2496 = true := by decide +kernel
private theorem z7_b78 : ∀ i, 2496 ≤ i → i < 2528 → Z 7 i = true := span_ok z7_c78
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c79 : span (Z 7) 32 2528 = true := by decide +kernel
private theorem z7_b79 : ∀ i, 2528 ≤ i → i < 2560 → Z 7 i = true := span_ok z7_c79
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c80 : span (Z 7) 32 2560 = true := by decide +kernel
private theorem z7_b80 : ∀ i, 2560 ≤ i → i < 2592 → Z 7 i = true := span_ok z7_c80
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c81 : span (Z 7) 32 2592 = true := by decide +kernel
private theorem z7_b81 : ∀ i, 2592 ≤ i → i < 2624 → Z 7 i = true := span_ok z7_c81
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c82 : span (Z 7) 32 2624 = true := by decide +kernel
private theorem z7_b82 : ∀ i, 2624 ≤ i → i < 2656 → Z 7 i = true := span_ok z7_c82
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c83 : span (Z 7) 32 2656 = true := by decide +kernel
private theorem z7_b83 : ∀ i, 2656 ≤ i → i < 2688 → Z 7 i = true := span_ok z7_c83
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c84 : span (Z 7) 32 2688 = true := by decide +kernel
private theorem z7_b84 : ∀ i, 2688 ≤ i → i < 2720 → Z 7 i = true := span_ok z7_c84
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c85 : span (Z 7) 32 2720 = true := by decide +kernel
private theorem z7_b85 : ∀ i, 2720 ≤ i → i < 2752 → Z 7 i = true := span_ok z7_c85
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c86 : span (Z 7) 32 2752 = true := by decide +kernel
private theorem z7_b86 : ∀ i, 2752 ≤ i → i < 2784 → Z 7 i = true := span_ok z7_c86
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c87 : span (Z 7) 32 2784 = true := by decide +kernel
private theorem z7_b87 : ∀ i, 2784 ≤ i → i < 2816 → Z 7 i = true := span_ok z7_c87
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c88 : span (Z 7) 32 2816 = true := by decide +kernel
private theorem z7_b88 : ∀ i, 2816 ≤ i → i < 2848 → Z 7 i = true := span_ok z7_c88
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c89 : span (Z 7) 32 2848 = true := by decide +kernel
private theorem z7_b89 : ∀ i, 2848 ≤ i → i < 2880 → Z 7 i = true := span_ok z7_c89
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c90 : span (Z 7) 32 2880 = true := by decide +kernel
private theorem z7_b90 : ∀ i, 2880 ≤ i → i < 2912 → Z 7 i = true := span_ok z7_c90
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c91 : span (Z 7) 32 2912 = true := by decide +kernel
private theorem z7_b91 : ∀ i, 2912 ≤ i → i < 2944 → Z 7 i = true := span_ok z7_c91
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c92 : span (Z 7) 32 2944 = true := by decide +kernel
private theorem z7_b92 : ∀ i, 2944 ≤ i → i < 2976 → Z 7 i = true := span_ok z7_c92
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c93 : span (Z 7) 32 2976 = true := by decide +kernel
private theorem z7_b93 : ∀ i, 2976 ≤ i → i < 3008 → Z 7 i = true := span_ok z7_c93
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c94 : span (Z 7) 32 3008 = true := by decide +kernel
private theorem z7_b94 : ∀ i, 3008 ≤ i → i < 3040 → Z 7 i = true := span_ok z7_c94
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c95 : span (Z 7) 32 3040 = true := by decide +kernel
private theorem z7_b95 : ∀ i, 3040 ≤ i → i < 3072 → Z 7 i = true := span_ok z7_c95
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c96 : span (Z 7) 14 3072 = true := by decide +kernel
private theorem z7_b96 : ∀ i, 3072 ≤ i → i < 3086 → Z 7 i = true := span_ok z7_c96
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 7 i = true := range_split z7_b2 z7_b3
private theorem z7_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 7 i = true := range_split z7_b4 z7_b5
private theorem z7_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 7 i = true := range_split z7_b6 z7_b7
private theorem z7_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 7 i = true := range_split z7_b8 z7_b9
private theorem z7_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 7 i = true := range_split z7_b10 z7_b11
private theorem z7_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 7 i = true := range_split z7_b12 z7_b13
private theorem z7_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 7 i = true := range_split z7_b14 z7_b15
private theorem z7_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 7 i = true := range_split z7_b16 z7_b17
private theorem z7_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 7 i = true := range_split z7_b18 z7_b19
private theorem z7_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 7 i = true := range_split z7_b20 z7_b21
private theorem z7_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 7 i = true := range_split z7_b22 z7_b23
private theorem z7_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 7 i = true := range_split z7_b24 z7_b25
private theorem z7_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 7 i = true := range_split z7_b26 z7_b27
private theorem z7_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 7 i = true := range_split z7_b28 z7_b29
private theorem z7_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 7 i = true := range_split z7_b30 z7_b31
private theorem z7_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 7 i = true := range_split z7_b32 z7_b33
private theorem z7_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 7 i = true := range_split z7_b34 z7_b35
private theorem z7_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 7 i = true := range_split z7_b36 z7_b37
private theorem z7_m0_19 : ∀ i, 1216 ≤ i → i < 1280 → Z 7 i = true := range_split z7_b38 z7_b39
private theorem z7_m0_20 : ∀ i, 1280 ≤ i → i < 1344 → Z 7 i = true := range_split z7_b40 z7_b41
private theorem z7_m0_21 : ∀ i, 1344 ≤ i → i < 1408 → Z 7 i = true := range_split z7_b42 z7_b43
private theorem z7_m0_22 : ∀ i, 1408 ≤ i → i < 1472 → Z 7 i = true := range_split z7_b44 z7_b45
private theorem z7_m0_23 : ∀ i, 1472 ≤ i → i < 1536 → Z 7 i = true := range_split z7_b46 z7_b47
private theorem z7_m0_24 : ∀ i, 1536 ≤ i → i < 1600 → Z 7 i = true := range_split z7_b48 z7_b49
private theorem z7_m0_25 : ∀ i, 1600 ≤ i → i < 1664 → Z 7 i = true := range_split z7_b50 z7_b51
private theorem z7_m0_26 : ∀ i, 1664 ≤ i → i < 1728 → Z 7 i = true := range_split z7_b52 z7_b53
private theorem z7_m0_27 : ∀ i, 1728 ≤ i → i < 1792 → Z 7 i = true := range_split z7_b54 z7_b55
private theorem z7_m0_28 : ∀ i, 1792 ≤ i → i < 1856 → Z 7 i = true := range_split z7_b56 z7_b57
private theorem z7_m0_29 : ∀ i, 1856 ≤ i → i < 1920 → Z 7 i = true := range_split z7_b58 z7_b59
private theorem z7_m0_30 : ∀ i, 1920 ≤ i → i < 1984 → Z 7 i = true := range_split z7_b60 z7_b61
private theorem z7_m0_31 : ∀ i, 1984 ≤ i → i < 2048 → Z 7 i = true := range_split z7_b62 z7_b63
private theorem z7_m0_32 : ∀ i, 2048 ≤ i → i < 2112 → Z 7 i = true := range_split z7_b64 z7_b65
private theorem z7_m0_33 : ∀ i, 2112 ≤ i → i < 2176 → Z 7 i = true := range_split z7_b66 z7_b67
private theorem z7_m0_34 : ∀ i, 2176 ≤ i → i < 2240 → Z 7 i = true := range_split z7_b68 z7_b69
private theorem z7_m0_35 : ∀ i, 2240 ≤ i → i < 2304 → Z 7 i = true := range_split z7_b70 z7_b71
private theorem z7_m0_36 : ∀ i, 2304 ≤ i → i < 2368 → Z 7 i = true := range_split z7_b72 z7_b73
private theorem z7_m0_37 : ∀ i, 2368 ≤ i → i < 2432 → Z 7 i = true := range_split z7_b74 z7_b75
private theorem z7_m0_38 : ∀ i, 2432 ≤ i → i < 2496 → Z 7 i = true := range_split z7_b76 z7_b77
private theorem z7_m0_39 : ∀ i, 2496 ≤ i → i < 2560 → Z 7 i = true := range_split z7_b78 z7_b79
private theorem z7_m0_40 : ∀ i, 2560 ≤ i → i < 2624 → Z 7 i = true := range_split z7_b80 z7_b81
private theorem z7_m0_41 : ∀ i, 2624 ≤ i → i < 2688 → Z 7 i = true := range_split z7_b82 z7_b83
private theorem z7_m0_42 : ∀ i, 2688 ≤ i → i < 2752 → Z 7 i = true := range_split z7_b84 z7_b85
private theorem z7_m0_43 : ∀ i, 2752 ≤ i → i < 2816 → Z 7 i = true := range_split z7_b86 z7_b87
private theorem z7_m0_44 : ∀ i, 2816 ≤ i → i < 2880 → Z 7 i = true := range_split z7_b88 z7_b89
private theorem z7_m0_45 : ∀ i, 2880 ≤ i → i < 2944 → Z 7 i = true := range_split z7_b90 z7_b91
private theorem z7_m0_46 : ∀ i, 2944 ≤ i → i < 3008 → Z 7 i = true := range_split z7_b92 z7_b93
private theorem z7_m0_47 : ∀ i, 3008 ≤ i → i < 3072 → Z 7 i = true := range_split z7_b94 z7_b95
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 7 i = true := range_split z7_m0_16 z7_m0_17
private theorem z7_m1_9 : ∀ i, 1152 ≤ i → i < 1280 → Z 7 i = true := range_split z7_m0_18 z7_m0_19
private theorem z7_m1_10 : ∀ i, 1280 ≤ i → i < 1408 → Z 7 i = true := range_split z7_m0_20 z7_m0_21
private theorem z7_m1_11 : ∀ i, 1408 ≤ i → i < 1536 → Z 7 i = true := range_split z7_m0_22 z7_m0_23
private theorem z7_m1_12 : ∀ i, 1536 ≤ i → i < 1664 → Z 7 i = true := range_split z7_m0_24 z7_m0_25
private theorem z7_m1_13 : ∀ i, 1664 ≤ i → i < 1792 → Z 7 i = true := range_split z7_m0_26 z7_m0_27
private theorem z7_m1_14 : ∀ i, 1792 ≤ i → i < 1920 → Z 7 i = true := range_split z7_m0_28 z7_m0_29
private theorem z7_m1_15 : ∀ i, 1920 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m0_30 z7_m0_31
private theorem z7_m1_16 : ∀ i, 2048 ≤ i → i < 2176 → Z 7 i = true := range_split z7_m0_32 z7_m0_33
private theorem z7_m1_17 : ∀ i, 2176 ≤ i → i < 2304 → Z 7 i = true := range_split z7_m0_34 z7_m0_35
private theorem z7_m1_18 : ∀ i, 2304 ≤ i → i < 2432 → Z 7 i = true := range_split z7_m0_36 z7_m0_37
private theorem z7_m1_19 : ∀ i, 2432 ≤ i → i < 2560 → Z 7 i = true := range_split z7_m0_38 z7_m0_39
private theorem z7_m1_20 : ∀ i, 2560 ≤ i → i < 2688 → Z 7 i = true := range_split z7_m0_40 z7_m0_41
private theorem z7_m1_21 : ∀ i, 2688 ≤ i → i < 2816 → Z 7 i = true := range_split z7_m0_42 z7_m0_43
private theorem z7_m1_22 : ∀ i, 2816 ≤ i → i < 2944 → Z 7 i = true := range_split z7_m0_44 z7_m0_45
private theorem z7_m1_23 : ∀ i, 2944 ≤ i → i < 3072 → Z 7 i = true := range_split z7_m0_46 z7_m0_47
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 7 i = true := range_split z7_m1_8 z7_m1_9
private theorem z7_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 7 i = true := range_split z7_m1_10 z7_m1_11
private theorem z7_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 7 i = true := range_split z7_m1_12 z7_m1_13
private theorem z7_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m1_14 z7_m1_15
private theorem z7_m2_8 : ∀ i, 2048 ≤ i → i < 2304 → Z 7 i = true := range_split z7_m1_16 z7_m1_17
private theorem z7_m2_9 : ∀ i, 2304 ≤ i → i < 2560 → Z 7 i = true := range_split z7_m1_18 z7_m1_19
private theorem z7_m2_10 : ∀ i, 2560 ≤ i → i < 2816 → Z 7 i = true := range_split z7_m1_20 z7_m1_21
private theorem z7_m2_11 : ∀ i, 2816 ≤ i → i < 3072 → Z 7 i = true := range_split z7_m1_22 z7_m1_23
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 7 i = true := range_split z7_m2_4 z7_m2_5
private theorem z7_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m2_6 z7_m2_7
private theorem z7_m3_4 : ∀ i, 2048 ≤ i → i < 2560 → Z 7 i = true := range_split z7_m2_8 z7_m2_9
private theorem z7_m3_5 : ∀ i, 2560 ≤ i → i < 3072 → Z 7 i = true := range_split z7_m2_10 z7_m2_11
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m3_2 z7_m3_3
private theorem z7_m4_2 : ∀ i, 2048 ≤ i → i < 3072 → Z 7 i = true := range_split z7_m3_4 z7_m3_5
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m4_0 z7_m4_1
private theorem z7_m5_1 : ∀ i, 2048 ≤ i → i < 3086 → Z 7 i = true := range_split z7_m4_2 z7_b96
private theorem z7_m6_0 : ∀ i, 0 ≤ i → i < 3086 → Z 7 i = true := range_split z7_m5_0 z7_m5_1
private theorem z7 : ∀ i, 0 ≤ i → i < 3086 → Z 7 i = true := z7_m6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 32 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 64 → Z 8 i = true := span_ok z8_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c2 : span (Z 8) 32 64 = true := by decide +kernel
private theorem z8_b2 : ∀ i, 64 ≤ i → i < 96 → Z 8 i = true := span_ok z8_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c3 : span (Z 8) 32 96 = true := by decide +kernel
private theorem z8_b3 : ∀ i, 96 ≤ i → i < 128 → Z 8 i = true := span_ok z8_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c4 : span (Z 8) 32 128 = true := by decide +kernel
private theorem z8_b4 : ∀ i, 128 ≤ i → i < 160 → Z 8 i = true := span_ok z8_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c5 : span (Z 8) 32 160 = true := by decide +kernel
private theorem z8_b5 : ∀ i, 160 ≤ i → i < 192 → Z 8 i = true := span_ok z8_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c6 : span (Z 8) 32 192 = true := by decide +kernel
private theorem z8_b6 : ∀ i, 192 ≤ i → i < 224 → Z 8 i = true := span_ok z8_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c7 : span (Z 8) 32 224 = true := by decide +kernel
private theorem z8_b7 : ∀ i, 224 ≤ i → i < 256 → Z 8 i = true := span_ok z8_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c8 : span (Z 8) 32 256 = true := by decide +kernel
private theorem z8_b8 : ∀ i, 256 ≤ i → i < 288 → Z 8 i = true := span_ok z8_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c9 : span (Z 8) 32 288 = true := by decide +kernel
private theorem z8_b9 : ∀ i, 288 ≤ i → i < 320 → Z 8 i = true := span_ok z8_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c10 : span (Z 8) 32 320 = true := by decide +kernel
private theorem z8_b10 : ∀ i, 320 ≤ i → i < 352 → Z 8 i = true := span_ok z8_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c11 : span (Z 8) 32 352 = true := by decide +kernel
private theorem z8_b11 : ∀ i, 352 ≤ i → i < 384 → Z 8 i = true := span_ok z8_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c12 : span (Z 8) 32 384 = true := by decide +kernel
private theorem z8_b12 : ∀ i, 384 ≤ i → i < 416 → Z 8 i = true := span_ok z8_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c13 : span (Z 8) 32 416 = true := by decide +kernel
private theorem z8_b13 : ∀ i, 416 ≤ i → i < 448 → Z 8 i = true := span_ok z8_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c14 : span (Z 8) 32 448 = true := by decide +kernel
private theorem z8_b14 : ∀ i, 448 ≤ i → i < 480 → Z 8 i = true := span_ok z8_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c15 : span (Z 8) 32 480 = true := by decide +kernel
private theorem z8_b15 : ∀ i, 480 ≤ i → i < 512 → Z 8 i = true := span_ok z8_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c16 : span (Z 8) 32 512 = true := by decide +kernel
private theorem z8_b16 : ∀ i, 512 ≤ i → i < 544 → Z 8 i = true := span_ok z8_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c17 : span (Z 8) 32 544 = true := by decide +kernel
private theorem z8_b17 : ∀ i, 544 ≤ i → i < 576 → Z 8 i = true := span_ok z8_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c18 : span (Z 8) 32 576 = true := by decide +kernel
private theorem z8_b18 : ∀ i, 576 ≤ i → i < 608 → Z 8 i = true := span_ok z8_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c19 : span (Z 8) 32 608 = true := by decide +kernel
private theorem z8_b19 : ∀ i, 608 ≤ i → i < 640 → Z 8 i = true := span_ok z8_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c20 : span (Z 8) 32 640 = true := by decide +kernel
private theorem z8_b20 : ∀ i, 640 ≤ i → i < 672 → Z 8 i = true := span_ok z8_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c21 : span (Z 8) 32 672 = true := by decide +kernel
private theorem z8_b21 : ∀ i, 672 ≤ i → i < 704 → Z 8 i = true := span_ok z8_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c22 : span (Z 8) 32 704 = true := by decide +kernel
private theorem z8_b22 : ∀ i, 704 ≤ i → i < 736 → Z 8 i = true := span_ok z8_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c23 : span (Z 8) 32 736 = true := by decide +kernel
private theorem z8_b23 : ∀ i, 736 ≤ i → i < 768 → Z 8 i = true := span_ok z8_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c24 : span (Z 8) 32 768 = true := by decide +kernel
private theorem z8_b24 : ∀ i, 768 ≤ i → i < 800 → Z 8 i = true := span_ok z8_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c25 : span (Z 8) 32 800 = true := by decide +kernel
private theorem z8_b25 : ∀ i, 800 ≤ i → i < 832 → Z 8 i = true := span_ok z8_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c26 : span (Z 8) 32 832 = true := by decide +kernel
private theorem z8_b26 : ∀ i, 832 ≤ i → i < 864 → Z 8 i = true := span_ok z8_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c27 : span (Z 8) 32 864 = true := by decide +kernel
private theorem z8_b27 : ∀ i, 864 ≤ i → i < 896 → Z 8 i = true := span_ok z8_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c28 : span (Z 8) 32 896 = true := by decide +kernel
private theorem z8_b28 : ∀ i, 896 ≤ i → i < 928 → Z 8 i = true := span_ok z8_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c29 : span (Z 8) 32 928 = true := by decide +kernel
private theorem z8_b29 : ∀ i, 928 ≤ i → i < 960 → Z 8 i = true := span_ok z8_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c30 : span (Z 8) 32 960 = true := by decide +kernel
private theorem z8_b30 : ∀ i, 960 ≤ i → i < 992 → Z 8 i = true := span_ok z8_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c31 : span (Z 8) 32 992 = true := by decide +kernel
private theorem z8_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 8 i = true := span_ok z8_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c32 : span (Z 8) 32 1024 = true := by decide +kernel
private theorem z8_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 8 i = true := span_ok z8_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c33 : span (Z 8) 32 1056 = true := by decide +kernel
private theorem z8_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 8 i = true := span_ok z8_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c34 : span (Z 8) 32 1088 = true := by decide +kernel
private theorem z8_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 8 i = true := span_ok z8_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c35 : span (Z 8) 32 1120 = true := by decide +kernel
private theorem z8_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 8 i = true := span_ok z8_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c36 : span (Z 8) 32 1152 = true := by decide +kernel
private theorem z8_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 8 i = true := span_ok z8_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c37 : span (Z 8) 32 1184 = true := by decide +kernel
private theorem z8_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 8 i = true := span_ok z8_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c38 : span (Z 8) 32 1216 = true := by decide +kernel
private theorem z8_b38 : ∀ i, 1216 ≤ i → i < 1248 → Z 8 i = true := span_ok z8_c38
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c39 : span (Z 8) 32 1248 = true := by decide +kernel
private theorem z8_b39 : ∀ i, 1248 ≤ i → i < 1280 → Z 8 i = true := span_ok z8_c39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c40 : span (Z 8) 32 1280 = true := by decide +kernel
private theorem z8_b40 : ∀ i, 1280 ≤ i → i < 1312 → Z 8 i = true := span_ok z8_c40
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c41 : span (Z 8) 32 1312 = true := by decide +kernel
private theorem z8_b41 : ∀ i, 1312 ≤ i → i < 1344 → Z 8 i = true := span_ok z8_c41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c42 : span (Z 8) 32 1344 = true := by decide +kernel
private theorem z8_b42 : ∀ i, 1344 ≤ i → i < 1376 → Z 8 i = true := span_ok z8_c42
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c43 : span (Z 8) 32 1376 = true := by decide +kernel
private theorem z8_b43 : ∀ i, 1376 ≤ i → i < 1408 → Z 8 i = true := span_ok z8_c43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c44 : span (Z 8) 32 1408 = true := by decide +kernel
private theorem z8_b44 : ∀ i, 1408 ≤ i → i < 1440 → Z 8 i = true := span_ok z8_c44
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c45 : span (Z 8) 32 1440 = true := by decide +kernel
private theorem z8_b45 : ∀ i, 1440 ≤ i → i < 1472 → Z 8 i = true := span_ok z8_c45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c46 : span (Z 8) 32 1472 = true := by decide +kernel
private theorem z8_b46 : ∀ i, 1472 ≤ i → i < 1504 → Z 8 i = true := span_ok z8_c46
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c47 : span (Z 8) 32 1504 = true := by decide +kernel
private theorem z8_b47 : ∀ i, 1504 ≤ i → i < 1536 → Z 8 i = true := span_ok z8_c47
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c48 : span (Z 8) 32 1536 = true := by decide +kernel
private theorem z8_b48 : ∀ i, 1536 ≤ i → i < 1568 → Z 8 i = true := span_ok z8_c48
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c49 : span (Z 8) 32 1568 = true := by decide +kernel
private theorem z8_b49 : ∀ i, 1568 ≤ i → i < 1600 → Z 8 i = true := span_ok z8_c49
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c50 : span (Z 8) 32 1600 = true := by decide +kernel
private theorem z8_b50 : ∀ i, 1600 ≤ i → i < 1632 → Z 8 i = true := span_ok z8_c50
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c51 : span (Z 8) 3 1632 = true := by decide +kernel
private theorem z8_b51 : ∀ i, 1632 ≤ i → i < 1635 → Z 8 i = true := span_ok z8_c51
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 8 i = true := range_split z8_b2 z8_b3
private theorem z8_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 8 i = true := range_split z8_b4 z8_b5
private theorem z8_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 8 i = true := range_split z8_b6 z8_b7
private theorem z8_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 8 i = true := range_split z8_b8 z8_b9
private theorem z8_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 8 i = true := range_split z8_b10 z8_b11
private theorem z8_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 8 i = true := range_split z8_b12 z8_b13
private theorem z8_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 8 i = true := range_split z8_b14 z8_b15
private theorem z8_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 8 i = true := range_split z8_b16 z8_b17
private theorem z8_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 8 i = true := range_split z8_b18 z8_b19
private theorem z8_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 8 i = true := range_split z8_b20 z8_b21
private theorem z8_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 8 i = true := range_split z8_b22 z8_b23
private theorem z8_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 8 i = true := range_split z8_b24 z8_b25
private theorem z8_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 8 i = true := range_split z8_b26 z8_b27
private theorem z8_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 8 i = true := range_split z8_b28 z8_b29
private theorem z8_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 8 i = true := range_split z8_b30 z8_b31
private theorem z8_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 8 i = true := range_split z8_b32 z8_b33
private theorem z8_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 8 i = true := range_split z8_b34 z8_b35
private theorem z8_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 8 i = true := range_split z8_b36 z8_b37
private theorem z8_m0_19 : ∀ i, 1216 ≤ i → i < 1280 → Z 8 i = true := range_split z8_b38 z8_b39
private theorem z8_m0_20 : ∀ i, 1280 ≤ i → i < 1344 → Z 8 i = true := range_split z8_b40 z8_b41
private theorem z8_m0_21 : ∀ i, 1344 ≤ i → i < 1408 → Z 8 i = true := range_split z8_b42 z8_b43
private theorem z8_m0_22 : ∀ i, 1408 ≤ i → i < 1472 → Z 8 i = true := range_split z8_b44 z8_b45
private theorem z8_m0_23 : ∀ i, 1472 ≤ i → i < 1536 → Z 8 i = true := range_split z8_b46 z8_b47
private theorem z8_m0_24 : ∀ i, 1536 ≤ i → i < 1600 → Z 8 i = true := range_split z8_b48 z8_b49
private theorem z8_m0_25 : ∀ i, 1600 ≤ i → i < 1635 → Z 8 i = true := range_split z8_b50 z8_b51
private theorem z8_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 8 i = true := range_split z8_m0_0 z8_m0_1
private theorem z8_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 8 i = true := range_split z8_m0_2 z8_m0_3
private theorem z8_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 8 i = true := range_split z8_m0_4 z8_m0_5
private theorem z8_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 8 i = true := range_split z8_m0_6 z8_m0_7
private theorem z8_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 8 i = true := range_split z8_m0_8 z8_m0_9
private theorem z8_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 8 i = true := range_split z8_m0_10 z8_m0_11
private theorem z8_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 8 i = true := range_split z8_m0_12 z8_m0_13
private theorem z8_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 8 i = true := range_split z8_m0_14 z8_m0_15
private theorem z8_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 8 i = true := range_split z8_m0_16 z8_m0_17
private theorem z8_m1_9 : ∀ i, 1152 ≤ i → i < 1280 → Z 8 i = true := range_split z8_m0_18 z8_m0_19
private theorem z8_m1_10 : ∀ i, 1280 ≤ i → i < 1408 → Z 8 i = true := range_split z8_m0_20 z8_m0_21
private theorem z8_m1_11 : ∀ i, 1408 ≤ i → i < 1536 → Z 8 i = true := range_split z8_m0_22 z8_m0_23
private theorem z8_m1_12 : ∀ i, 1536 ≤ i → i < 1635 → Z 8 i = true := range_split z8_m0_24 z8_m0_25
private theorem z8_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 8 i = true := range_split z8_m1_0 z8_m1_1
private theorem z8_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 8 i = true := range_split z8_m1_2 z8_m1_3
private theorem z8_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 8 i = true := range_split z8_m1_4 z8_m1_5
private theorem z8_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 8 i = true := range_split z8_m1_6 z8_m1_7
private theorem z8_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 8 i = true := range_split z8_m1_8 z8_m1_9
private theorem z8_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 8 i = true := range_split z8_m1_10 z8_m1_11
private theorem z8_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 8 i = true := range_split z8_m2_0 z8_m2_1
private theorem z8_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 8 i = true := range_split z8_m2_2 z8_m2_3
private theorem z8_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 8 i = true := range_split z8_m2_4 z8_m2_5
private theorem z8_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 8 i = true := range_split z8_m3_0 z8_m3_1
private theorem z8_m4_1 : ∀ i, 1024 ≤ i → i < 1635 → Z 8 i = true := range_split z8_m3_2 z8_m1_12
private theorem z8_m5_0 : ∀ i, 0 ≤ i → i < 1635 → Z 8 i = true := range_split z8_m4_0 z8_m4_1
private theorem z8 : ∀ i, 0 ≤ i → i < 1635 → Z 8 i = true := z8_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c0 : span (Z 9) 32 0 = true := by decide +kernel
private theorem z9_b0 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := span_ok z9_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c1 : span (Z 9) 30 32 = true := by decide +kernel
private theorem z9_b1 : ∀ i, 32 ≤ i → i < 62 → Z 9 i = true := span_ok z9_c1
private theorem z9_m0_0 : ∀ i, 0 ≤ i → i < 62 → Z 9 i = true := range_split z9_b0 z9_b1
private theorem z9 : ∀ i, 0 ≤ i → i < 62 → Z 9 i = true := z9_m0_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_c0 : span (Z 10) 1 0 = true := by decide +kernel
private theorem z10_b0 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok z10_c0
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := z10_b0
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  !coversP pairsG s xsM || (scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  have hcover : coversP pairsG s xsM = true := coversP_ok (T := goal_63) (by decide +kernel) pairsG (by decide +kernel) h
  rw [hcover] at hr
  change (scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)) = true at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_full

theorem low_full : Lower dom_63 roots_63 goal_63 11 := S_full.noCircuit

def pt6 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 128, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 128, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341302122550248596769341440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (340282366366341302122550248596769341440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341302122550248596769341440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 7 → Bool => (340282366366341302122550248596769341440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_full

end PEqualNP.Outside.V_meta_113011__k11_aux

theorem PEqualNP.Outside.V_meta_113011__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341302122550248596769341440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341302122550248596769341440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113011__k11_aux.upper, PEqualNP.Outside.V_meta_113011__k11_aux.lower⟩
