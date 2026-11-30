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

namespace PEqualNP.Outside.V_meta_105592__k11_aux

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
def goal_63 : Nat := 0xfffffffffeeef000ea000000c0000000fffffffffeeef000ea000000c0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 81), (18, 82), (19, 83), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (25, 57), (25, 89), (26, 30), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 104), (41, 57), (41, 105), (42, 106), (43, 59), (43, 107), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 57), (49, 113), (50, 114), (51, 59), (51, 115), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 57), (56, 120), (58, 59), (58, 62), (58, 122), (60, 61), (60, 62), (60, 124), (64, 96), (65, 81), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 81), (80, 82), (80, 112), (84, 85), (84, 86), (84, 92), (84, 116), (88, 89), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 13, 14, 14, 15, 15, 17, 18, 19, 21, 22, 22, 23, 23, 25, 25, 26, 26, 27, 27, 27, 28, 28, 29, 29, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 41, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 51, 51, 52, 53, 53, 54, 54, 55, 55, 56, 56, 58, 58, 58, 60, 60, 60, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 80, 84, 84, 84, 84, 88, 88, 88, 88]
def r2sG : List Nat := [76, 77, 30, 78, 31, 79, 81, 82, 83, 85, 30, 86, 31, 87, 57, 89, 30, 90, 31, 59, 91, 30, 92, 31, 61, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 57, 105, 106, 59, 107, 108, 61, 109, 62, 110, 63, 111, 112, 57, 113, 114, 59, 115, 116, 61, 117, 62, 118, 63, 119, 57, 120, 59, 62, 122, 61, 62, 124, 96, 81, 97, 82, 98, 83, 99, 76, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 76, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 81, 82, 112, 85, 86, 92, 116, 89, 90, 92, 120]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [96873475887442, 51982918236492, 52000144121932, 66208335481913, 51794208117305, 32247627397457, 64133464596050, 78190807759180, 60778874489937, 60834373521760, 29812782289438, 29992550145618, 30048568037969, 66331965213792, 66096516321593, 60598889763358, 82700792782944, 32264586611788, 32208886254668, 78190670143569, 29924230324281]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 6
  | 6 => 276
  | 7 => 1862
  | 8 => 1332
  | 9 => 60
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf19b5d7ede668fbccd0e340ecd019160b71d10568d71a782
  | 6, 0 => 0x3bb1f02639039b2237adb2bc367897bc358a092d356f090933da08fa33c9e3fb339d2ac332fb324231f75c642e85f19d2d8a63d22d3fa1d62d3e5c552ca2ecec2c0b946f2bdaae372b497dbc2b2796122a2c852329e7c0a8299cd1ec289cd21927b129792735f37525fb5b5823b108d02299d54522510df220e683951f93139c1f03dcf51eca18cb1e396cd41bf6d5541b5074541aa15cc11853772f1838782a1810948517ffe600178ad40c172ff4c416cde5d515d59c9f158f914e15680457141a76b913d76c88139171f412c68d9611b617ad102f7c320f9515110df95fd00ccd3b4b0c7a814b0b0fd97607ce9dbc0740e21904088cce02d463800097b801
  | 6, 1 => 0x7cddcce77cd79a407c8f6cd37c49135a7a4618d579c7e977798af492780a6d1d763c4cd6762b9931758c084773eb79a972d687eb711130186f676faa6d1c699d6c3453546ae878d06ac240326a2e174069c1eac667d89f7b679b4f98665571b3662bea7465a6a264611c1949602e251c5ff5ec8b5f5665be5e890a9b5dfcabf95dfa55f15d6190805c19f1dd5ae1474457cc23815732b1185625ebc354e9a5ed538aded053575de65328efb1501c87c64d8982314a60acf64a2ced2749ba176949ad657e490999d3485c4296471560a345fb13f3451925f34394f71342e63973425297f9405dddfb3e77e15b3e35c2573e2668ed3e22d1943ddff9da3cc23e07
  | 6, 2 => 0xad92c0f4ac409a3fac1145ceabc8ed42aa246daca92e45d1a8e3f2a1a8afe36da7a9baa4a72d0e3ba636d692a5166f29a4673b0ca44574aea415dfafa317d1e0a2e2f30da270623aa21e5b04a02461119eebe38a9eb173459e444e2a9dff0ab69cf2a2f89bed4c289be57e469b09cd049944962998a90a659878a31995c5fb8994d471b093e989049392ede191062a8c90de85c0903da9b78e64b3cb8e1ee50a8bdf7f958b6097798b19c70b8a7d2dc18a643df989959c5e8956a3f58953888b891ef905890f3ddc88a30bb48543d55783492cbf83250bba815a7ffa80ce1f59804e796e801a40c87fd052577f0860a37ec44cfc7ea15c127e98e8157d62e502
  | 6, 3 => 0xe8243cd0e80c271de7532b5fe5c84abbe2eae466e14edad9e130ec17e1295b80e1145203dcba3f7edbefe614dbaa0d2adb808076d7a84725d79d9d01d65c0a82d62bbfafd4ccfafcd4a3f63ad441e03fd39e6323d2ac36cad1eea083d1828903d17e0e02cf6fc2e9cdd7444ccd82cb7fcd613e05cd3dfb94ca84ef7bca4adf00ca4338d4c83ebcf5c7447f59c65e3fcfc59ba599c4399479c3f20162c2559bb0bf1037c7bde99882bd7fba10bd0c29b2bbe59fe6bbd3c3e6bba16500b9d666ccb94cdab5b8d4b5f8b729bb29b6bda611b6a033aab5401f4fb216bdf1b18e9e29b179f2a9b104c6b7b0dd1665b04a3e89b0165694ae5ebd3aae0649e0ade399d1
  | 6, 4 => 0xfe79f66ffcc9dfe6fc15639afa878646fa304cadf966c71af8d9f290f8cc5dcbf795560df66c19baf61fb228f5291ac7f18d57b8f13c561bef282130ebe37858eaa6daedea63c9e4e98f945ee95f93b2
  | 7, 0 => 0x8e89f2108a5546b089f21c4089396c70872cd4d08284028082699f207b31106077be4100758b82a07472c9507403c54072ee8fc072ae307071f9a5106e128cc06dda5a506d751d806a6b0140682c0d10633ab59060da0590603ddaa0602794505fc921205f5a1d105ec3ba605d0aab705b6bc7a05a4c8f4054f0bc80537312304fceee304eafa7604bdfd1504b7dec204ad0877043f702f040f210704053c1503f9772003daf54203b1c75a03b12f3f03990b56037372010315f3bc030b4fd002fe4b1902f7377802cb752402c629f902a3eb50023675ac0213711b0204137f01e7ad3b01cb593901c572d9019df96e010cd8e1007f0ee80055c0b7001d67be
  | 7, 1 => 0x13e5cbe613c9b33f13b2bbc3133cb2401313b6fa131198ef130d48c812fc14f6127db47a12484f6111de5ab011c91c7711c064ba1193bac7116cfd2f1159f3fe10c1088f10863255105147b410276d1e101f45e010035d990ff0891f0fe31d770fb02ba20f766e0c0f3190460eecac370ecfae110eb5e5160eb23baa0e9db6d80e70bfd80e6a7f740dbcae990da184a30d9d82320d09300f0ce3791f0ccfd6dc0cb53c7a0ca6a9960ca3be4e0c83e7ff0c0c2d820be1c84c0ba1d21d0b603f200adf61cb0a8378680a15a49d09f0246d09ea444c0978c89909737bbe09563daa094b3612092354be091ff913090eea4b090ce54f08ff12c708fb920e08ef1e65
  | 7, 2 => 0x1b14b29a1b0afef61ae300471acb87471ac646531abd05a81a8589ee1a3b62d41a2fbe411a1cb7c319ff01ea19b3cd8619b3979e190ea1621907bce618f1a19c18d1a15a18bd8cdf18b8a95f18b74d5c18994aee18889ba31870baa4186dc498185bc1321821f8bb17f6497f17d9c0ca17a7071917693cd0175c8c9817407b24173f6e9517223fc716e043e216d7ffdd1666462516534efa16332e0e161125d115e6373c15b52dbb15a4be2715a249c2159bef771598fbd51591c21015879b20158794b8157f2c081553002b151ebfec151e2b79151ace91150f5e4214e9840c1497ec0d148cfdd6146a9338144eb1bd1449655f143ecd21143ec0de1403de5d
  | 7, 3 => 0x23bb128223b4dfdb23881f0a236cb26e234e6d752305b9f122d0a72822d0615422b174d2225ce700220c12d922087f4c21eb35ac2194fd3a218d830d2186a73e216fd33a215b9fa2212c9b4521235e7021199bc120c2951320a3aef4209f873f209108f9207b29fe20240c2e1fed65941fc63bf11fbfb0081f7da5341f77fa901f5687591edf23141ec5be421ea1fe581e98a07b1e7cd67f1e5889591e5732431dfd338b1def92381de579cc1de4d0af1db0729f1d6f8d5e1d6ebcc21d5c16e71d323bfc1cfee3f11cd7cbd91cbcccd41cb00cf01c61cfaa1c4430c71c0af9a31c0409621bb712981bb4496e1b7a58c41b4353811b35c4911b32709b1b166c38
  | 7, 4 => 0x2bd453762bd4118a2b8a19012b3d326c2af6fb1c2ad66ac92acf386c2abe3eca2abdbd742aa8e10e2a9552212a92c32b2a895bfe2a78fac92a5bb9702a26725a29b5e7d029afdea1299cd1ec299016022984555a296609ac293bb625292d1320291beb2e2911ffc628c422be28355d7a27f9373627db06fa27d7840827b4d3ac2799f6e82781cae9270fd9fb270a85e726f7866326df34ba26d5629c26d4e093269b47432668e592263d6ee7262995cb260f720025ed559225c726ac25bbff8425a1f3dd2599367f2575ec37257346052561db34255003942546282f252533db24fbd04524e527a024a15c022407cadd23ee635423ce120623cd7cda23c49af9
  | 7, 5 => 0x35866221357b269d34fc116b34e4572e34dd6ecf348db3293428488134075fb333a4af963398606f33935dcb3343c0fa3342a4c53340a38d330f495332f22b1c32d9f44932c2763132bcc530328c5b413207900231dfcf3f31c2b0ff314e7ffc3111476e30caebd230ae8e7630a1d8663072e1f930683bb5305f02e130505e12303e25d2303db01c3033e99030316b603008fd9f2ffa16062fec83772fabeabc2f80514f2f7ccec72f7ae3492f73cb732f3549d32eb475a92e78867d2e6e12822e2975112dc6c4f42d9fe9f52d77e00c2d66fd262d5d17fc2d5a540c2d127dbf2d039aee2cdeda8e2cd9f7392ca35b662c8275e82c3cc6a52c08ec0a2bd6687b
  | 7, 6 => 0x3ffae5b73fed874e3fde99633fd476803f87979b3f8650003f691cbe3f4611c33f07849f3eefa88f3ed28a4f3ec96da23e894d733db2b5cf3d87efcc3d58a7573d465ccf3d09ef563ce4d93f3ca341243c9c45863bda47423bc44ef93bbf54d33af0c4f53ad1e1403a8af3ba3a89f6fb3a87b95c3a79b4763a76d6763a70337c3a18504b3a0e5dd739d5d81b39ac08ed395a4878394f7137393d1ed9393b6380392d4a44392c3bf339265a033914218238c258c138b7deeb3864e59638581532382c206b37f0d74737edd7e837e896f437b4511437afb32037a1410d379074c6373600743734615a36e05a6936c5c12036552ff735ebf53035e29fdd359d3bbf
  | 7, 7 => 0x499da4284973bef3494f5a7f494741944919ea72484c63d4483beb1948194bbd47fc4bf947f1890d47d0201c479f860f479b4b6a4792b99e473a293047399645471eaa2146d6eca346aa4f4646a577d3466624eb462f136a460a1cf045f686ab45cf703d458eb8e04574bee6455ad5384521951944fad46b44f9d4a944eb077244e232a544dea56b44cba5e744c59cb8447534ea444a4e8f44322a9c441cc6504405be8043f58058430a88a942ed421f42ca91c342c2c3e142a7263e4267bb2e4265f7eb42595daa42385cd6420a07a041e7129f41d6a6ce41c5c15441a4b98741a19c5e413f29ce413821d140ef155a40d66c0840bd64ff4021dbc4401d1e24
  | 7, 8 => 0x506afed75062f42e505ce1aa50180ad5500f8d5c5002a4e74ff385214feb905b4fa1e5214f7c16044f7c03e24f75d13b4f54ebca4f4b866a4f39ecc54eecc13f4ee66d144ee501a04ee2bc8f4ed7e7244ecd58634e31695f4e2b36b84e2a4e764e206b644e12694d4e07d1434dfba6004df0e2584dc062b04dabcbe44d6076734ce44fd04cda8d214cd350ca4cb375094c9d5ca04c9876044c6efff84c3770e34c1d166a4c04ce9c4be5cbea4bc2d3c34ba82a194b99b54d4b8ff29e4b898e2e4b4bdbda4b38bfda4b1bb75c4b0c93fd4b0abad04afb98124aedda954ad7bf4b4ac2d2454aa3aa8e4a7f689d4a60acf64a184d2349fa08e649b5b463499f5fb8
  | 7, 9 => 0x597f031159225b0e5905831858a1022b589fcbee587aa46e586e656e58238c96581106aa57f5037457ad445b57a584c057a4c97e579978b05796faab56ecd67b56d3282c56ac700f568bfe6f56733d3d56727b8f563672235625ebc355e6821f55cb8d6655b66449557fcfc3554945f95540aee9553a1d2f552e74e1552cdd8b5470068f5460e0a15414af67540ad86553f3f9e753ba289653b3759d532a16a5530c06dd52d7d25952b877c352a8b2c252a632dd5288b43452799f64526f8e13526531f8523bb60451db7f3751cdbc6451c498805178cf1a516ddd40516cccdd5165f2235152fadb513e46605101b34750a04590509f74f45090e4b450881c07
  | 7, 10 => 0x634c4e0f63314f32631579d062ffd15362dc22d262c2e58162b3ca1062b109816271b9d26268e42f624eb956620d9fbe619e5a2f6154eeb0614025746104f0d76096e365605ea42c604ef39d6047369a603aac116035d5246029f055600f92c05fb1fb935fa00d0e5eabfdc75ea342f05e8b24fe5e890a9b5e7db6905e3edb825dfb5c0f5de7eed65dcbb5485dc461945dadeda05d7d79455d7d5bf25ca3db235c797d625c7562555c7150595c50782b5c494c005c1d64ea5c06cd0a5bf4daf05bf3d5755ba86dbe5b96669b5b705f3c5b5459345b4142af5ae66b805ad0874d5ab27d6b5aaa406d5a48be065a388bf459fbff2a59fae09f59e273e75986766b
  | 7, 11 => 0x6ab5a53d6ab0b4656a7a1e8d6a713c946a65b6e56a5c6cd66a4dc7956a46b5306a43ec8e6a2cd3116a2af70e69ea070769cb873669252786690cdf5e6908f3746906a06f68cf483d68cdf3f168abdecf68912bb5688d5df6687df5a4687432dc6864328468512e9e684fc31d683205b16815871568150f60678bc51c6779315c674d2efa6725d6f0671998016701274d66c0116766a46d99669f4c456668253d662bea746622f543661df4ed661896b3660b67d065ed7d6265ddad8965cfc23165c52e4465bffe3365be11ea650eea4b650568ff64e7a75464bcdf376478c016645cffab645be6e6643fd0f0643d8653643376c8642241cb637ecb896376b4c8
  | 7, 12 => 0x72fff0a172f8ef5672df9b817282cf6e7262ea7c723bb19a721436a471954066719500fe717de2cb714faa407143de1970d98b3070d5c63e70b8a7fe708fb308708c974770868e1870657f2f705c9fe1704a802a70050fbd6fc37cc06fbfb6b56fb2cb576f41fcc46f3b9acc6f1c02906ef00d056eeb90406ee6de166edfedd56eae337f6e8b83236e416eea6e2e402a6e21c4f46dea126d6dcec84a6daa6ca86da22ac66d6398fc6d40e8a06d2205ff6ca5fb956ca223d86c8b7dc86c8109446c7bb03a6c76f2e56c6dd70b6c5cf4256c4af91c6c4392976c3453546c00ed3b6bfe6dfa6be974886baa6a356ba379f46b8b6b006b627a1e6b5ffb3a6ad06f50
  | 7, 13 => 0x7cf650e27cd51c417cc2a4a77c6009d17c51d6147c47ddd27c2e91557c0c47aa7bc310d07bbf30fb7b780a247b755e7d7b50a9437b19d7dd7aefa8b47ad03e417ab3687b7aa8e1727aa64ef17a966bae7a6ea8fe7a6315f27a5b11cd7a4ab94379bf92d279839ee379549999794c5f38787cfeae7804c36b77fee95677f4f4ed77d7de6877cd323d7776f49a775f5296775adc9577296147771f7d7e76dc20cb76db608676a7e8ea76780bd3762bf77375d42b9a75c310af7590c60375571be2753886907524462f74e3550074bddbd574b57cc77460111a741b412f7408dd5473c9ba7f73a3485f73815f3f7353ef47733935e073211e9f731e9c42731e3f80
  | 7, 14 => 0x84809b4c847a3e2d84611267842f56ce8415517f83ecb63783c874e583c19ce683a6b0fe837e8ad4834f50318345f3558340458e833ea67c831a0a45830e17bb82fbb57f82e4bc4b82e0141f82cd2baf82cc669682845bf282496b8f823e8d2382171a5b8205adf281ba2bb081b12b1d819b14e08186b53881622191815fd6f4815beeea812331028113c17d80af5e028089cbad803d47028038fc6f8030f7ef800ccebc7fdd96647faeb73f7f9fb82a7f9f9d7f7f9569a17f1b81d37f15158f7ee65d6c7ee600eb7eca6d7f7ec0aad07e67243d7e35533e7e16d53e7dd2df8f7dab1cdf7d54df3c7d53849f7d48df2c7d3c1fa37d1ebf637d1c89ba7cfc888e
  | 7, 15 => 0x8cb9e60b8c8889d48c7a63fd8c7293d28c00a35c8bf005f58bdbebfb8bd65a768bd084208baa31828b9f2d948b7b8b3e8b4e51d78b2cc84a8ab14fd98aae3d4c8a85e99d8a791bf88a417df38a3ab4608a2a644c8a1e44788a1d8ead89dfd4e089d40a1c89b07a6789a2056e898bd11c895cf8428956a3f5893e6aa588f5682288d7bd6e88d10d4b88c8dce588b39214886246948829b12d8822ae6d87df00ff87bc0efc87b7b87f87a3688f8788ed8b874379bb873994de86df16aa8687f856866b8dbe861c880086121b5385fe470a85f88a2a85a04645859926d5858356d285506455854cb60f854a5b2685462726852e4e9e8525d2b384fd8c90849e9572
  | 7, 16 => 0x9637b59f9634d994960566cb95c9269295952c01951e89dc94ed6bda94c61707947ea7da944a394a93ece6dd93d41039937cf74c934f605c9314ca9e930e205a92e183ee92b4397f928cb2b192603da5920e35d491ef3db891ca301b91c385d791ae6ec2918420889147ce129115a32290da707a90d58fe890d4102590d2f30b90873738907ffb3a906cd9f99063d43f901df10b901934588fedfd608fd65f168f62b4668ee96cb88ed3e7068ed356888ecc9eef8e9beb048e721bd68e71fae18e6c3d448e662eba8e345a598e30ab1c8e19f1088de359608ddaf89f8dc34f628d9c112d8d9392868d66d82d8d27605e8cf8229e8cd6768e8cd2dd048cbafd9a
  | 7, 17 => 0x9eaeee7c9e93f9d89e91980c9e6572a19e0d1bf39dd9662c9da1f4c69d7e9c269d6bb1279d5aab8f9d495f559d1ba5c19d07cada9cfafb639cf2a2f89ced7e3b9ce9657e9c9633059c79f54f9c49803b9c389d559c33e5449c1ab28d9bb063b19ba6ff139b7f3c639b3392a69b2fd5219b28fec09b0e4ba69af841739af563099aef50439ad5f3999a90f8a99a5ea3d99a5036859a4a50339a29cb629a08694f9a0683cb99e2b65499c6d5ad99c0e7549977cb2d99139fd398f323dc986fe5fb986a9d539858235d985446649828a64c9805b1a997874f459775c7e8975d9be9972dbb0d96f207179693b98d968333969681267c96719eef96718c6f9658818c
  | 7, 18 => 0xa73e437da73685c5a72753c6a6f8d173a6e25c9da6e11e2ba696b92ba68f5a10a661bc90a6366618a59b5f71a5779f82a56d2cf2a5573c0aa4fbd990a4c5b930a4a9a0d7a44d3d39a44216cba41afeb3a3ffffaea3fa55d9a3caf076a3983594a37d7b59a364007aa352e62fa33dbd12a335c7efa32e0faea3192320a2f9e8b0a2f77c48a286b0cba2850329a281f250a272b4f6a26cabc7a229e637a2276adda1eef376a1cc1f69a18c1288a17fbc40a16d2cf6a15cbca6a118899ca0ee29c9a0b16f6ea094512ea086cbdba071a0d2a06b43c0a04d0634a0440cb5a033b25fa0278c999fdc328f9f9281f29f770ed19f2768a39eeaf6fc9eda14169ecbb635
  | 7, 19 => 0xb137981ab1332c53b1326bbfb089d213b04d41ecb0105834b0075598afc6c2b7afafd62caf878b28af828e46af789054af3cffdcaf1df209aed19405aeacc8deaea8c256aea616afae651e73ae51f448ae37f3c3adec3f70ade18f30ad7b1d10ad7261a1ad6e078dad646990ad4d5e32ad24885cad147067ad006ea8acc0983aac9d0a42ac30828dabe3958aabcc33d6ab3af7b1ab354669ab082809aaba6789aa9f6bf1aa91a04faa667a0daa58711da9ea0e7ca9c42579a9b1a91ba98b5edda987d9eda924ba98a8c17e35a8a4bacfa86c881ba8436bf6a83701fea824468da7d897aca7d1ed68a7cd0d65a7c2c3e4a7bb6ba9a7a953f5a794a5f6a7902214
  | 7, 20 => 0xbbb21dfcbb98e0f3bb59da17bb423434bb2f9153bb248854bab4b223ba970f50ba4f3a70ba392a8eba29c5a4ba0fcedcb9ee7da1b9dafa88b9d95807b9d8adb8b99c45f0b97b30b8b905e3d9b8f9d960b8cec011b8c7de2bb8aab136b8753454b81d6636b7cdb657b7abf11cb7a235bbb785aa79b772f5adb71bb563b7051267b6990f0cb6764b0eb63ebcd7b6347169b62a26d6b626dff8b61beb31b615747db60eb3f9b6094cdfb5ec2021b5bd657fb56050c5b4d6a56bb4d5e2efb4b67edbb4b52e08b49fff9db47a3ea2b377dc05b359e4c3b357c6e6b3516428b27d0642b279da46b2651721b25afb16b217159eb1d84cf0b195fbf4b1478d70b13dcac1
  | 7, 21 => 0xc31e8d49c30781d3c3055853c2e0f430c2da6bb4c29fb517c2936804c27dc05bc25883e6c23eea1ec2205633c215141ac2040ebac1ef37dec1ec1ec5c1e80cefc1d3f2c6c1c6582bc18a17f2c15190b1c150f354c126b8bac0ecfe48c0ddbd9ac07d514fc07b8c9ec0698cddc0581890c03f7d6fc03f7660bffb8a61bfeaa77bbfcd712fbfc7ce36bfad5798bf9c23b7bf57d4e2bf543c90bf30bccabf2bc9cebf1baf7dbf168c14bf15bdc5bf1037c7beedda20be4da411be2039e3be0d3a5fbdb6a1cfbdaf7e02bd9b436fbd7b8d4ebd41dea7bd3c9e37bd1e5e67bd073904bd03098ebd00778ebcaeb024bc6cd6e9bc3f4445bc2dcb59bbd3c3e6bbb7c6b9
  | 7, 22 => 0xcc25657fcc23bef3cc04fe15cbc8d403cb91ab56cb32d9a0cb1d13afcaffe94bcae92406cae88febcabcbf8ccaba6392cab38a4bca8e4e6bca25f963ca22bf49c9ea5918c9bf5ae3c9ac9d64c9684c54c931bc5ac9233818c91faa53c8e58b8dc8ca1f56c862c12bc838f1fdc814fff3c7f9ffebc7db6267c7d4cd5fc7c3c930c7a09fb4c77e24ccc746371ac740d350c704c86bc6cf13d2c6adaf7ec6abf2d6c67fb2fdc65a10fec615bd29c5fda81ec5f50377c5df6476c5d3048cc5a75e66c5295245c4fae84dc4f43e09c4ce771bc4cb22a6c4c9150ac4a29910c46ec33fc4637994c4569ad8c4465b54c42b8eb3c3eeadabc3948c71c3784756c336b948
  | 7, 23 => 0xd4efd4e7d4e9cbb8d4e9a240d4b07472d49ab6edd46395f5d45333c1d445c5d6d42ea174d427fff8d41ba1f0d3fe30cad3f2ed67d387bd7bd372a609d36d3778d3511374d3293cd9d311711fd2eec0c3d2dce827d2b7f3d2d28dec4fd2860448d25820d5d20678f1d204dbadd1f83390d1e9c9a9d1e592afd1c29b77d1c2503ed1c03051d18031fed1182d6ad0f19867d09c6959d07a1787d04d4a02d02646b1d01f14b7d01bae82cfcd92e7cf5c7e97cf34bbe7cf2bcde0cf1c8774cef33f49cee45b5ccecf33aaceb918c7ce8e6f14ce2f596cce263894ce133910ce064427cd7d9df6cd7c6272cd3844f3cd163683ccd07404ccc77024cc487bd6cc3f2246
  | 7, 24 => 0xdd1af7a1dcb9677cdc674ec8db917df3db8d7887db8242d1db7f4af4db3e9e26db231260dafdf39cdae05f2cda8aa9ecda7f4d02da7a705eda79a796da69a4a9da51917cda46c8d9da4187e5da371e6ada2989a5da260fd3d9d877ddd9cbe70ed9c74d92d9a4c119d987838dd97ac3a5d94457b1d8db7550d8da175ad8b196e1d89d2765d87a97a0d85c7b41d82fcbb4d82c48c8d8263f99d8072797d7fa8656d7e25a57d7a62708d7a4f33fd77a7504d755025cd742d921d6fba8a8d6f8a517d6ed7d4dd6e1f73fd6aaf015d68a2539d6893509d6873e78d65fa46dd65d092cd653deafd62b34a4d62a9737d628347ad5ea2eccd5729a7bd550f0b9d548cb4d
  | 7, 25 => 0xe5503bf8e5400272e53c2218e50944dfe500172fe4f90b58e4b63089e494358fe46323f1e4587676e3f18795e3990e59e36ce27ce35d9c85e3380dcae329f155e2eae466e2ea4b0fe2ca61dde298c700e28f35c1e27645f9e2737258e24e73d6e24a4abae22247f9e20e88aae1ffae37e1f675e3e1f2becee1ed7347e180469fe168abf5e1472bb6e12b7b40e125e247e1145203e10d16c2e0f0f0abe0d044f2e0c8cb23e0b513b4e09796cbe04bf752e037035ee028eb1cdfe0e0bddf8b7f5cdf613abfdf4ec898df4cfc48df347f57df261b2edf231c2ddef07735de8af857de846b86de7b1207de1d3feadde1d4daddc6d5d5dd79a4fddd65eeeedd4e0ad1
  | 7, 26 => 0xede01e42edd80389eda1a845ece679b0ecd8598eecd66b0eec9583bfec907bc7ec8ceecdec8816d5ec4fb91cec1ebf8dec1965e1ec10450eebdb6968ebd09253ebcf084feb965f52eb4c8d9ceb2894c8eb003184eaf586e5eaf1ae2aeaeccf72ead6af25eacabc4ceabfcf7ceaaeb5b1eaa1823aea9c501aea723caeea4a79feea47b586ea45f817e9eb780ce9ce2bbfe9c9df8ae9b6eb25e98c14a2e977ef20e950d298e93f667be92fdd94e907b885e89e0df3e863abe9e8243cd0e814e082e7e93dbbe7e45ec8e7d3c7b8e7912b4de77e9ec5e73b2396e68a9cf5e675b20de66cc1e5e62d81b2e5ecc1bee5dbfa78e5c1c768e5bd15b7e5adb02ae55950e6
  | 7, 27 => 0xf6f9cd61f6ec48bdf6c37b45f6b2cdd5f6ac083ef68958aef64f3fcbf648d7f3f6483db9f61fb228f611ac62f6061a6cf58c1178f57ca6ccf53cebb5f51cd6f7f504aaf8f504a548f4f36478f4ed9f82f4d6917df4838cd5f4812eabf466c7ccf45770ecf40e9ce5f3ff5428f3de56a7f3d3f87af3ac75daf3a026fff37035a1f36c4cfef34ee06af33756bcf2bbe51ff29019f5f23789c3f202129ef1dfb7eaf1de7d4af1d15c81f18ca80cf1690be2f168f2d1f1684fc6f167ff98f150f215f13df291f12fa81cf0804683f033f81ef033c1c0efe6df6eefdfbf18efd3dc0defc962aeef55d9c2ef40da0aef134b7deee9dce1ee977151ee13e908edf2a63e
  | 7, 28 => 0xfece5d27fea9691cfe9e0f6ffe91f8cdfe78e532fe5065d0fe4dcbe1fe45f3f4fe340867fdeb1bc4fd6ae598fd287729fd267e7efd18f74ffd03315efcce57fafc9fdf3afc693050fc674350fc635593fc577caefc4f318bfc27e7affbfb73a2fbc052effba4a723fba47d33fb4e6a03fb397091fb1866d8fb05c802faffa81afaf4fb0dfad6c599fac398bffab73422fab47c1ffaadd1dbfa7df9f9fa375345fa306304fa06354cf9fe75b1f9fe6879f9e42316f9acad6ef909e259f8f29ff5f8cc5dcbf8ad9a4ff88f6314f85cdb67f8402eadf8328a7af830af8af7fbdad8f7c9725ff7a81434f77efbf5f778083ef7715dfaf75ced3df72714bef712c908
  | 7, 29 => 0xffdc9350ffdc531bffce0b9dff9698aeff3f163bff2a9f43
  | 8, 0 => 0xc9b57850c8e22330c4275ce0c3765b00c359c1e0c3382bf0c1256550c0c2d820bec2fe60baf37b10b636c280ae73bb40aca57660ab3dc890a6f2ba00a6d03160a1c270d09ea54f0097fbce309787fa40969b65c08e8ab4708320c6d082676e2081d60000758b82a072ee8fc06f8c65406f28f800697c5c5067d0ac20640a8a8062d427b05ec83e805ad804e053731230536905c0535505704ec8d0b0495e24a048b333b0462e5cb045ff93c0459a41b03c0efe403b0233a03af7e69038bcbba03474e69034096e102fe4b1902f017b00264e3e6023f935702141e1801fc167c01d380ce01cc040501b61bb50136c298009f20200088e64b005c48ac0002fecb
  | 8, 1 => 0x19ce66f419b039d219a6a44419a30d121928969518734b771870baa4185bc132183a1b5617bdec2f177cdc661769dce21758e01d1739e57c17223fc716bddd6a16974ddc163241e316023be415a422ca15887434157f2c081553002b151e2b7914e6ddd8141c6c3c13e5cbe613d253a113aec90f136638d7133a298f1324ade4131198ef12e1a7e2129a63bd127db47a1225d94d11ef8f1411ed028811ae4df011a5bb9a117af57b113fd63d110dbdc710d80f231091c72b105b21170febee640fafedc10fa6dcba0fa6aace0f5defdc0f3d0b030f1884d50e2df3310e0ac7bf0dda92540dcb75420d7258c50d629c640d55534a0d09300f0cfb3a880cbc791b
  | 8, 2 => 0x2714538a26fa2e8e26b2e66226871ef8266988a8260afbe825684bdf256278f2254a4cf32540d51924c5668d24512a46241faae123d7dfa923b6710123b5d79c23a8d2f3234e6d75232f1baf232dff0a221b63bd21ad83dc219c89f9213668e820e72c4520bea25f20969f65207963bb204a02df2011c0ce1fc78f7e1fc63bf11fc202921f8e24741f7407dc1f6291dd1f6186e71f0fe1a91eff685c1e8356941e4f268e1e1c02e01d55516e1d4ed0841d107a491cfee3f11cf219421cd7cbd91cbcccd41cb6841e1ca598921c9184271c66f8a91c51b0931c3acdba1c3483d41bb4496e1b8ef7b71b6be99b1af3bcb71a714d5c1a6a8be61a47fa961a167b7b
  | 8, 3 => 0x35826f6d357cd31e352cffa1350dcfed34fc116b34f4e60034ec421c347535df344070f8343ba28233b99e7d33b987f8334fd96d31e5fcb031c2b0ff317a512c31605eab3148bc35313f27063117f9fb306e8341305f02e13033e9902f3c13a62f15f25f2ec04e8f2ebff71b2ea988cf2e9808942e6c38ea2e65e6af2e213d662daa357a2d1fff9d2ce011202cd197892cd037e52c5f5ba42c40a9742c3362922c08120e2be0aecb2b6b5e552b32fe422aa6e4902a6dc1992a1d8b29298024ef29692a9029625f922956aa6c294aa70a290cf43028c422be28785a7b2854021628355d7a28000c8727e23a1127d07af527cc4ad827c4aafa273dd5e0272879e2
  | 8, 4 => 0x3fc13f943f807b8f3f54d3ec3f3db45e3f3568f83f18ebac3eda10bf3ed28a4f3eb485a13e2c57a23e0e74183e0166703df874043db63b843d87efcc3d6243f83d57dec33d465ccf3d35c7273d0d42c93cd311d83cb075153c51cf7d3c5159973c312aff3c130ee03c11454e3c06697e3bc44ef93b8ae0e13b76b3703b277ee53b1ff75e3afc530f3aaacf003a2347b23a0e5dd739c56f69394df9c6393d8340392d4a4439265a033914e5b638d174be38c7938b38c160e438bbcecd387aa06f3851a43538490b5e3826c65738248dcb37edd7e837e896f437939dfd3791bb1b37748af73759b0fc36fccded368be4ac36736ef5362f47ea35eafd8c35959c18
  | 8, 5 => 0x4a770fa24976e3c84962fa15493473eb491642ce49121e0c490ff7cc48f6a4174880573148194bbd47f5cf3747f31c6447f1890d47df6d1f47cba84b479b4b6a477f4f88476e91e34767e1c24729728b471dc70046e61f9d45f7ff9045d76cdb45aa940445a2820c4598a22644f9d4a944e8730e44e81a6e44e4bca744e232a544a2f93e448dd021448cd258442b6de144224d0e43942626438bd949433a06ab42fad6dc42f7f82842c0bdb142a7263e42a61a39428ae1754278fbf2425c81fe4259bd864201827d41f0f98241e372b541c6a3c541b03c594189f7204168cb83413c9dd041330a3040cb239440ac12b4406746364057b245402a66b33ff0e56e
  | 8, 6 => 0x5806a9ca57d9d19157c5166057bea3ea57ad445b576717ae574b9eb4572c3cf356bc9781565fd3e15636722355e6a51855e0e26b55c4800d558a0e7954976a0b54725abc543f5a0f54394bdb542aa3cd53e0f7f253dcd4d753c0165652eeb15852abad1452a8b2c252a4c00e52a07ea1523db5535230208e521aa4e352128c045200f17d51892d0c5126c97850e50b9650bd265950aad10950a16b14508d943e5062f42e500200334fc9120b4fba1c344f845e804f6f39334ee501a04e9ca1cd4e77a1d64e16d4b14dfecbb04dee9c0c4dcca4f04d6076734d0a8d594ccdc2724c5a8a8d4c54e51d4b99b54d4b8419324b7e54fe4ad7bf4b4a7fd9964a7f689d
  | 8, 7 => 0x649b5a71649a7c876497d9cc6485c8b26436cc18642402c5639547ad6352502d62ce076c62b10981628c90476289cbb762642fbc624f608a621b66336218ef7661a91038616845aa60b840236074954e6069a751604b1067600f92c05fd71efb5fc519065f3ceb075f10cacd5edc7b955e5dcebc5e577de65e0eebbf5e0357bb5de771575de681085dda0fdc5dc6304a5da6afb85d565aa75d451d8d5cf930cc5cd8eb5b5cc965bc5c9aab1a5c7e8bb85c3b04d45bf4daf05bc48fba5bab13565b8e50d85b55b6fa5b30c4b95af355645aaa406d5a9b39e95a2ea9c35a25791b59f9345959d896f559879bba59043ee95899041158881bd9585c43f0584672aa
  | 8, 8 => 0x6ef00d056eb8e9886eb318436e3bcd366df83f3c6daa6ca86da76bba6d942d026d7ae6776d6e4f056d6569566d4d31cf6d34cba86cbcaa116c8c1e456c75cd386c6dd70b6c5cf4256c56e7496c09f0f46c0697e06bfb5a8e6bb29be66bac88196b7fdeab6b4f2fea6b4466116b42b8d96b38eebe6b05fd2d6af65a586aec79e76a558cf16a4266946a10bdee69abbfd569933ef5698f809f6973324f696bfbfe691753d768fd18e968eabe5968e27f2568cc7d7968abdecf682e38ef6826e3706812bc09676f472d6738c55566ea402a66e8704566a6e747668b237f666aef996666a1096636be6e65f8f51865ed7d6265b38ca3659dd5c2657145486541b366
  | 8, 9 => 0x7a7857107a25bdaf7998af3e798d684879456d1b793ea34578fef32178dfc1d3789df292786a5fa5785d7799783d1cad7833460c7815d67d77e48fbc77bd8a8a77af2946779d2f9777653a5f775adc95773261ad76cb3bfa76b6bb7a76783edb7609137b7608f93a753f76a4753b37327520245a7512660f74e0f48b74b17eb5747e274d747092ad7463c262745ac2aa7421c6fe73d497db73bafa4273b6c09773678279731e3f80731c67e172e6d0ae72c6d69b727898ab726c261471f1356c71eb9c4a71e316c271d1f3dd71a3d26e719cb86971649e8c7117c37c70d5c63e70c3a41470b8a7fe708896f570827236707fcc986f6137856f3fba506f2d9506
  | 8, 10 => 0x8553510a8547efcd85294c618521dfff84ad407f84a500a0849e95728458bbb38456359f842fbcb283f83d3c83c19ce6837cb696836f9bb883585d198340458e82859f008280693e820bc9be81622191815beeea81478ce38119c1be80a896298075e2668074a0ce804ad1a080426dff7fed0efa7fba27667fb1dc527facfbc07f98f3667f5ea3107f39c0dc7f33d4827f1c8de77eca6d7f7ec0aad07e8202f17e784afd7e1321787dda74e07dd37d647dce07847dab3e7f7d83de6d7d31244a7ce8d3187c9fb36f7c88e2e17c4219467be01a067bc2f1937bac3d537baa48dc7b9cd9617b95da117b6ac6037afc607d7ad03e417aa7d06b7aa51eb37a7d3132
  | 8, 11 => 0x92974a729237cba591f4ad5b91e78af391cd7ff191c1a3dc91ae6ec291ad4cf191616dde90f6e87c90ea588b9086bea19063d43f905534bb903e286b8ebf090a8e71fae18e53a9528e5297e38ddaf89f8dcbe8ee8dade4aa8d27605e8cd9a38b8c80a6cf8c7931838c40eab28c2d81938c2c44368c1967b38bd084208bb64c618baae22f8baa686f8b999d1e8b948ef68b2e97008b2151538b1624028b0c6de98a85e99d8a334a8a8a1998028957eef68956a3f589234f6e88dcf3d288ba222c887a8da58874ad4188742742885e53e087e9b46087cec4428777a5bf876f87a9874751d3863b7d11861f698a85ef9b2385d00cdd85b5fe1385aa691385a04645
  | 8, 12 => 0xa09f0737a094512ea07f6a58a071a0d2a039a0dda0303c2e9fca57c29f51fc7e9edd59419e96a96b9e8559cf9df00ea39dead8ec9de1783d9da1f4c69d9ebedb9d92bebe9d7def3a9cf0ad6b9cdc78079cd1c0409ca0bea69c6a56199c24836b9c1aa1899bf05d9b9be3c1af9be23c5a9b22456e9ad265e19ab368319a95c2ac9a5b24e69a4a50339a4992999a465f289a3b188199690c279935b427991faec398f180ca98ce8df498aa0d18980cedb79809e21f97823faa9743f3f3971f230997198c9f97146e8596a428499680bfcd95febf9e95f3b47d95d8b578955603e2951dc52e95028f0694ba2b8b9466213593d024d393b3b0a9937a988a92f26a8b
  | 8, 13 => 0xae37f3c3ae0828a2ada90f42ad9de8ddad79806ead771e5cad4e2ec2ac26b767ab896928ab866158ab15e03cab032519ab01e554aafab23caade99a3aad809adaa9a885daa611753aa40e17aaa0770f8a9fbf42ca9ed8737a9b017b9a986e509a9187f5ca911288da8f215aaa8f0b6b6a8c17e35a818c5dda7a77b27a79933baa75e147ca75c05d8a7262d59a6ef72ada69474b9a69264aaa67e4b98a6327364a5e11150a5bdd3e4a59cde46a536c01ea50b2a7ba4f94e22a4c5b930a4bc9dbba4354c1ca38c99e0a3674c38a335c7efa2f2fe7aa2de96dda2a9554ca272b4f6a26cabc7a22a5523a1ca04dba19479bda15b3f94a151461ea13cfe91a0dbbb4c
  | 8, 14 => 0xbafcd157bae3bd71bacb8b98bac3b7d0baa03fdbba63bd13ba0fcedcba0df78cb9f9b62fb99c45f0b8faaaa9b8cc576fb89c897bb884093cb7ee72f3b7d5b8d2b6a3d870b68dd1e9b6748299b615747db5fb12bab5e5e840b583e091b56d423bb5647040b4ecd01db47eca3eb4073ee1b3e76d06b3e2bb47b3a28e7eb3a1264fb385e789b3462f17b3311d88b32e06b0b32c30ffb32a467bb2fb2609b2bf8df0b264c8b9b217159eb1dcc42bb1d88b56b160be03b134630eb0bdc282b0b5f44fb08cac6eb0506b23b04d41ecb0338345b000fe5eafea2aeaafb99b13afb92e9caf828e46af064ccbaebe780faea8c256ae9056a1ae83be7fae6e9419ae6e6326
  | 8, 15 => 0xc60a83f9c5d010efc5619111c522e571c4fae84dc4f94da9c4f43e09c4bfe976c4b59df1c48db83ac47cfbaac4789cdcc4487dfac4465b54c441ca65c423fdbbc3f3a7efc3948c71c374086dc33eb8fbc2b46190c2040ebac1f3b1d3c1d3af03c18254a1c13c28fbc118a86fc0dc4785c0d291acc0767496c0581890c050604fbfdae269bfc9043fbfc6a140bfbe7f4abf762384bf74a209bf67fc7cbf4b0a33bf1f469abede7e32bed6d0d7bed21967becefe12be9ab23abe7a2d3dbe5f4f32be3a6710be2a0786be270861bdfe1b49bdb6a1cfbdb5e2b8bda7921ebd3671dfbd20f24bbcf9af54bcd8cef2bc16261bbbd8fd5cbbc30ee2bb62cb71bb248854
  | 8, 16 => 0xd3b0228ad3670d93d32fe24ed31c2728d2b856f1d2b24dc2d2960bd9d2624941d1c7619dd1c2503ed166a199d0f623e0d0e1ab48d0dd81f2d0d9f329d0c376f0d0a62cefd07ab067d07a1787d039d6f1d01bdecccfd176d8cfc00ff9cfa00f99cf5997f8cee49b55ceb84c95ce8a13d3ce8821c6cd416eb1ccb940b2ccb82137cc767c1acc5331d2cbd915e0cbc8d403cbc795b8cba323f1cb657fe8cb4bade5cb4b3de0cb456df5cacf0c23ca68e9cbca64e45fca464b2fca22bf49c9ada6efc94b24a8c9114e44c8fbb0acc8bd9b6bc8aa3724c86ea7e1c863ecd9c7fc9c00c7ce2dc4c7a1cec6c77faef7c6b8c54ec6b07c4ec6adaf7ec6738c88c633e951
  | 8, 17 => 0xde05faadddfc2243ddf76ac5ddba4ae3dda306bbdd84b872dd5ebe0fdd3bbfecdce0cfebdca9067fdc9f585ddc79141ddbf474a5dbf14eb3dba5b45bdb6e0992db567218db34d81adad83359dace5107daa9da22da514801da2989a5d9ec8eeed9e7f2e8d9d79d5cd9c91a02d9ad1ce0d9973b54d978ee12d9735368d906ad7ed8a14b62d87e7f7fd86a1bc3d8283e70d819fe37d8043741d7ee8d09d7db514ad787700bd72badebd70ad9f0d6fba8a8d66c9d4ad65d2d27d6589b09d6560a9dd64196dcd628347ad6128f6ed5dfd4a7d5dcbe3dd5788776d55ae72cd5312454d50b5b2bd4f3b7fcd4b1a816d4a61d91d4386f17d43799a7d3e1292ed3d138fb
  | 8, 18 => 0xe9c16110e9757524e8ddcfc9e8071f8ce8010082e7f43b8be7b16202e71d1baae71504e9e709f652e6e5ef06e6e32207e6c3545ee68a9cf5e65be4f4e65b1678e65859f3e6466259e5e4ca3ae5dfec0ce578dcc9e5732ee5e4f117b0e4dc876ae4849bd2e47d89cee46f690ce46323f1e3ff85ffe3f6aa71e362a314e35a1f23e34b63b6e3380dcae310e216e2d82c96e2ca8c61e2b78cdde2b74b4ee2a3e031e273f793e24cbc60e236bb04e213e5e4e1ed7347e19f4c4be168abf5e0f595e6e0a9ae3ae0a53bbee0405ea9e03fbb9ee03f6b70e0262f33dfdc36ebdfc83041dfb587fedf954443df613abfdf0a183ddf096606def5211bde7d95bede1a834a
  | 8, 19 => 0xf48bfd4ff489117ff42cba8df424de39f418e304f3ac75daf39d169af37b3450f37035a1f339fe58f2da43b6f2c31185f26155bff24a356ef1f63434f1d8ddadf15abfb8f150f215f13df291f102de84f0f592bef0dc6f23f0c095ccf0b841b3f06a2b5df059d3adf042e7e8f033c1c0f0138211efe444b9efc7662def566a9aef15150feee05435ee8ce710ee7ccbaaee3af862ee197f74ee13e908ee03fbe9ee020b1bedfc43caed9dc1b1ed8f4ca4ed6964a5ed1d5fccecd3cc46ec5c414aec3a2824ec06abfdebdb6968ebbbeb06eb768b55eb3ac16beb27942aeb0bfb93eaf3431deae673edea9f776eea97ee80ea7be90bea52d8c3ea424883e9d490a2
  | 8, 20 => 0xffef1781ffcfc8a1ff024ea3ff00bd64fe8cda03fe87977afe82ca5bfe4dcbe1fe1a775afdf711b3fdeb1bc4fdba7e16fd89b5aafd89a782fd03315efccfbcc9fc2c68defc242765fbb39a88fba742b4fb557e15faf1f502fa9b9b8efa793df5fa77d78ef9dd918df96ec4a6f92b6a14f92a919cf918fb9ff8b8c4d2f89da6fef8376d7af7fbdad8f7f0a1a8f7e65623f7c75581f6ecd2f7f69fa519f611ac62f60f9281f5b1ca83f57f0010f539e004f52349e4f51cd6f7f504aaf8f5046735f50388acf4fdb0fff4f26090f4c3a77e
  | 9, 0 => 0xfc2c68def7f0a1a8f15abfb8edfc43cae9d490a2e19f4c4be168abf5dce0cfebdad83359d3b0228ad0c376f0c3948c71c0581890be5f4f32bdb6a1cfbaa03fdbb7d5b8d2afb99b13ada90f42a9fbf42ca59cde46a09f07379cdc780798ce8df490f6e87c8ebf090a8ddaf89f861f698a7afc607d77bd8a8a74e0f48b70b8a7fe5bf4daf05b30c4b95aaa406d58990411565fd3e152a4c00e5230208e4ee501a04e9ca1cd4962fa15438bd9493cb0751537939dfd35959c1833b99e7d3033e9902c5f5ba42a1d8b29260afbe821ad83dc1cf21942151e2b791225d94d11ae4df00dda92540c3765b00baf37b10697c5c5
  | 10, 0 => 0x8ddaf89f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccc0000000000000000aaaaaaaaaaaaaaaa000000000000000055555555555555550000000000000000333333333333333300000000000000000f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ff00000000000000000000ffff0000ffff000000000000000000000000ffffffff
  | 0, 1 => 0xff00ff0000000000ff00ff000000000000ffff0000ffff0000ffff000000000000ffff000000000000ffff0000000000000000ffffffffffffffff0000000000000000ffffffff000000000000000000000000ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f0
  | 0, 2 => 0xaaaaaaaa00000000aaaaaaaa00000000555555555555555555555555000000005555555500000000555555550000000033333333333333333333333300000000333333330000000033333333000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000ff00ff00ff00ff00ff00ff
  | 0, 3 => 0xffff000000000000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ff00ff0000000000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000cccccccccccccccccccccccc00000000cccccccc00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 4 => 0xffffffff00ff00ffffffffff00000000ffffffff0000ffffffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff000000000000ffffffff00000000ff00ff0000000000ffffffff00000000aaaaaaaa00000000ffffffff000000000000000000000000ffff0000ffff0000ffff0000
  | 0, 5 => 0x55550000555500005555000055550000333300003333000033330000333300000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f000000ff000000ff000000ff000000ff00000000ffffffffffffffffffffffff00000000ffffffffffffffff0000000000000000ffffffff55555555ffffffff
  | 0, 6 => 0xffff0000ffff0000ff000000ff000000ffff0000ffff00000000000000000000ffff000000000000ffff000000000000ff000000ff000000ff000000ff000000f0f00000f0f00000f0f00000f0f00000eeee0000eeee0000eeee0000eeee0000cccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa
  | 0, 7 => 0xf000f000f000f000f000f000f000f000f000f000f000f00000000000000000000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffff00000000ffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff00000000ffff0000ffff00ffffff00ffffff0000ffff0000ffff0000ffff0000ffff
  | 0, 8 => 0xfa00fa00fa00fa00fa00fa00fa00fa00f000f000f000f000f000f000f000f000cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa0055005500550055005500550055005500330033003300330033003300330033000f0f0f000f0f0f000f0f0f000f0f0f000f000f0f0f0f0f000f000f0f0f0f0f
  | 0, 9 => 0xff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff000000000000000000ff00ff00f000f000ff00ff00f000f000ff00ff0000000000ff00ff0000000000ff00f000ff00f000ff00f000ff00f000ff000000ff000000ff000000ff0000
  | 0, 10 => 0xffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffff0000ffff0000ff0fff00ff0fff00ff0fff00ff0fff00ff00ffffffffff00ff00ffffffffff00ff00ffff00ff0000ff00ffff00ff0000ff00ff0fff0fff00ff00ff0fff0fff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff00
  | 0, 11 => 0x5ff05ff05ff05ff05ff05ff05ff05ff050505050f0f0f0f050505050f0f0f0f05050505050505050505050505050505030f030f030f030f030f030f030f030f0303333303033333030333330303333303030f0f03030f0f03030f0f03030f0f030303030f0f0f0f030303030f0f0f0f03030303030303030303030303030303
  | 0, 12 => 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f00000f0f00000f0f00000f0f00000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f000f000f000f000f000f000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a05ff05ff0fff0fff05ff05ff0fff0fff
  | 0, 13 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f000000000f0f0f0f00000000
  | 0, 14 => 0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0fffff0f0fffff
  | 0, 15 => 0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0fffff0f0fffff0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0fffffffff
  | 1, 0 => 0x151515151515151515151515151515151111ffff1111ffff1111ffff1111ffff111111113333333311111111333333331111111111111111555555555555555511111111111111113333333333333333111111111111111111111111111111110fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ff00ff00ff00ff0
  | 1, 1 => 0x33333030333330303333303033333030333322223333222233332222333322223333000033330000333300003333000033003300330033003300330033003300303030303030303030303030303030302a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2222222222222222aaaaaaaaaaaaaaaa22222222222222222222222222222222
  | 1, 2 => 0x3333333333333333333333333333333333333333333333333333000033330000333333333333333333003300330033003333333333333333303030303030303033333333333333330000000000000000333333333333000033333333333300003333333300000000333333330000000033333300333333003333330033333300
  | 1, 3 => 0x33333333ffffffff33333333ffffffff33333333cccccccc33333333cccccccc333333333333ffff333333333333ffff3333333333333333ffffffffffffffff3333333333333333cccccccccccccccc33333333333333333f3f3f3f3f3f3f3f333333333333333333ff33ff33ff33ff33333333333333333333ffff3333ffff
  | 1, 4 => 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33ff33ff33ff33ff33ff33ff33ff33ff33cc33cc33cc33cc33cc33cc33cc33cc3333ffff3333ffff3333ffff3333ffff3333cccc3333cccc3333cccc3333cccc3333777733337777333377773333777733333f3f33333f3f33333f3f33333f3f333333ff333333ff333333ff333333ff
  | 1, 5 => 0x555500005555000055550000555500005500550055005500550055005500550050505050f0f0f0f050505050f0f0f0f05050505050505050505050505050505044444444cccccccc44444444cccccccc4444444444444444cccccccccccccccc444444444444444444444444444444443f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f
  | 1, 6 => 0x5555555555555555555500005555000055555555555555555500550055005500555555555555555500000000000000005555555555550000555555555555000055555555000000005555555500000000555555005555550055555500555555005555505055555050555550505555505055554444555544445555444455554444
  | 1, 7 => 0x555555555555ffff555555555555ffff5555555555555555ffffffffffffffff5555555555555555aaaaaaaaaaaaaaaa555555555555555555ff55ff55ff55ff55555555555555555555ffff5555ffff555555555555555555555555ffffffff5555555555555555555555555555555555555555555555555555555500000000
  | 1, 8 => 0x55aa55aa55aa55aa55aa55aa55aa55aa5555ffff5555ffff5555ffff5555ffff5555aaaa5555aaaa5555aaaa5555aaaa5555777755557777555577775555777755555f5f55555f5f55555f5f55555f5f555555ff555555ff555555ff555555ff55555555ffffffff55555555ffffffff55555555aaaaaaaa55555555aaaaaaaa
  | 1, 9 => 0x88880000888800008888000088880000880088008800880088008800880088008080808080808080808080808080808077777777777777777777777777777777666666666666666666666666666666665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a55ff55ff55ff55ff55ff55ff55ff55ff
  | 1, 10 => 0xa0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000a0a00000a0a00000a0a00000a0a00000a000a000a000a000a000a000a000a00099999999999999999999999999999999888888888888888888888888888888888888888888888888000000000000000088888888000000008888888800000000
  | 1, 11 => 0xaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa00aa0000000000aa00aa0000000000aa000000aa000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 1, 12 => 0xaaaa0000aaaa0000aaaa000000000000aaaa0000aaaa0000aa000000aa000000aaaa0000aaaa00000000000000000000aaaa000000000000aaaa000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa88aa88aa88aa55aa55aa55aa55aa55aa55aa55aa55aa22aa22aa22aa22aa22aa22aa22aa22
  | 1, 13 => 0xaaaa8080aaaa8080aaaa8080aaaa8080aaaa5555aaaa5555aaaa5555aaaa5555aaaa2222aaaa2222aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000
  | 1, 14 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaa0000aaaaa0a0aaaa0000aaaaa0a0aaaa0000aaaaa000aaaaa000aaaaa000aaaaa000aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa0000aaaa0000aaaa8888aaaa0000aaaa8888aaaa0000aaaa8800aaaa8800aaaa8800aaaa8800
  | 1, 15 => 0xaaaaaaaa000000000000000000000000aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaa0000aaaaaa00aaaaaa00aa00aa00aa00aa00aaaaaa00aaaa0000aaaaaa00aaaa0000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8
  | 2, 0 => 0xaaaaaaaaaaaa0000aaaaaaaa00000000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa22222222aaaaaaaa00000000aaaaaaaa00000000
  | 2, 1 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 2, 2 => 0xaaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa000000000000aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaaaaaaaaaaaaaaaaa88aa88aa88aa88aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa0000000000aaaaaaaaaaaaaaaaaa000000aa000000
  | 2, 3 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaa88888888aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0
  | 2, 4 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 2, 5 => 0xaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaafafaaaaafafaaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaafafaaaaafaf
  | 2, 6 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb3333333333333333bbbbbbbb33333333bbbbbbbb33333333afafafafafafafafafafafafafafafafafafafaf0f0f0f0fafafafaf0f0f0f0faaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
  | 2, 7 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000c0c0c0c000000000c0c0c0c000000000c0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c000
  | 2, 8 => 0xcc33cc33cc33cc33cc33cc33cc33cc33cc00cc00cccccccccc00cc00cccccccccc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000000000000000cc00cc0000000000cc00cc0000000000cc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
  | 2, 9 => 0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cc000000cc000000cccc0000cccc0000c0c00000c0c00000cccc0000cccc00000000000000000000cccc000000000000cccc000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc88cc88cc88cc44cc44cc44cc44cc44cc44cc44cc44
  | 2, 10 => 0xcccc8800cccc8800cccc8800cccc8800cccc8080cccc8080cccc8080cccc8080cccc4444cccc4444cccc4444cccc4444cccc3333cccc3333cccc3333cccc3333cccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc00cccccc00cccccc00cccccc00cccccc0000cccccccccccc0000cccccccccccc0000cccc0000cccccccccccccccc
  | 2, 11 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc0000cccc0000ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0ccccc0c0cccc0000ccccc0c0cccc0000ccccc000ccccc000ccccc000ccccc000cccc8888cccc8888cccc8888cccc8888cccc8888cccc8888cccc0000cccc0000cccc8888cccc0000cccc8888cccc0000
  | 2, 12 => 0xcccccccc000000000000000000000000ccccccc0ccccccc0ccccccc0ccccccc0cccccc88cccccc88cccccc88cccccc88cccccc00cccccc00cccccc00cccccc00cccccc00cccccc00cccc0000cccc0000cccccc00cccccc00cc00cc00cc00cc00cccccc00cccc0000cccccc00cccc0000ccccc8c8ccccc8c8ccccc8c8ccccc8c8
  | 2, 13 => 0xcccccccccccc8888cccccccccccc8888cccccccccccc0000cccccccccccc0000cccccccccccc0000cccc0000cccc0000cccccccccc00cc00cccccccccc00cc00ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc88888888cccccccc88888888cccccccc33333333cccccccc33333333cccccccc00000000cccccccc00000000
  | 2, 14 => 0xccccccccccccccccc0c0c0c0c0c0c0c0ccccccccccccccccc0c00000c0c00000ccccccccccccccccc000c000c000c000cccccccccccccccc8888888888888888cccccccccccccccc3333333333333333cccccccccccccccc0000000000000000cccccccccccccc00cccccccccccccc00ccccccccccccc0c0ccccccccccccc0c0
  | 2, 15 => 0xccccccccccccccccccccc0c0ccccc0c0cccccccccccccccccccc8888cccc8888cccccccccccccccccccc0000cccc0000ccccccccccccccccccc0ccc0ccc0ccc0cccccccccccccccccc88cc88cc88cc88cccccccccccccccccc00cc00cc00cc00cccccccccccccccccc000000cc000000ccccccccccccccccc8c8c8c8c8c8c8c8
  | 3, 0 => 0xccccccccccccccccccffccffccffccffccccccccccccccccccccffffccccffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000cccccccccccccccccccccccccc00cc00ccccccccccccccccccccccccc0c0c0c0cccccccccccccccccccccccc00000000cccccccccccccccccccccc00cccccc00
  | 3, 1 => 0xcccceeeecccceeeecccceeeecccceeeeccccddddccccddddccccddddccccddddcccccfcfcccccfcfcccccfcfcccccfcfccccccffccccccffccccccffccccccffccccccccffffffffccccccccffffffffccccccccccccffffccccccccccccffffccccccccccccccccffffffffffffffffcccccccccccccccccfcfcfcfcfcfcfcf
  | 3, 2 => 0xccffccffccffccffccffccffccffccffccffccffccccccccccffccffcccccccccceecceecceecceecceecceecceecceeccccffffccccffffccccffffccccffffccccffffccccffffccccccccccccccccccccffffccccccccccccffffccccccccccccffccccccffccccccffccccccffccccccfcfcccccfcfcccccfcfcccccfcfc
  | 3, 3 => 0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0dddddddddddddddddddddddddddddddddddddddddddddddd5555555555555555d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccccccfcfcfcfcccccccccececececececececececececececece
  | 3, 4 => 0xececececececececccccccccccccccccececececccccccccececececcccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaaeaeac0c0eaeac0c0eaeac0c0eaeac0c0eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeaea0000eaea0000eaea0000eaea0000
  | 3, 5 => 0xeeee0000cccc0000eeee0000cccc0000eecceecceecceecceecceecceecceecceecceecceecceecccccccccccccccccceecceecccccccccceecceecccccccccceeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaee00ee00ee00ee00ee00ee00ee00ee00ecececececececececececececececec
  | 3, 6 => 0xeeeeaaaaeeeeaaaacccc0000cccc0000eeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaeeeeaaaacccc0000eeeeaaaacccc0000eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000cccc0000eeee0000eeee0000eaea0000eaea0000eeee0000eeee0000cccc0000cccc0000eeee0000eeee0000aaaa0000aaaa0000
  | 3, 7 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeee00000000eeeeeeee00000000eeeecccceeeecccceeeecccceeeecccceeeecccceeeecccccccccccccccccccceeeecccceeeeccccaaaa0000aaaa0000eeeecccccccccccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
  | 3, 8 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeecccccccceeeeeeeecccccccceeeeeeeecccccccccccccccccccccccc
  | 3, 9 => 0xf000f000f000f000ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f0f000f000f000f000f000f000f000f000f000f000f000f000f0000000f0000000f000f000f000f000c000c000c000c000f000f000f000f0000000000000000000f000f00000000000f000f00000000000f0000000f0000000f0000000f0000000
  | 3, 10 => 0xf0a0f0a0f000f000f0a0f0a0f000f000f0a0f000f0a0f000f0a0f000f0a0f000f080f080f080f080f080f080f080f080f050f050f050f050f050f050f050f050f030f030f030f030f030f030f030f030f00ff00ff00ff00ff00ff00ff00ff00ff000f0f0f000f0f0f000f0f0f000f0f0f000f000f0f0f0f0f000f000f0f0f0f0
  | 3, 11 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f000f000f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0f0c0f0c0f000f000f0c0f0c0f000f000f0c0f000f0c0f000f0c0f000f0c0f000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f000f000
  | 3, 12 => 0xf0f0f000f000f000f0f0f000f000f000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f00000f0f000000000000000000000f0f0000000000000f0f0000000000000
  | 3, 13 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000000000000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f00000f0f00000f0f0f000f0f0f000f000f000f000f000
  | 3, 14 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0f000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f000f000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 3, 15 => 0xf0f0f0f0f0f0f0f0f0000000f0000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0c0c00000c0c00000f0f0f0f0f0f0f0f0c000c000c000c000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00000000000000000
  | 4, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f000f000f000f000
  | 4, 1 => 0xf0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0
  | 4, 2 => 0xf0faf0faf0faf0faf0faf0faf0faf0faf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 4, 3 => 0xf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
  | 4, 4 => 0xfaaafaaafaaafaaaaaaaaaaaaaaaaaaafaaafaaaf000f000faaafaaaf000f000fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00f000f000fa00fa00f000f000fa00f000fa00f000fa00f000fa00f000fa00f000f000f000fa00f000f000f000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0
  | 4, 5 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0f0f0f0f0fafaf0f0f0f0f0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaafafaaaaafafa0000fafa0000fafa0000fafa0000faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0f0f0f0f0faf0faf0f0f0f0f0faaafaaafaaafaaafaaafaaafaaafaaa
  | 4, 6 => 0xfafafafafafafafaf0f0f0f0f0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaf0f0f0f0f0f0f0f0f0f0f0f0fafafafaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaaaaaaaaaaaaaaaaafafafafa00000000fafafafa00000000
  | 4, 7 => 0xfcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0fcfcccccfcfcccccfcfcccccfcfcccccfcfc0000fcfc0000fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccfc00fc00fc00fc00fc00fc00fc00fc00fafafafafafafafafafafafafafafafa
  | 4, 8 => 0xfcfcfcfcfcfcfcfcccccccccccccccccfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0fcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfcccccccccccccccccccccccccfcfcfcfc00000000fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 4, 9 => 0xff000000ff000000ff000000ff000000ff000000ff0000000000000000000000ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefefefe0000fefe0000fefe0000fefe0000fe00fe00fe00fe00fe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0
  | 4, 10 => 0xff00f000ff00f000ff00f000ff00f000ff00f000ff00f000ff000000ff000000ff00f000f000f000ff00f000f000f000ff00cc00ff00cc00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff00aa00ff0000ffff0000ffff0000ffff0000ffff000000ffff0000ff000000ffff0000ff000000ff00ff00ff000000ff00ff00
  | 4, 11 => 0xff00ff00f000f000f000f000f000f000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000ff00ffff00ff0000000000ff00ff0000000000ff00ff00000000000000000000000000ff00fc00ff00fc00ff00fc00ff00fc00ff00fa00ff00fa00ff00fa00ff00fa00
  | 4, 12 => 0xff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff000000000000000000ff00ff00ff00f000ff00ff00ff00f000ff00ff00ff000000ff00ff00ff000000ff00ff00fc00fc00ff00ff00fc00fc00ff00ff00fa00fa00ff00ff00fa00fa00ff00ff00f000f000ff00ff00f000f000ff00ff00f000f000fa00fa00f000f000
  | 4, 13 => 0xff00ff00ff00ff00ff00cc00ff00cc00ff00ff00ff00ff00ff00aa00ff00aa00ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00fa00fa00fa00fa00ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00ee00ee00ee00ee00ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00aa00aa00aa00aa00
  | 4, 14 => 0xff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00ff00ff00f000f000ff00ff00ff00ff00ff00ff00cc00cc00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff00f000ff00f000
  | 4, 15 => 0xff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0000000000000000ff05ff05ff05ff05ff05ff05ff05ff05ff00ffffff00ffffff00ffffff00ffffff00ffffff00ff00ff00ffffff00ff00ff00ff0fff00ff0fff00ff0fff00ff0fff00ff00ffffffffff00ff00ffffffffff00ff00ff0fff0fff00ff00ff0fff0f
  | 5, 0 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaa0000ffaa0000ffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff88ff88ff88ff88ff55ff55ff55ff55ff55ff55ff55ff55ff33ff33ff33ff33ff33ff33ff33ff33ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00ff00ff00ff00
  | 5, 1 => 0xffaaffaaffaaffaa0000000000000000ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ff00ff00ff00ff00ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaa00000000ffaaffaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ff00ff00
  | 5, 2 => 0xffccff00ffccff00ffccff00ffccff00ffccff00ffccff00ff00ff00ff00ff00ffccccccffccccccffccccccffccccccffcc0000ffcc0000ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 5, 3 => 0xffccffccffccffccff00ff00ff00ff00ffccffccffccffccccccccccccccccccffccffccffccffcc0000000000000000ffccffccff00ff00ffccffccff00ff00ffccffccff00ff00ff00ff00ff00ff00ffccffccccccccccffccffccccccccccffccffccccccccccccccccccccccccccffccffcc00000000ffccffcc00000000
  | 5, 4 => 0xfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff000000000fff0fff000000000fff0ff00fff0ff00fff0ff00fff0ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff00000fff00000fff00000fff00000ffeeffeeffeeffeeffeeffeeffeeffeeffee0000ffee0000ffee0000ffee0000ffccffccffccffccffccffccffccffcc
  | 5, 5 => 0xfffafffafffafffafffafffafffafffafff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff00000000000000000fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0ff00ff00ff00ff00ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 5, 6 => 0xffff0000cccc0000ffff0000cccc0000ffff0000cccc0000cccc0000cccc0000ffff0000aaaa0000ffff0000aaaa0000ffff0000aaaa0000aaaa0000aaaa0000ffff00000000ffffffff00000000ffffffff000000000000ffff000000000000ffff0000000000000000000000000000fffcfffcfffcfffcfffcfffcfffcfffc
  | 5, 7 => 0xffff0000ffff0000eeee0000eeee0000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff00000000ffff0000ffffffff0000ffff00000000000000000000ffff0000ff000000ffff0000ff000000ffff0000f0f00000ffff0000f0f00000ffff0000eeee0000ffff0000eeee0000
  | 5, 8 => 0xffff0000ffff0000ffff0000cccc0000ffff0000ffff0000ffff000000000000ffff0000ffff0000fff00000fff00000ffff0000ffff0000ffcc0000ffcc0000ffff0000ffff0000ffaa0000ffaa0000ffff0000ffff0000ff000000ff000000ffff0000ffff0000fafa0000fafa0000ffff0000ffff0000f0f00000f0f00000
  | 5, 9 => 0xffff00ffffff00ffffff00ffffff00ffffff00ffffff0000ffff00ffffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffffffffffffffffffff0000ffff0000ffff00ffffff00ffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff000000ffff0000ffff0000ffff0000f0f00000
  | 5, 10 => 0xffffaaaa00000000ffffaaaa00000000ffffaa00ffffaa00ffffaa00ffffaa00ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff8888ffff8888ffff8888ffff8888ffff5555ffff5555ffff5555ffff5555ffff3333ffff3333ffff3333ffff3333ffff1111ffff1111ffff1111ffff1111ffff0f0fffff0f0fffff0f0fffff0f0f
  | 5, 11 => 0xffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000ffffaaaaffff0000ffffaaaaffff0000ffffaaaaffff0000ffff0000ffff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 5, 12 => 0xffffccccffffcccc0000000000000000ffffccccffff0000ffffccccffff0000ffffccccffff0000ffff0000ffff0000ffffccccccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffcccc00000000ffffcccc00000000ffffcc00ffffcc00ffffcc00ffffcc00ffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 5, 13 => 0xfffff0f000000000fffff0f000000000fffff000fffff000fffff000fffff000fffff000fffff000ffff0000ffff0000fffff000fffff0000000000000000000ffffeeeeffffeeeeffffeeeeffffeeeeffffccccffffccccffffccccffffccccffffccccffffccccffff0000ffff0000ffffccccffffcccccccccccccccccccc
  | 5, 14 => 0xfffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffff0f0ffff0000fffff0f0ffff0000fffff0f0ffff0000ffff0000ffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 5, 15 => 0xffffff00ffffff000000000000000000ffffff00ffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000ffffff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ffffff0000000000ffffff0000000000fffffcfcfffffcfcfffffcfcfffffcfcfffffafafffffafafffffafafffffafa
  | 6, 0 => 0xffffffff0000000000000000ffffffffffffffff000000000000000000000000fffffff0fffffff0fffffff0fffffff0ffffffccffffffccffffffccffffffccffffffaaffffffaaffffffaaffffffaaffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00
  | 6, 1 => 0xffffffff00000000ff00000000000000ffffffff00000000fafafafa00000000ffffffff00000000f0f0f0f000000000ffffffff00000000eeeeeeee00000000ffffffff00000000cccccccc00000000ffffffff00000000aaaaaaaa00000000ffffffff00000000aaaa000000000000ffffffff00000000aa00aa0000000000
  | 6, 2 => 0xffffffff00000000fffff0f000000000ffffffff00000000ffffcccc00000000ffffffff00000000ffffaaaa00000000ffffffff00000000ffff000000000000ffffffff00000000fff0fff000000000ffffffff00000000ffccffcc00000000ffffffff00000000ffaaffaa00000000ffffffff00000000ff00ff0000000000
  | 6, 3 => 0xffffffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff0000ffffffffffff00000000ffffffffffffffffffffffff00000000ffffffff55555555ffffffff00000000ffffffff00ff00ffffffffff00000000ffffffff0000ffffffffffff00000000ffffffff00000000ffffffff00000000ffffff0000000000
  | 6, 4 => 0xffffffff555555555555555555555555ffffffff33333333ffffffff33333333ffffffff333333333333333333333333ffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0000000000000000ffffffff00ff00ffffffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff
  | 6, 5 => 0xffffffffaaaaaaaa0000000000000000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffff00000000ffffffffaaaa0000aaaa0000aaaa0000ffffffffaa00aa00ffffffffaa00aa00ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff88888888ffffffff88888888ffffffff55555555ffffffff55555555
  | 6, 6 => 0xffffffffcccc0000cccc0000cccc0000ffffffffcc00cc00ffffffffcc00cc00ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc0c00000ffffffffc0c00000ffffffffc000c000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 6, 7 => 0xffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffffffccccccccffffffffccccccccffffffffccccccccffffffff00000000ffffffffcccccccceeeeeeeeccccccccffffffffccccccccccccccccccccccccffffffffcccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000ffffffffcccc0000ffffffff00000000
  | 6, 8 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000fffffffff0f00000fffffffff0f00000fffffffff000f000fffffffff000f000fffffffff000f000ffffffff00000000fffffffff000f000f000f000f000f000ffffffffeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeeecccccccccccccccc
  | 6, 9 => 0xffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff000000000000000000ffffffffff000000ffffffffff000000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffafafafafffffffffafafafafffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0fafafafaf0f0f0f0
  | 6, 10 => 0xffffffffffff0000ffffffff00000000ffffffffffff0000ffff0000ffff0000ffffffffffff00000000000000000000fffffffffff0fff0fffffffffff0fff0ffffffffffccffccffffffffffccffccffffffffffaaffaaffffffffffaaffaaffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000
  | 6, 11 => 0xffffffffffffffff0000000000000000ffffffffffffff00ffffffffffffff00ffffffffffffff000000000000000000fffffffffffff0f0fffffffffffff0f0fffffffffffff0f00000000000000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffffffffff0000ffffffffffff0000
  | 6, 12 => 0xffffffffffffffff2222222222222222ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f00000000ffffffffffffffff0a0a0a0a0a0a0a0affffffffffffffff0303030303030303ffffffffffffffff00ff00ff00ff00ffffffffffffffffff0000ffff0000ffffffffffffffffffff00000000ffffffff
  | 6, 13 => 0xffffffffffffffffaaaa000000000000ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffaa00aa0000000000ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff5555555555555555ffffffffffffffff3333333333333333ffffffffffffffff3333333300000000
  | 6, 14 => 0xffffffffffffffffccccccccccccccccffffffffffffffffcccccccc00000000ffffffffffffffffcccc0000cccc0000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaaa0000aaaa0000
  | 6, 15 => 0xffffffffffffffffff000000ff000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffffafafafafafafafafffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f000000000fffffffffffffffff0f00000f0f00000fffffffffffffffff000f000f000f000ffffffffffffffffeeeeeeeeeeeeeeee
  | 7, 0 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffffffffffff0000ffff0000ffffffffffffffffffff000000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffccffccffccffccffffffffffffffffffaaffaaffaaffaaffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff0000000000
  | 7, 1 => 0xffffffffffffffffffffffffff00ff00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffccccccccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffff00000000ffffffffffffffffffffff00ffffff00fffffffffffffffffffff0f0fffff0f0ffffffffffffffffffffccccffffcccc
  | 7, 2 => 0xffffffffffffffffffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xd7f198914f3a175fc41cd53ce85d7f197354f39975fc66246d1855d7f198894f3a175fc65cd538e65
  | 6, 0, 0 => 0x35face7582d8547db5fc667582d4f3a03f7003199d60b3a0a4031800d7f10b29cd47c9760035fc66ca6151f181800d7f199d60b6d0cf6d7f19b2a757498547dc00d7f199d63453ce860035fc66517358547d800d7f199d5cd53cf3600319b2a7582d85435800d771993e0b6151f60035fc662582db4615800d57199b60b6151f60035fc667553ce8205800c66ca82d8547c506
  | 6, 0, 1 => 0x35fc667582db347d800d7f197354f3a0de60036bd7f199d60b6d1800d7f199d5fc53ce860035fc66ca9818547d800c66c27358547c0c60035fc665b7354f3a1800d7f199d5de53ce860035fcb3199d60b53d800d7f19b09cd47c9760035fb2a5c82d8547d800d7e0b53ce81382560035fc66753a0a41bd800d7f13b29cd6151f60035fc667582d4f3bd800c42ca7358547c0c6
  | 6, 0, 2 => 0x35fc42c27358547d800d7f198960b53ce86003199d60b6d0d2031800d7f197354f3a0db60035fc667582d4d3a1800d7f19b2a7582cd360035fc667582d4f3cd800c66ca8918547c0c60035fc66758bd4f355800d7e7582d4f3182560035fc66ca8911f25d800d7f199d54f3a06360035fb2a0b6151f14d800d7f199d63f53ce860035fc667582db053d800d7eca73585448256
  | 6, 0, 3 => 0x35fc66c27354f47d800d7f197354f3a04e60035fc667582d4f3c9800d7f10b29cd53d1f60035fc66757cd4f3a1800c66bc9d60b6151f60035fc66ca73585451800d7f199d60b6d4e8600370c667582d4f395800d7f1982d4f3184e60035fb2a7582d1f279800d7f199d5b43486f60035fc66ca73585441800d7f32b2a246150060035f9d5cd53ce8095800d7f1973585448386
  | 6, 0, 4 => 0x35fc66ca8914f47d800d7f199d5cd53cc6600319b2a7582d852f5800d7f198714f3a04e60035fd465b82d4f3a1800c667582d8547c3a60035fd3f1982d4f3a1800d7f399d60b52ce860035fc267582d4f3a1800d7f19ab9cd53ce860035fc667582d853b9800c66ca9d5f96151f60035fc66ca82d85385800d7f199d5d953ce860035fc66ca7498547d800d7f42b2a5b6151f6
  | 6, 0, 5 => 0x35fc66ca889853a1800d7f19b2a247051f6003199d60b53cf3031800d7eca9d60b6150260035fc662382d4f3a1800d7f19b29cd614fa60035fc660b53ce8139800c66ca9d58547c7360035fc66ca985a5615800d7f19b2a7582ccb60035fc666d82d4f3a1800d7f19a260b53cdb60035fc667582d4f419800d7e7582d4f3a02560035fc66757f5b447d800d7f199d60b538e86
  | 6, 0, 6 => 0x35fc66757354f3a1800c66ca9d60b47c9b60035fb2a757bd8547d800d7f10b29cd614b960035fc660b568e8139800d7f47c667553ce860035fc667582d573a1800d7f19b09cd5e91f60035fc667582d4f319800d7f2d9d60b53ce860035fc42ca7357a47d800c52bb9b60b6151f60035fb29cd614df095800d7f199d54f3cc6f60035fc66ca73585449800d7e7582d5a3a0256
  | 6, 0, 7 => 0x27582d4f3a025031800df3199d5f853ce860035fc66757594f3a1800d7f199d60b538e660035fc66758714f3a1800d7f199d60b568c660035fc42ca6151f205800d7f19b2a0b47ca560035fc667582db4339800d7f199d5e46151f60035fc667582db3469800d7f19b29cd614e6600381c666682d4f3a1800dd7199d60b530e860035fc66c2735852e5800d7f19b29cd614bc6
  | 6, 0, 8 => 0x35fc66ca9d585365800d7f199d62e53ce860031982d4f3a04e031800d7f10b29cd614e860035fc667582d4f3c5800d7e7582d8547c3c60035fc667582cf3291800d7eca9d58547c7760035fb2a7582d6947d800d7e7553ce81bc2560035fc66757355a3a1800b2a7582d8547c2960035fc66c26151f205800d7f19b2a0b51d1f60035fc66b69d60b3a1800d7f19b2a24614b96
  | 6, 0, 9 => 0x35fc667582ce8289800d7f0ab2a7582dc460035fc667582da053d800c66ca735854480c60035fc667582db4505800d7eca7358547c2760035fc66ca7351225d800d7f0fb29cd6151f60035fc654f3a06f139800d7f0ab2a606151f60035fc667582db4439800d7f19b09cd614e860035fc6675901393a1800d7f19a220b53ce860035fc667582d4f3a1800d7f199d60b6d0cc6
  | 6, 0, 10 => 0x35fc667582d583a1800d7f10b29cd6151260035f9d60b3a0a4095800d7f19b2a75614c960035fc66ca7358537d800c66757354f3a00c60035fb2a7582d85301800d7f19b15cd6151f60035fc667582d5a3a1800d7f149d60b53ce860035fc667553cc61bd800d7f2e9d60b53ce460035fc667582dba53d800c667582d4f3180c60035fc66ca891853a1800d7f199d5ea53ce86
  | 6, 0, 11 => 0x35fc66757f54f3a1800d7f10b29f36151f60035fc66ca9857747d800d7f4a9d5ee53ce860035fc66758014f3a1800d7ec27358547c2560034ec66c282d8547d800e0306b29cd6151f60035fc66c273585449800d7f199d60b6c4e860035fc66756151f1f1800d7f19a5e0b508e860035fc667582db2615800d7f199d60b564e860035fc667582daf3a1800dbb19b29cd6150c6
  | 6, 0, 12 => 0x35fc66ca735c4379800d7f199d60b53cf060035fb2a246151f095800d7f37c667582ce860035fc664f7354f3a1800d7f199d60b53ce760035fc66ca7354f449800d7f1994a0b6151f60035fc66c27cd8547d800d7f107358547c3860035fc667582d563a1800d7f199d60b614c560035fc667582d6d419800d7f19b2a2471d8560035fc66ca9d5fd70d800d7f1982ce82904e6
  | 6, 0, 13 => 0x35fc36ca9858547d800d7f199d60b53cc4600381d7f197354f3a1800d7f199d60b6d17460035fc660b6d0d2139800d7f198918547c3860035fc6675734e8291800d7f199d60b3488660035fc667553ce81bd800d7f199d60b318a460035fc667580d4f3a1800d7f19b09cd614e660035fc667582d4f399800c667582d4f3a00c60035fc66ca8898547d800d7e7582db4348256
  | 6, 0, 14 => 0x319b2a7582d7347d800d7f0a9d60b6d18560035fc42ca7c98547d800d7f19b2a754fd1f60035fc66ca82d8531d800d7f199d55a3a06f600319b2a6782d8547d800d7f19b2a7547ca760035fc667582db73a1800c667582d5a3a00c60035f945cd6151f095800d7f199d60b6894f60035fcd27582d4f3a1800d7f109d60b53ce8600314aee7580d8547d800d7f19a5a0b53ce86
  | 6, 0, 15 => 0x35fc66c27358547d800d7f199d62d53ce860037fc66bb7358547d800d7f1982d8547c5660035fc42ca7358547d800d7f08b29cd6151f60035fc667582d5447d800d7f199d5da53ce860035fc667582ce8291800d7f19b29cd5e91260035fc66b49d60b53d800d7f199d5cd6d0d260035fc667582db25dd800d7f19b29cd61511600310b0a6682d8547d800d7f389d60b53ce86
  | 6, 1, 0 => 0x35fc65cd6d185379800d7f0a9d60b53ce860035fc667582db440d800d7f199d60b6d0d260035fc65cd6151f0e5800d7f1982d4f3cc4e60035fc66ca8918547d800d7f19b2985448816003199d54f3a06f031800d7f199d60b47ca360035fc665782d4f3a1800d7f199d60b5b4e860035f9d60b53cf3095800c1eca9d60b6151f60035fc666182d4f3a1800d7f199d6346d1856
  | 6, 1, 1 => 0x38bc1a7582d4f3a1b6fd7f2eb2a7582d8570035fc66c27354e47d800d7f19b298547c806
  | 7, 0, 0 => 0x38bc1aca9d60b6151f700319b2a7582d853cc0c70035fc66caa0e0b614ae70035fd62b29d60b5b91f700372c66ca9d5cd6150c70035fc66ca9d60053d1f70035fc667582d4f3a0b970035fcf319b2a7582d1f70035fc66ca9d60b54d1f70035fc66ca82d7d47c4e70035fc66ca9d60b3809770035fc42ca9d60b47c9770035fc66ca979cd6151f70035fc66ca9d5f76151f70035fc66ca9d60b3cc9770035fd0b19b2a756151f7
  | 7, 0, 1 => 0x35fc66bb9b60b6151f70035fc66ca9d5d06151f70035fc66ca9ce0b6151f70035fc66ca82d1f2344e70035fc4eca9d60b6151f700310b2a7582d8547c0c70035fc66ca986386151f70035fcc2ca9d60b6150070035fc66ca9d60b5ed1f70035fd2aca9d5ee53d1f70035fc66ee9d5c86151f70035fb2a757658547c25700375d7f199d60b53ce870035fc66f795de26151f70035fc667582d7d47c3870035fc66ca9d60b614bf7
  | 7, 0, 2 => 0x35fc66ca7cd8547c4e70035fc66c29d60b47c9770035fc66caa058547c637d7f19b2a6d82d8547c6f80035fc66ca9d5853cc6f70035fc66ca9d61c614b970035fb2a7582cb925c2570035fc667582d1f2343870035fc66ca82d854204e70035fc66ca82d1f2904e70035fb2aae7358547c2570035fcfaca9d60b47c9f70035fc66ca9d61b6151f70035fc66ca9d5fd53d1f7d975fc66ca9d60b6151f80035fcfaca9d60b5a11f7
  | 7, 0, 3 => 0x370c66ca9d60b6150c7002ca9d60b614b90940c70037cc66ca9d5f8614b970035fc660b6511f1383870035fc66b89d60b6151f70035fc66757cd8547c3870035fc66ca9d60b70d4570035fc667582d4f514e870035fc42ca9d58547c6f70035fc66ca9d58547c8170035fc667582d854203870035fc667582d1f2903870035fc66ca9d6494f11f70035fc667596e0b53ce870035fc66ca9d58547c6e70035fd0319b2a7582d1f7
  | 7, 0, 4 => 0x372d7f19b2a7582dc470035fc66ea9d60b53cb970035fc66ca82d853f04e70035fc66ca9d60b614b270035fc66caaa60b6151f700319b0a7582d8547c0c70035fd2319b2a756151f70035fd47199d60b53ce87d7f19b2a758718547c3f80035fd3eca82d8547c2570035fc66ca9d60b47c9470035fc66ca871cd6151f70035fc66bd9d60b53d1f70035fc66ca98a0b6151f70035fc0a4f82d8547c2570035fc66ca9d60b5591f7
  | 7, 0, 5 => 0x35bc66ca9d60b6151f70035fb2a7582d85448257d7f55c667593e0b6151f80035fc667582d4f3a0de70035fc66ca9d60b70d4f70035fc66ca9d60b614c670035fcef19b2a7582cb970035fc6700b29cd6151f70035fc66c29d58547c6f700319b2a7582dc73480c70035fb2a1c6151f1382570035fcb6ca9d60b614e870035fc66ca9d60b5e91f70035fb2a75614b91bc2570035fc65cd6151f1383870035fc667582d853f0387
  | 7, 0, 6 => 0x35fc66757658547c3870035fd2aca985ee6151f70035fc66ff93e0b6151f70035fc66ca9d60b6150770035fc66ca9d60b5fd1f70035fc66ca9d60b650e870035fc667582d854a83870035fc66ca9d5c73486f700381d7f10b29cd6151f70035fc66ca7658547c4e70035fc66caa2e7582d85700369c66ca9d60b47c9370035fcdf19b2a7582d1f70035fd1f19b2a75614e870035fc66ca93dcd53d1f70035fc66ca9d60b47c997
  | 7, 0, 7 => 0x319b2a7582d4f47c0c70035fc66ca82d8547c5570035fb2a7582d852bc2570035fc66ca895cd6151f70035fc667582cb925c3870035fc66ca9d5cd614e870035fc66ca9d60b6918570035fc66ae7358547c3870035fc66ca9d6346151f70035fb2a7582d3d47c25700319b2a7582d6447c0c70035fc66ca82cb925c4e70035fc667582d8547c2070035fc66ca9d60b60d1f70035fb2a7582d5f47c2570035fc667582d853a0a47
  | 7, 0, 8 => 0x379c66ca9d5ca6151f70035fc66ca9d60b614f770035fc66ca9d60b7111f70035fc66ca9660b6151f70035fc66ca9d60b614b970035fc66ca9d56447c6f70035fc66ca9d60b614ed700381d7f19b09cd6151f70035fc66ca9d60b6151d7d7f19b2a8082d8547c6a800319b2a0b614b91380c70035fc66ca9d58547c6c70035fc66ee93e0b6151f70035fc66ca9d60b4689770035fc66ca8718547c4670035fd12ca9d5c96151f7
  | 7, 0, 9 => 0x35fc66ca9d5d16151f70035fc66ca9d54f47c6f700319b2a7582d854680c70035fc66ca9d58547c6770035fc667582d2f25c3870035fb2a7582d5147c2570035fd3f1982d8547c3870035fc66ca9d60b5f51670035fc667582db853ce87003199d60b614b90e00c70035fc670282d8547c5770035fc66ca8e225614d8700381c66ca82d8547c5170035fc66ca9d6046151f70035fc66ca9d60353d1f70035fc66ca9d60b5991f7
  | 7, 0, 10 => 0x35fcc30ab2a7582d8570035fc667582d854b83870035fc66ca9d58547c7070035fb2a6d82d8547c2570035fd465b82d8547c3870035fccaca9d60b53d0070035fc66ca9d60b6152f70035fc66758e20b53ce87d7f19b2a7582d8547c3f80035fc66ca9d62782d8570035fc66ca9d60b6ed1f70035fc66ca9d5cd5f51f70035fc66ca614b91bc4e70035fc667c7358547c3870035fc66ca9d60b614b770035f9d60b6d18547c257
  | 7, 0, 11 => 0xd7f19b2a7f9d60b6151f80035fc32ca9d60b6151f70035fc42c29d60b6151f7d7f19b2a757358547c6a80035fc66ca9d5cd47c8d70035fc66ca9aa0b6151f70037cc66ca9d58547c74700386c66bb9d60b53d1f70035fc66ca82d854484e70035fc66ca9d5854686f70035fc667582d4f3a0db700381c66ca99a0b614e870035fc661c6151f1383870035fc667582d1f2908d7003199d60b6152f0e00c70035fc6675614b91bc387
  | 7, 0, 12 => 0x35fc66ca82d5f47c4e70035f9d60b6151f0e02570035fc66ca96dcd6151f70035fc66ca9d5de6151f70035fd3f19b29f26151f70035fc66ca9d60b6151070035fc66756152f1bc3870035fc66ca9d5cd6150870035fc66ca9d5cd47ca470035fd62b29d60b47c9770035fb2a0b6151f1382570035fc667582d85448387d7f19b2a7582da56146f80035fc66ed9d5cd6151f7d7f47c66ca9d58547c6f80035fc667582d4f47cf37
  | 7, 0, 13 => 0x381d7f19b29cd53d1f70035fc66f29d60b6151f70035fc66ca9d60b6151770035fc66757359447c387d7f19b2a7582d8547c5c80035fc667582d5f47c38700358aca7582d8547c0c70035fc66ca9d60b614167d7f19b2a7582d8547c7b80035fc66ca9860b47c9770035fc66ca9d60b6291f70038bcc306b2a7582d8570035fd5b199d60b53d1f70035fc66ca82d853ac4e70035fc66ca8618547c4e70035fc66caaa9cd6151f7
  | 7, 0, 14 => 0x35fc66ca9d60b6111f70035fc9f19b2a7582d8570035fc66df9d60b3a09770035fc66ca9d61c614e870035fb2a7582ce825c2570035fc667582d852bc3870035fc66ca9be0b6151f70035fc66ca9d60b614fd700319b2a6182d8547c0c70035fc66ca9d5fc6151f70035fc66ca9d5cd614fc70035fc66ca9d60b5f11f700372c66ca9d60b6150c70035fc667582d8547c867d9b19b2a7582d8547c6a80035fc66ca82d852bc4e7
  | 7, 0, 15 => 0x2ca9d60b614e80940c70037cc66ca9d5f8614e870035fc66ca95e0b47c9770035fc66ca9d5d6614e870035fc66ca7358547cde70035fc660b6d18547c4e70035fc66ca9d60b7191a70035fc667582dbc53d1f70035fc66ca9d60b6151470035fc66caa5a0b53d1f70035fd63199b60b6151f70035fc66ca9d64947ca870035fc66ca9d60b614ec70035fd62b29d58547c6f70035fc66ca9d5ea614b970035fc66a09d60b53ce87
  | 7, 1, 0 => 0x35fc66caa49d9614de70035fc66ea9d60b53ce870035fc667582d4f47c2e70035fcd2ca9d60b53d1f70035fc66caa0a0b47c8c70035fc42ca9d60b53d1f70035fc66f79d5e2614f77dbf5fc66ca9d60b6151f80035fc66899d60b53ce870035fc66f79d5e2614b970035fb367582d8547c1f70035fc66ca9d60b53cf370035fc66ca9d60b5791f700319b7e7582d853a00c70035fc66ca9858547c6f70035fc66ca9d60b6451f7
  | 7, 1, 1 => 0x319b2a7582dc147c0c700319b2a7582d5a47c0c70035fcceca9d5cd6151f70035fc66df9d5853a06f70035fb2a75614e81bc2570035fc66ca9d60b6152570035fc66ca9d63f6151f700377d7f199d60b6d11f70035fd3f47c66ca6151f70035fc66ca9d60b6152970035fc667b82d8547c38700319b2a5782d8547c0c70035fb2a797358547c25700319b2a7547c971bc0c70035fc666d82d8547c3870035fc66de9d60b614e87
  | 7, 1, 2 => 0x35fb2a7582d4f2e42570035fc66caa820b514b9700000d7f199d60b53cf360035fc66ca9d60b6dd1f70035fc66ca7358547c3f70035fc66ca95d8547c6f70035fc667592e0b6151f70035fc66d09d58547c6670035fb2a7582d8547c2270035fc667582db4614d270035fc660b6151f1383870035fc66ca9d58547c6370035fcef19b2a7582ce870035fc667582d4f3a04e70035fc66ca9d5cd2e49770035fc52ca9d60b614b97
  | 7, 1, 3 => 0xd7f19b2a757358547cb5800379c66ca9d5f86151f70035fc66ca9d5fd71d1f70035fd2aca9d58547c7870035fd3f19b29cd6151f70035fc66ca9d5c147c6f70035fc670293dcd6151f70035fc66ca9d55a47c6f70035fc667582d854b03870037cd7f19b2a616151f70035fc66ca9d60b47cab70035fc66caa667582d1f70035fc66c29d60b53d1f700319b2a75735852e40c7d7f19b2a7582d8547c5980035fc66ca9d60b614f17
  | 7, 1, 4 => 0x35fc667582ce825c3870035fc2aca9d60b47c977d7f19b2a758718547c6f80035fb2a7582da56142570035fd1eca9d58547c2570035fd46ca96dcd6151f70035fc66e69d60b53d1f70035fc9aca9d60b47c9170035fc66ca9b5cc6151f70035fc66ca82ce825c4e70035fc66ca9d6005e91f70035fc667c82d8547c347d8f5fc66ca9d60b6151f80035fccaca9d60b7050070035fc66ca9d60b5b8b970035fc66ca9d60b6e51f7
  | 7, 1, 5 => 0x35fc66ca9d5cd6151270035fcbaca9d60b6150070035fc66ca9d60b614e87df319b2a757e18547c6f80035fc66ca9d60b6152170035fb2a7582d854582570035fc66ca9d62e614e870035fc66ca7358547cdb700319b2a0b614e81380c70035fc66ca9d60b614c370035fc667582db461500700375c66ca9d60b5c91f70035fc66ae9d60b53ce870035fb2a7582d9447c2570035fc667582d9247c3870035fce2ca9d60b53d1f7
  | 7, 1, 6 => 0x38bc1aca9d60b47c97700319b2a757e18547c0370035fc66ca614e81bc4e70035fca2ca9d60b614b370035fc667582d4f530e870035fb2a9282d853782570035fb2a757358547c2570035fc66caa81de5151f70035fc66bb9d60b53ce87003199d60b614e80e00c70035fd5b199d60b6150670035fc66ca9d60b47c9670035fc66caa220b614e870030ab2a7582d8547c0c70035fc66ca8960b6151f70035fc66cf82d8547c487
  | 7, 1, 7 => 0x35fc66ca9d5cd614af70035fc66ca82d4f2e44e70035fc66ca9d60b5f51f70035fc66ca85d8547c4e70035fd7b1993e0b6151f70035fc66da9d60b6151f70035fb2a758e1853602570035fc6675614e81bc3870035fc2aca9d58547c6f70035fc66d59d60b614e870035fc5eca9d60b6151f70035fc66ca9d60b5711f70035fc66ca9d60b5751f70035fc66ca9d5cd57d1f70035fc667582dc753ce870035fc66ca9d60b674a97
  | 7, 1, 8 => 0x35fc667582d4f3a06f70035fc66ca9d60b53d1a7d7f19b2a7582d8547c6a80035fc66ca9d60b47c8d70033eb2a7582d6847c0c70035fc66ca7358547c0970035fc66ca9d55347c6f70035fd2aca9d5ee614b970035fb2a7582d4647c2570035fc66ca9d51f25c81700381c66ca99a0b6151270035fc667582d4f2e43870035fc66ca9d65f6151f70035fc66ca9d600614b970035fc66d39d60b614af70035fc66ca8658547c4e7
  | 7, 1, 9 => 0x35fc667582d4f4bc3870035fc66ca9d5f36151f700319b2a756151f2040c700319b2a759253c47c0c70035fc66ca9d5fd614b970035fc66ca82d853784370035fc66ca82da56144e70035fc66ca9d5da53d1f70035fc66ca9d60b6150870035fd1f19b298547c4e70035fc66ca9d60b47ca470035fc6675735b46151f70035fc66ca9b60b6151670038bc1aca9d58547c6f700381b2a6682d8547c2570035fc66ed9d60b6151f7
  | 7, 1, 10 => 0x35fc66ca9d60b614fc70035fc667582d854583870035fc66ca9d60b3189770035fc66ca9d5ea614e870035fc66ca9d60b4d51f70035f9d60b53d1f3a02570035fc667582d9447c3870035fc66ca82d854584e70035fcfaca9d56847c6f70035fc66ca9d60b5011f70035fc66ca9b5cd6151f70035fc66ca9d60b614f670035fc667582da56143870035fc66ca82d9447c4e70035fd1f199d58547c3870035fc66ca9d60b681857
  | 7, 1, 11 => 0x35fc66f79d5e2614e870035fc66ca8e1853604e70035fd3f3bc66ca82d1f70035fb2a758718547c2570035fc66ca9d60b47c85700319b2a7582d853180c70035fd62b29d60b53d1f70038bd5b069d60b6151f70037cd7f199d60b53ce870035fc669282d853783870035fc66757358547c3870035fc66ca9d5dd6151f700319b2a7582d7a47c0c70035fc667582db44f11f70035fc66ca7358547c4e700377c66ca9d60b5c8b97
  | 7, 1, 12 => 0x37cb2a757e18547c2570035fc66ca9d63447c9770035fc66ca9d5ce6151f70035fc66ca9d60b47c1470035fcbaca9d60b614e470035fc66ca9d60b6152a70035fc66ca9d57a47c6f70035fc66ca9d60b6718570035fc66ca9860b53d1f70035fc66ca9d60b6351f70035fc66758e1853603870035fc66c39d60b6151f70035fc66ca9d6016151f70035fc66ca9d6126151f70035fc66ca9d60b6e98570035fc66ca9d64282d1f7
  | 7, 1, 13 => 0x35fc66caab9cd6151f70035fc66df9d60b53ce870035fb2a7582d4f3a02570035fc66caa820b514e870035fc8f19b2a756151f70035fbaa7582d4f47c2570035fcceca9d60b6151f70035fd2b19b2a755dd1f70035fb2a756153e47c2570035fc66ca9d60b5b51f70035fc66ca92a0b6151f70035fc66ca9d5cd3a09770035fc52ca9d60b614e870035fc66ca9d5853186f70035fc66ca9d5d96151f70035fc66ca93dcd614b97
  | 7, 1, 14 => 0x35fc66ca9d60b5b8e870035fc26ca9d60b6151f70035fceeca9d60b47c2570035fc56ca9d60b6151f70035fc66c49d60b6151f70035fc66ca9d6156151f70035fc66ca9d60b614fa70035fc66c69d60b53d1f70035fc667582d853a031700319b2a75735853a00c700381c666682d8547c3870035fc66ca9d60b3dc9770035fb2a757b98547c11700319b2a758d18547c0c70035fc66ca9d60b2e49770035fc66ca9d60b3b4977
  | 7, 1, 15 => 0x35fccaca9d6346150070035fc66caa6e0b6151f70035fc66ca9f1cd6151f70035fc66ca9d603614b970035fc66ca6151f2046370035fc66ca9d60b4bc9770035fc86ca82d8547c4a70035fd3f19b2a0b6151f700319b2a7582d853dc0c70035fc670293e0b6151f700319b2a7582dc447c0c70035fc660b53d1f3a04e700319b2a7582d852e40c70035fc52ca9d60b5f51f70035fc66ca95e0b53d1f70035fc66ca9d5cd614f47
  | 7, 2, 0 => 0x35fc66ca7358547c4470035fc66ca9d5853dc6f70035fc66c299a0b6151f70035fc66ca9d5c447c6f70035fb2a758458547c1b70035fc66d49d60b53d1f700319b2a7582d854bc0c70035fc66ca9d5852e46f70035fc66ca9d63b4e11f70035fc66ca9d60b6152e70035fd46ca96e0b6151f700000d7e7582d4f3a02560035fc667582d4f3a0d8700381d7f19b29cd5e91f70035fc66ca9d5ea614fc700319b2a7553d1f1bc0c7
  | 7, 2, 1 => 0x35fc66758718547c3870035f9d60b47c970e02570035fc66e3b2a7582d1f70035fc66ca96dcd47c9770035fc66ca9d60b3488270035fc66ca9d5de47c9770035fc66ca82d9547c4e70035fc66ca9d60b5dcb970035fc667582db453ce870035fc66ca9d60b6d98570035fc66d39d60b53cb9700372d7f199d60b6d18570035fc670093e0b6151f70035fc66ca8718547c4e70035fb2a0b47c971382570035fc66ca9d5cd53cb97
  | 7, 2, 2 => 0x319b2a7782d8547c0970035fb2a7582d8547c2570035fc66ca9d60b47c9d70035fc66ca9d60a6151f70035fb2a7582d8537c257002ca82d8547c4e0940c70037cc66ca7e18547c4e70035fc66ca9d5854bc6f70035fd63199d60b53ce870035fc66ca9d60b5e11f70035fc66f79d58547c7d70035fc66caab5cd6151f700386c66bb9d60b614b97db75fc66ca9d60b6151f80035fc667582d4f3a0d270035fc66ca9d60b615127
  | 7, 2, 3 => 0x35fc66ca9d60b5c11f70035fc66ca9d60b57d1f700360b2a7582d8547c2170035fc66ca9d60b5b90870035fc66ea82d4f47c4e70035fc66ca7358547d1270035fc42ca9d60b5e91f70035fcfb199d60b6d11f700372c66ca9d60b4309770035fc66ca9d60b6152070027582d8547c380940c70037cc66757e18547c38700319b2a5b7358547c0c70035fc66ca9d5cd69585700319b2a757798547c0c7e035fc1aca9d60b6151f8
  | 7, 2, 4 => 0x35fc6710b29cd6151f70035fc66b59d60b53d1f70035fc667582d4f3a03870035fc66ca9d5cd6151670035fc66ca93d8547c8170035fc2aca9d60b53d1f70035fb298547c6f1382570035fc667582d8547c0e70035fd5b199d60b614b970035fc66ca7358547ce370035fc66ca9d60b4f51f70035fc66ca9d600614e870035fc66ca9d60b614eb70035fc66ca9d6186151f70035fc66ca82d4f3a04e70035fc66ca9d5cd6511f7
  | 7, 2, 5 => 0x35fc66ca9d5fd614e870035fc670293dea6151f70035fc667582d4f400e870035fc66ca9d60b5411f70035fc66ca9d60b614f870035fcef199d60b47c3870035fc66caa49cd614de70035fc66ca7351f37897700381d7f19b29cd614b970035fc66ca9d58547c5e70035f9d58547c6f0e02570035fc66ca9d60b614af70035fd2aca9d5ee614e870035fc66ca9d60b5551f70035fc66ca9d60b5bd1f70035fcef19b2a0b47c4e7
  | 7, 2, 6 => 0x35fc66ca7358547cdc70035fccb199d60b53ce870038bc1aca9d60b53d1f70035fd3eca96e0b6151f70035fc66ca9d60b6152870035fc667582db46151f700000d7f1982d4f3a04e60035fc66ca9d5d76151f700319b29cd6151f3780c70035fc66ca7358547cc8700372c66ca9d5854306f70035fc66ca9d60b5451f70035fb2a7582d854001570035fc66ca9ea0b6151f70035fc66ca9d62f614d870035fc66c29d60b5e91f7
  | 7, 2, 7 => 0x370d7f199d60b53ce870035fce7199d60b53ce870035fc42ca9d60b614b970035fc66ca82d8547c4f70035fc660b47c971383870035fc66df9d60b568e8700377c66ca9d60b5c8e870035fc66ca9ee0b6151f70035fc66ca9d51f25c6370035fc66ca9c20b6151f70035fc66ca9b60b6151f70035fc667582d4f47cc670035fc66ca9d5853b06f70035fc66ca9d60b71cce7d7f30c66ca9d60b6146f80035fc66ca8698547c4e7
  | 7, 2, 8 => 0x35fc66ca9d60b614bc70035fc66ca735a96151f70035fc66ca9d60b520b970035fc66ca9d58547c1270035fb2a757a98547c2570031982d8547c4e0e00c70035fc66ca9d54f47c817d935fc66ca9d60b6151f800319b2a756151f18c0c70035fc66ca82d8547c4e70035fc66ca9d60b47c8f700381c66ca999cd6151f70035fc667582d8547c3270035fcfaca9d60b6f51f70035fc667582d8553cf370038bc1aca9d60b6151a7
  | 7, 2, 9 => 0x35fc66ca9d60b7011f70035fc5aca9d60b6151f70031db2a7582d8547c0b70035fd5ab29d60b6151f70035fc66757354f47ce870035fc66ca93dcd614e870035fc66ca82d854c84470035fc66ca9d60b6152c70035fc66ca9d5cb6151f70035faca7582d8547c0d70035fc66ca9d6336151f70035fc66ca88e0b6151f70035fc66ca82d8547c4b70035fc66ca9d60b614e770035fc42ca82dcd6151f70035fc667582d8547c387
  | 7, 2, 10 => 0x35fc66ca9d60b53cc670035fc66ca9d60b6491f70035fc66ca9d58547c71700319b2a6682d8547c0270035fc66ca8960b47c9770035fc2aca9d60b6150c70035fc66f79d5e257d1f70035fc66ca9d60b3a09770035fc66ca9d60b614f070035fc66c89d60b6151f70035fbde757898547c2570035fc66ca9d6484f11f70035fc66ca9d628614d4700000d7f19b29cd6151260035fc658547c6f1383870035fc66c29d60b614b97
  | 7, 2, 11 => 0x35fc66ca9d58547c7f70035fc66ca9d5cc6151f70035fc66ca9d60b47c9870035fd3f30c66ca82d85700319b2a2582d8547c0c70035fc66ca9d60b614e670035fc66ca9d60e6151f700319b2a7582d853a00c70035fc66ca9d5f26151f700381d7f19b298547c8170035fd2b0db2a756151f70035fc66caa0dcd6151f70035fb2a757351f25c25700372cbf19b2a7582d8570035fc66c282dcd6151f70035fc66ca82d8547c497
  | 7, 2, 12 => 0x35fc66ca9d5db6151f70035fc66caa15cd6151f70035fc667582d4f3a0e470035fc667582d4f3a0cf70035fc66ca9e5cd6151f70035fc667582d4f3a0a470035fc66ca9d58547c6970035fc66ca9d60b6151370035fc66ca9d603614e870035fc66ca9d60b614f47002ca9d5cd6151f0940c70035fc66ca9d5cd5d51f70035fc66ca9d60b6011f70035fd1f3bc66ca9d51f70035fc66caa5e0b5151f70035fb2aa082d4547c257
  | 7, 2, 13 => 0x35fc66ca9d60b5dce870035fb2a7582d8b47c1970035fc66ca7a98547c4e70035fc66ca82d4547c4270035fc66759020b53ce870035fc66ca9d60b590b970035fc66ca9d5cd53ce870035fc667582d4f52ce8700000d7f199d60b53cc660035fcfb19b2a7582da570035fc66ea9d5cd53d1f70035fc66ca8958547c6f70035fc66ca9d63453d1f70035fc66ca9d5853a06f70035fc66758518547c3370035fb2a7582d6e47c257
  | 7, 2, 14 => 0x386c66bb9d60b614e870035fc66ca9d5d86151f70035fc66ca9d6196151f70035fc66ca9d60b53cb970035fc66ca9d60b614e9700371c1aca9d60b6151f70035fcef19b2a757351f70035fc66bb93dcd6151f70035fc66757a98547c3870035fc66ca9d60b5f91f70035fc66ca82d9747c4570035fc6eca9d60b6151f70035fc66ca9d61f614ac70035fc66ca9d6176151f70035fc66ca9d6464f11f700319b2a7582d7d47c0c7
  | 7, 2, 15 => 0x35fc66ca9d57d47c6f70035fc66ca9d60b71ccc70035fc66caa020b6151f70035fc66f77898547c4e700319b2a7582d1f2340c70035fc66ca9d60b61d1f70035fc667582d9347c3870035fc66ca9d5f56151f70035fc52ca9b60b6151f700319b29cd6151f0300970035fcb6ca9d60b6151f70035fc66ca9d5f347c9770035fcc2ca9d60b6142570035fc66ca9d6035f51f70035fc66ca9d60b53cf770035fc66ca9d60b420977
  | 7, 3, 0 => 0x35fd5b199d60b614e870035fc66ca9d60b71d0e70035fc66ca9d60b6958570035fd1f19b2a756151f70035fc66ca9d60b6f98570035fc66ca9d60b6f0d2700000d7f199d5cd53ce860035fc66ca9d638614ca70035fc66ca9d60b53d2f7d7f19b2a7582d4f47c3f800319b2a7582d854200c700319b2a7582d1f2900c70037cd1b19b2a756151f70035fb2a7582d853a82570035fc66ca9d5ff6151f70035fd63149d60b6151f7
  | 7, 3, 1 => 0x35fc66757351f25c3870035fc527582d8547c387003199d60b6511f0e00c70035fc66ca9d60061512700381d7f19b29cd614e870035fc66ca9d628614d8700386c66bb9d60b5f51f70035fc66ca9d60b6511f70035fc66ca9d51f2346f70035fc66ca7351f25c4e70035fc52ca82d8547c4e70035fc66ca9d60b3f09770035fc3aca9d60b6151f70035fc66ca9d60b6091f700319b2a757cd8547c0c70035fc66ca9d5854d0617
  | 7, 3, 2 => 0x35f9d60b53d1f0e02570035fc66a082d4547c3870035fc66ca96dcd53d1f700372d7f199d60b53ce870035fc66ca9d5de53d1f700319b29cd6151f1380c700319b2a7582d853f00c70035fc66ca9d60b6311f70035fb2a758018547c2570035fb2a0b53d1f1382570035fc66ca8920b6151f70035fc66ca9d60b614c470035fc66ca9d60b615167d7f19b2a7582d4f47c5a80035fc66ca9d5854206f70035fc66ca9d51f2906f7
  | 7, 3, 3 => 0x35fc66ca9d5853f06f70035fc66caa460b614de70035fc667582d6e47c3870035fc66ca9d5d947c977d7f199d60b6d18547c8280035fc66ca9d60b71d4170035fcf30ab2a7582d1f700377c66ca9d60b7091f70035fc66ca82d6e47c4e70035fc66756511f1bc387003199d5cd6151f0e00c70035fc66ca9d5cd56d1f7d7f19b2a7580d8547c6f80035fc66caa4a0b614de70035fc66ca9d5cd6151f70035fc66ee9d5e26151f7
  | 7, 3, 4 => 0x35fc66ca9d6166151f700319b2a757658547c0c70035fc66ca98e0b6151f70035fc66caab9cd47c97700319b2a757398547c0c70035fc66ca9d60b6898570035fc42ca9d60b614e870035fc66ca9d5fc53d1f7d7f19b2a7582d7747c6f80035fc66ca9d58547c7e70035fc66d8b2a7582d85700372c66ca9d60b53d0c70035fc667582d4f3a00c70035fb2a757f58547c2570035fd62b29d60b614b970035fc66ca9d638614d87
  | 7, 3, 5 => 0xd7f19b2a7582d8547c6b80035fc670293e0b47c97700319b2a7582cb925c0c700319b2aae7358547c0c700381c66ca99a0b6151f70035fc664f82d8547c2b700377b2a7582d7247c2570035fc66ca7354f47cde70035fcc3199d60b614387d7f0ab2a7582d8547cb980035fc667582d6853ce870035fc66ca9d60b5191f70035fc66ca9d60b47c1a70035fc66caa91cd6151f70035fcc319b2a0b6144e70035fc66ca9860b614b97
  | 7, 3, 6 => 0x35fc66ca9d4b925c6f70035fc66ca9d60b5811f70035f9d60b6154f3a02570034fc66ca82d8547c0c700319c0a4f82d8547c0c70035fc66ca9d63f53d1f70035fd46ca96e0b47c9770035fc66ca9d60b68d8570035fc66ca9d6347051f70035fd230ab2a756151f70035fc66c29d60b614e870035fb2a7582d8547c2370035fb2a7578d8547c2570035fc66ca8958547cd870035fc66ca9d60b6991f70035fd3f19b2a0b47c977
  | 7, 3, 7 => 0x35fc3eca9d60b6151f70035fc66ca8a9cd6151f70035fc66758018547c3870035fc66ca9d60b704b970035fc660b53d1f1383870035fc66ca9d60b568b970035fb2a4f7358547c2570035fc66ca82d5247c4e70035fc66ca9d54f47c6370035fc66b79d60b614e870035fc66ca8018547c4e70035fc66ca8711f25c4e70035fc66ca95e0b614f770035fb2a7582dc36142570035fc66ca95e0b614b970035fc667582d4f47ce87
  | 7, 3, 8 => 0x35fc66ca7f58547c4e70035fc66ca82d8547c1070035fc66ca9d61c6151f70035fb2a7582d1f25c2570035fd2a757b98547c3870035fc66ca9d5e86151f700319b2a1c6151f1380c70035fd3f19b298547c6f70035fc670293d8547c6f700319b2a75614b91bc0c70035fc66ca9d58547c1c70035fc66d29d60b614e870035fc66ca9d60b44897700386d57199d60b6151f70035fd2aca7b98547c4e700351b2a5b82d8547c0c7
  | 7, 3, 9 => 0x37cc66ca9d5f86151f70035fc9719b2a7582d1f70035fc66ca9d5d66151f7d7f19b2a7582d8547c7a800380d7f19b29cd6151f70035fd5b199d60b5b51f70035fd46ca96d8547c6f70035fc66757f58547c3870035fd4710b2a0b6151f700319b2a7582d854480c70035fc66ca9d5ec6151f70035fc66ca9d60b6551f700377ceb19b2a7582d1f70035fc62ca9d60b6151f700373c66ca9d60b5c91f70035fb2a7582d8547c277
  | 7, 3, 10 => 0x35fc66ca9d5854f91f700377c66ca82d7247c4e700319b2a7582d5f47c0c70035fc66caad27582d8570035fc66ca975cd6151f70035fc66ca9d60b2bc9770035fc66ca9d60b614fb70035fc66ca9d60b5351f70035fc66a19d60b6151f70035fc66ca9d60b6152270035fc66ca9d60b590e8700362d7f19b29cd6151f70035fd2b199d60b53ce870035fc52ca9d60b615167002ca9d60b6151f0940c70035fc66ca9d60b5d51f7
  | 7, 3, 11 => 0x35fc66ca9d58547cad70035fc66ca93df36151f70035fd5b4fc660b6151f700377c667582d7247c3870035fc66ca9d60b6148770035fc66ca8960b53d1f70035fc66f0b2a756151f70035fc66ca9d60b53ce870035fc66ca9d60b6f0cf70035fc66ca9d60b6150970035fc52ca9d5cd6151f70035fc667582d9447c3170035fc66ea9d60b53d1f70035fc66ca9d5d4614b970035fc66ca9d5854486f70035fb2a7580d8547c257
  | 7, 3, 12 => 0x35fc660b6154f3a04e70035fc66ca9d55f47c6f70035fc667582db447c9770035fb2a7582d7747c2570035fc66ca9d60b6651f70035fcef19b2a7582d1f70035fc66ca73585430de70035fd631993dcd6151f70035fb2a757354f47c2570035fc66c09d60b614e870035fc66caa81cd5151f70035fd4719b0a0b6151f70035fc2aca9d60b614b9700319b2a7582d852bc0c70035fc66d29d60b47c8d70035fb2a756151f1bc257
  | 7, 3, 13 => 0x35fc66ca7358547c5770035fc66caa9e756151f70035fccaca9d60b614c17003199d60b6d18547c0c70035fc66ca9d5852bc6f70035fc667582dc36143870035fc66ca9d60b6211f70035fc66ca9d60b6151e70035fc66ca985ee6151f700386aee7582d8547c2570035fc66ca9d5cd5b91f70035fc66ca9b60b47c9770035fd1f30c66ca9d58570035fc66ca9d63182d8570035fc66ca82dc36144e700319b2a7582d5047c0c7
  | 7, 3, 14 => 0x35fc66ca82d1f25c4e70035fc66ca9d20b6151f70038bc1aca9d60b614b9700377d7f199d60b53ce8700319b2a6d82d8547c0c70035fc66ca9960b6151f70035fc66ca9d61a6151f70035fc66ca9d60b47c90700319b327582d8547c0a70035fc66caa820b47ca670035fc66ca9d60b6391f70035fc66ca9d5e76151f70035fc66ca9d60b6611f700000d7f199d60b53ce860035fc664f7358547c3870035fc7b199d60b6151f7
  | 7, 3, 15 => 0x35fc66ca985854f11f700381d3b19b2a0b6151f70035fcfaca9d60b5a0b970035fc66b29d60b53ce870035fd3f10b2a0b6151f70035fc66756d18547c6f70035fc66ca9d60b6d51f70035fc66ca9b6036151f70035fc667582d1f25c3870035fc66ca9d60b6148970035fcc319b2a75735857d7f19b2a7582d4f47c6a800381d7f19b29cd6151270035fd5a7582d8547c2570035fcc6ca9d60b61500700377d7f19b2a7582dc37
  | 7, 4, 0 => 0x35fc667582d5a47ce870035fc66ca9d60b56d1f70035fd62b29d60b614e8700319b2a7582d854300570035fc66caa220b6151f70035fc66ca9d60b6150b70035fc66ca9d60b6151f70035fc66ca9d60b614df70035fc66ca9d5f353d1f70035fc66ca9d62e6151f70035fc66ca9b58547c6f700319b2a0b6151f1380c70035fcbeca9d60b6150070035fc66c59d60b6151f700381d7eca7358547c2570035fc66ca9d60b53d087
  | 7, 4, 1 => 0x35fc66caa7dcd6151f700386c66bb9b60b6151f70035fc66ca9860b614e870035fc66ca6151f1bc4e70035fc667580d8547c3870035fc66ca9d60b614ba70035fc66ca9d60b61524700372c2aca9d60b6150c70035fc66ca9d60b6b51f70035fc66ca9d62d614e870035fc667582d853a02f70035fc66ca80d8547c4e70035fc66ca9d60b590fc70035fc66ca9d5852e48170035fc66ca9d6494f0b97003199d60b6151f0e00c7
  | 7, 4, 2 => 0x35fb2a7582d8547c2470035fc66ca9d60b61518700319b2a7582ce825c0c70035fc66757354f47c3870035fc66ca9d60b6191f70036ec66ca9d60b6150c70035fccaca82d854004e70035fc66ca82d7747c4e70035fc66756151f1bc3870035fb2a7582d853cc2570035fc42ca9d60b6151270035fc66ca7354f47c4e70035fc66caa8dcd6151f70035fc66caa4dcd6151f70035fc66ca9d60b53cfc70035fc66ca9d5fd5c91f7
  | 7, 4, 3 => 0x35fc66ca9d6096151f70035fc66ca9d5d953d1f70035fc66ca95e0b614e870035fc66ca9d4e825c6f700373c66ca9d5f86151f700381d7f19b29f36151f70035fc66ca9d60b6150170035fc66ca985e26151f70035fb2a5b82d8547c0f70035fc66759260b53ce870035fc667582d8f47c3870035fc66ca82d854c04e700386c66bb82d8547c4e70035fc66ca9d60b5e8b970035fcca7582d854003870035fc667582d7747c387
  | 7, 4, 4 => 0x319b2a75614e81bc0c70035fc667582d7253ce870035fc8319b2a0b6151f700381c66ca99a006151f70035fb0a7582d8547c25700380c1aca9d60b6151f70035fc66ca9d60b704e870035fc66ca9d60b568e870035fd62b29d60b6150870035fd5b1982d8547c4e70035fc66ca9b20b6151f700372c66ca9d60b7098570035fc66c29d60b6151270035fc66ca9d60b5c51f70035fc667582d8553cc670035fc66e99d60b53d1f7
  | 7, 4, 5 => 0x35fb2a7582d85498177d9f5fc66ca9d60b6151f80035fc66ca9d60b614fe70035fc66ca95de26151f700319b2a7583d8547c0870035fc66ca9d5ea6151f7d7f22c66ca9d60b6151f80035fc66ca9d5e96151f70035fc66ca9d5fb6151f700381d7f197358547c3870035fc66d49d60b614e870035fc66ca9d634614b970035fc670293e0b5911f70035fc667582d4f47c30700377c66ca9d5cd5c91f70035fc66caab9cd53d1f7
  | 7, 4, 6 => 0xd7f19b2a6182d8547c6f80035fc66ca9d60b710b970035fc66757358553ce870035fc66ca9d60b6949770035fd1f19b2a7547c9770035fc66ca9d60b64d1f70035fc667582dee53ce87da35fc66ca9d60b6151f80035fd3f19b2a0b53d1f70035fc670293e0b53d1f70035fb2a7582dc73482570035fb2a7582d8547c28700319b2a7582d4f2e40c700319b2a7582d853a40c70035fce6ca9d60b52d1f700319aee7582d8547c017
  | 7, 4, 7 => 0x35fc66ca9d60b69d1f70035fc667582d853cc3870035fc42ca82d8547c4e70035fc66ca9d54f2e46f70035fd46ca96e0b53d1f70035fc66ca9d60b5851f70035fc66f79d5e26151f70035fc72ca9d60b6151f70035fc66ca82d854c44e70035fc66ca82d8547c4d70035fc66ca82d853cc4e70035fc66ca9d5d56151f70035fc66757898547c2c70037fc66ca99a0b6151f700000d7f199d60b568e860035fc66ca9d5cd70d857
  | 7, 4, 8 => 0x35fc66caa4a0b3789770035fc66ca9d5cd47c9770035fcef30c66ca9d60b70035fc52ca9d60b6151f70035fb2a7582d6447c2570035fc66ca9d60b6141870035fc2aca9d60b614e870035fc66caa018547c6f700319b2a7582d9447c0c70035fc427582d8547c3870035fc66ca9d60b6d94f70035fc66ca95a0b6151f70035fc66ca8714f47c4e700319b2a7582da56140c700347c66ca9d58547c0c70035fc66ca9d60b458977
  | 7, 4, 9 => 0x35fb2a0b614b91382570035fc66ca9d5853605d70035fc667582dc76d0d27d7f19b2a5782d8547c6f80035fb2a7582d4f47c2570035fc66caa820b5151f70035fc66ca9d6266151f70035fc66ca9d5a56146f70035fc66ca9d60b6858570035fc66ca9d60b5391f70035fc66ca9d60b70d3c70035fc66ce82d8547c4e700319b2a7582d854580c70035fc667582d4f508e870035fc667582d4f4f0e870035fc66ca9d60b53d127
  | 7, 4, 10 => 0x35fc66ca9d5854586f70035fc667582db45151f70035f9d60b614b90e02570035fc66ca96dcd614b970035fc66ca9d5de614b970035fc66ca9d60b614b070035fc66c282d8547c4e70035fc66ca9d5df6151f70035fb2a5082d8547c2570035fc66ca9d59447c6f700319b2a9282d853780c70035fc66caa4a0b614c8700319b2a757358547c0c7d7f19bfeca9d5cd6151f80035fc66ca9d6036151670035fc66ca9d638360977
  | 7, 4, 11 => 0x372c66ca9d60b7110c700381c66ca99a0b47c9770035fc66ca7358547c4a70035fc66ca82dc73484e70035fc66ca9d60b47ca170035fc66ca9d60b47caa70035fc66ca9d6026151f70035fc66caa49853786f700366c66ca9d58547c6a70035fc66ca9d60b53caf700319b2a758e1853600c70035fc667593e0b53ce870035fb2a7582d854682570038bc1aca9d60b614e870035fc667582d9047c3870035fc66ca9d60b5b91f7
  | 7, 4, 12 => 0x35fc66ca9d6494f0e870035fc667582de253ce870035fcc319b2a7582d8570035fd5b47c66756151f70035fc66ca94dcd6151f70035fc667582dc73483870035fc66ca9d60b614f970035fc66ca9d60b710de70035fccaca9d5cd6150070035fc66ca9d5cd5dd1f7d7f19b2a7582d4f47c58800386c66bb9d60b6151670035fc66ca9d60b71d7470035fc66ca7358547c5470035f9d60b6152f0e02570035fcfaca9d60b5a0e87
  | 7, 4, 13 => 0x35fc66ca9d5cd67d8570035fc66ca82d6447c4e70035fc66c29d60b614e670035fcfb19b2a757f51f70035fc66ca9b60b53d1f70035fc66929d60b53ce870035fce6ca9d60b5a11f70035fc66ca9d60b4d91f7d7f19b2a7582d8547c2d80035fc66ca73585378b970035fc66cb9d60b6151f70035fc66ca9d60b614ea70035fc667582d4f4e4e870035fc667582db453d1f70035fc66ca9d5853a081700386c66bb9d5cd6151f7
  | 7, 4, 14 => 0x35fc66ca9d6006151f70035fc66ca9d61c47c9770035fc66ca9d60b5e8e870035fc66ca9ba0b6151f70035fc66ca82d4f47c4e70038bb2a7582d8547c2a70035fc66e59d60b6151f70035fc667582d6447c3870035fc66ca9d5d36151f700306b2a7582d8547c0070035fb2a7582d8547c267003199d60b53d1f3a00c70035fc66d29d60b3a097700381c66ca9998547c6f70035fd5b199d5cd6151f7d7f0ab2a7582d8547c6f8
  | 7, 4, 15 => 0x37cc66ca9d5f847c9770035fc66ca9d5eb6151f70035fc66ca82d854684e70035fc667553d1f3a06f70035fd2aca9d5ee6151f70035fc667584d8547c3870035fc660b614b91383870035fc66bf9d60b6151f70035fc66ca9d61d6151f70035fd2b19b2a256151f70035fc667582d4f47c3870035fc66ca9d5852e46370035fc66ca9d60b5491f70035fb2a6182d8547c2570035fc66ca9d60d6151f70035fc667582d4f3a0e57
  | 7, 5, 0 => 0x35fc66ca7358547c0270035fc42ca9d5cd6151f70035fb2a7547c971bc2570035fc66ca96d8547c8170035fc660b6152f1383870035fc66ca9d5cd614f370035fcfb199d60b53ce870035fc667582d854683870035fc66ca7358547c6370035fc670193e0b6151f70035fb7e7582d853a02570035fc66ca9d5fd6151f70035fc667582d854bce87d7f19b2a75735853a04e800319b2a758718547c0c7002ca9d60b47c970940c7
  | 7, 5, 1 => 0x35fc66ca9d59a47c6270035fc66ca9d63861504700319b2a7582d4f3a00c70035fc66ca95e0b57d1f70035fc2aca9d60b71d8570035fb2a7582dc147c25700381d7f199d60b53ce8700377c66ca9d60b5c91f70035fb2a7582d5a47c2570035fc66ca9da0b6151f70035fc66e09d60b53d1f700319baa7582d4f47c0c70035fc66758f60b614e870035fc66ca9d634614e870035fc66ca9d63a7351f70035fb2a5782d8547c257
  | 7, 5, 2 => 0x35fc667582d8553ce870035fc66ca9d54f3a06f70035fb2a75735852e42570035fc66ea9d54f47c6f700372c66ca9d60b614be70035fd0eca9d5cd6151f70035fd62b282d8547c4e70037cc66ca9d5f85dd1f70033bc66ca9d60b47c0c70035dc66ca9d60b6151f70035fc66ca9d60b710e870035fc66ca8960b614b9700319b2a7582d8548c0670035fc66ca9d5e36151f7002ca9d58547c6f0940c7d7f19b2a7582d8547c408
  | 7, 5, 3 => 0x35fc66ca9d59947c6f7d7f19b2a7582d8547c7580035fcef19b2a7547c6f700381c42ca99a0b6151f70035fd627582d8547c3d70035fc66ca93dcd6151f7d7f19b2a7582d853a03f80035fc66ca9d6206151f70035fc66ca9d60b6ece870035fc92ca9d58547c6870035fc66ca9d5f85dd1f70035fc66ca9d60b70d8570035fc66ca6151f3788170035fc667582d4f3a02570035fc66c29d5cd6151f70035fc66ca9d60b614b47
  | 7, 5, 4 => 0x35fc66ca9d60b47c9770035fc66caa360b6151f70035fc66ca9d60b47c8e700319b2a7582d8947c0770035fc66ca9d58547c6570038bd3f06b2a0b6151f70035fc66ca9d60b47c9270035fc66ca9d5cd71cd2700319b2a0b47c971380c70035fc66ca9d60b6e0d270035f9d65182d8547c2570035fc66ca9d60b614ef70035fc66ca9d60b5f4b970035fc666182d8547c38700000c667582d4f3a00c60035fc66ca8a1cd614de7
  | 7, 5, 5 => 0x377c66ca9d60b47c9c70035fc66ca9d6086151f70035fc66ca9d60b55d1f70035fc66ca9d60b6148a70035f9d60b614e80e02570035fc66ca82dcf6151f70035fc66ca96dcd614e870035fc66ca9d60b2e48d70035fc66e19d60b53d1f70035fc66ca9d59847c6f70035fc66ca9d5de614e8700000d7f199d54f3a06f60035fcb319b2a7582d857003199d60b47c970e00c70035fc66df82d853a04e70035fb2a0b614e8138257
  | 7, 5, 6 => 0x35fc66ca82d5a47c4e70035fc665782d8547c3870035fc667547c971bc3870035fc66ca9d5f3614b970035fc667582d4f47c8d70035fc66ca82d9647c4e70035fc66ca9560b6151f70035fc66ca8918547d00700362c66ca82d8547c4c700381c66c299a0b6151f70035fc66ca9d60b2e4a4700319b2a7582d8547c0c70035fc66ca47c971bc4e70035fc66ca9d58547c7270035fc66ca9d60b6954f70035fd1f19b2a7553d1f7
  | 7, 5, 7 => 0x35fc667582d5a47c3870035fc667582d942e43870035fc66caa45cd6151f700319b298547c6f1380c70035fd2aca9d6306151f70035fc66ca9d53c47c5870035fc66ca9d60b7158570035fc66ca9d60b53d1670035fc667582db8614e870035fc66ca9d5cd5911f70035fc66ca9d60b614f570035fc66ca9d60b500b970035fc66ca9d6036151f70035fcbb199d60b53ce870035fc66ca82dc147c4e70035fd5b3bc667582d1f7
  | 7, 5, 8 => 0x35fc667582dbc53ce870035fccaca9d60b6150070035fc66ca9d60b5dd1f70035fc7e7582d8547c3570035fc66ca735852e44e70035fc66ca9d60b4049770035fc66d39d60b53d1f70035fc66caa95cd6151f70035fc66caa4a0b53cde70035fc66caaa1cd6151f70035fc66ca9d5cd53d1f7003199d58547c6f0e00c70035fc1aca9d60b6151a70035fc66ca9d58547c6f70035fc667582d4f3a0d570035fc667582dc147c387
  | 7, 5, 9 => 0x35fc6aca9d60b6151f7dbf5fc66ca9d60b614e88d7f19b2a7582d854bc6f80035fc66ca9d5cd6151a70035fc66ca9d60b6153070035fc66ca9e20b6151f700386c66bb9d60b6151f70035fc66ca9d63853cd870035fc66ca9d60b6151170035fc667582d944bc3870035fc6675735852e4387d7f19b2a7580d8547c7080035fb2a757418547c2570035fc66ea9d60b53cf370035fc66ca9d60b63d1f70035fc66ca735853a0de7
  | 7, 5, 10 => 0x35fc66ca9d5d9614b970035fc66ca9d60b67d8570035fc66ca7358547c4870035fc6675735854bc3870035fc66ca9d60b614b1700375c66ca9d60b5311f70035fc667582d854ac3870035fc667582d85318af70035fc66ca9d60b6152770035fb2a756151f2042570035fb2a759253c47c257d7f19b2a7e9d60b6151f80035fc66ca9d60b5d91f70035fc66ca82d8547c5270035fc66ca9d6246151f70035fc66ca9d60b6c1857
  | 7, 5, 11 => 0x35fc66caab9cd614b970037ac66ca9d5f86151f70035fc2a7582d8547c38700381d7f19b29cd6151f70035fc66ca9d60b5e91270035fc667582d854b43870035fc660b614e81383870035fc66ca9d6386798570035fc66ca82d8547c1e700381c66ca99a0b53d1f70035fc66ca9d63471d8570035fc2aca82d8547c4e70035fc66ca9d60b6151c70035fc66ca9d5853a06370035fc66ca9d5ea47c9770035fd5b199d60b6151f7
  | 7, 5, 12 => 0xd7f55c66ca9d5cd6151f80035fc66caa5a0b6151f70035fd62b29d5cd6151f70035fc66ca9d62f614d570035fc66ca9d60b6e4e870035fc66df9d60b614c670035fb2a7582d853182570035fd12ca96dcd6151f70035fc66f79d5e247c9770035fc66ca9d60b6150a70035fc667582d85568e870035fb2a7582d7a47c2570035fc66ca9d58547c6d700319b2a757a98547c0c70035fc66ca9d60b7191f700386d7f199d60b53ce87
  | 7, 5, 13 => 0x35fc4aca9d60b6151f70035fc66869d60b53d1f70038bc1a7582d8547c3870035fc66ca985cd6151f70035fc66ca9d60b6153170035fc66ca9d60b614f370035fc52ca9d60b47c9770035fc22ca9d60b6151f700319bde757898547c0c70035fc667582d854bc3070038bc1aca82d8547c4e70035fd3f19b2a0b614b970035fc670293e0b614b970035fc667599a0b53ce87d7f19b2a7582d8547c418d7f199d60b6d18547cb98
  | 7, 5, 14 => 0x35fcfa7582d6847c38700385c1aca9d60b6151f700319b2a757351f25c0c700314b2a7582d8547c0c70035fc66ca871852e44e70035fc66ca8960b614e870035fc667582d1f3a0a470035fc66ca86d8547c4e70035fc66ca9d61c53d1f70035fcfaca82d6847c4e70035fc66ca735853a0db70035fc66ca9d63a82d1f70035fc66ca9d60b614e070035fcd2ca9d60b6151f70035fd46ca96e0b614b970035fc42ca9d60b6151f7
  | 7, 5, 15 => 0x2ca9d60b53d1f0940c700319b2aa082d4547c0c70037cc66ca9d5f853d1f70035fc66ce9d60b6151f70035fc52ca9d6036151f70035fc66ca9d60b6e0cf70035fc66ca9d60b5211f7d7f19bb2ca9d5cd6151f80035fc66df9d5cd614e870035fc66ca6151f2044e70035fb2a75735853a02570035fc66ca9253c47c4e70035fc66ca9ca0b6151f70035fb2a758d18547c2570035fc66ca9d60b5951f70035fc66ca9d60b5891f7
  | 7, 6, 0 => 0x35fc66ca82d8547c4770035fc66ca9d60b6411f70035fc66caada7582d1f70035fc66ca95dcd6151f70035fb2a7582d853dc2570035fd3319b2a754f11f70035fc66ca9d5fe6151f70035fb2a7582dc447c2570038bd7f199d60b53ce870035fc52ca9d58547c6f70037fc66bb9d60b6151f70035fb2a7582d852e42570035fd0eca9d60b6151f70035fc66756151f2043870035fd46ca82d8547c5470035fc66759253c47c387
  | 7, 6, 1 => 0x35fcc319b2a7582c9770035fc66f69d5e26151f70035fc67069d60b53ce870035fc66ca9d60b614b870035fb2a7553d1f1bc2570035fc66caa814547c6f70035fc66ca9d60b57cf770035fc66ca9d5cd7051f70035fc66ca9d5cd5691f70035fc66ca9d60b57cb970035fc66ca82dcd6151270035fc66ca9d60b47c8370035fc66ca9d60b5f4e8700319b2a7582d6e47c0c70035fc66c29d60b6151f70035fc66caa99cd6151f7
  | 7, 6, 2 => 0x377c66ca9d5fd5c91f7d7f19b2a7582d853a06a80035fc66ca9d60b3a08d70035fc66ca9d60b71d0370035fc66ca9d60b71cd270035fc667582d7a47c3870035fc66ca82d853184e70035fc66ca9d60b554b970035fccb0ab2a7582d8570035fc66ca9d6404f11f70035fc66ca9d60b6151970035fb2a7582d854bc25700386c52bb9d60b6151f70035fc66ca82d7a47c4e70035fc66ca8a20b614de70035fd12ca9d5ee6151f7
  | 7, 6, 3 => 0x35fc667582d4f430e870035fd5b149d60b6151f70035fc66ca9d5f3614e870035fc66ca991cd6151f70035fc66ca735c7614de70035fc66caab98547c8170035fc66ca9d60b3a0a4700330c66ca9d60b6140c70035fc667582d853183870035fc66ea9d60b47ca470035fce2ca9d60b6151f70035fc66ca9f60b6151f70035fc66ca9d56e47c6f700370c66ca9d60b614e570035fc66ca9d60b47c9570035fc66ca9d6296151f7
  | 7, 6, 4 => 0x35fc66ca9d60b5911f70035fc66c79d60b6151f70035fc66ca8d18547c4e7d7f19b2a2582d8547c6f80035fcff19b2a7582d8570035fb2a7582d6847c1370035fc66ca9b60b614b970035fc66ca9d60b614f270035fc66ca9d60047c9770035fcc319b2a756146f70035fc667582d943a03870035fb2a5b7358547c2570035fb2a757798547c2570035fc667582db4614b970035fc66fbb2a0b6151f70035fc66ca9d5d347c977
  | 7, 6, 5 => 0x35fc66ca9d60b53d1f70035fc66ca9d63b4f11f70035fc6675735853a038700319b2a758018547c0c700000d7f199d60b3a0a460035fc46ca9d60b6151f700361c667582d8547c36700372b2a7582d854302570035fc2aca9d5cd6151f700319b2a0b53d1f1380c70035fc66758d18547c3870035fc66ca9d6474f11f70035fc66db9d60b614e870035fd2aca9d5ee47c9770035fc66ca735853a04e70035fc66ca9d61d47c977
  | 7, 6, 6 => 0xd7f10b29cd6151f60035fc66d69d60b614e870034ab2a757b98547c0c70035fc66979d60b53ce870035fc66cab09cd6151f70035fc66ca9d6404e51f70035fc66ca9420b6151f70035fc66ca82d853dc4e700377c66ca9d60b70d7270035fc66ca82dc447c4e70035fc66ca9d60b6b11f7003199d60b53d1f0e00c70035fc66ca9d6136151f70035fc66ca9d5fd47c9770035fc66ca82d852e44e70038bd1f06b2a756151f7
  | 7, 6, 7 => 0x35fc667582dcd53ce870035fc66ca82d854bc4e70035fc667553d1f1bc3870035fd5b30c667582d8570035fc66ca9d5d9614e8700386c667582d8547c3b70035fc66ca93dea6151f700319b2a757f58547c0c70035fc66ca9d60b6151a70035fb29cd6151f3782570035fc66ca53d1f1bc4e70035fc667582d853dc3870035fc667582dc447c3870035fc66ca9d5f46151f70035fc667582d852e43870035fb2a7982d8547c1d7
  | 7, 6, 8 => 0x35fb2a7582d854942570035fc66ca9d58547c7970035fc66ca9d5dc6151f70035fcfb0bb2a7582d1f70035fc66ca951cd6151f70035fc66caab9cd614e870035fc667582d854bc38700319b2a7582d7247c0470035fc667582d8547c3970035fc66ca96df36151f70035fc66ca9d60b614c270038bc1aca9d5cd6151f70035fc66ca9d6496953c70035fc66ca9d6106151f70035fc66ca9d5da6151f70035fc66757458547c387
  | 7, 6, 9 => 0x35fc66949d60b614e870035fc667582db447cd270035fc66ca9d60b70c9770035f82d8547c4e0e02570035fc66ca9c5cd6151f70035fc66ca9d58547c7670035fc66ca7798547c4e70035fc667582d4f3a09770035fc66caa0dcd614b970035fb2a756151f18c2570035fc26ca9d60b614e870035fc667582db4614de70035fc66ca8960b71d8570035fc66ca9d60b61484700000d7f19b09cd6151f60035fcfaca9d5cd5a11f7
  | 7, 6, 10 => 0x377c66ca9d57247c6f70035fd2b19b2a7569585700371c66ca9d60b6150c70035fd12ca96e0b6151f70035fc66ca93dcd47c9770035fc66ca9d61e47c8b70035fc665b7358547c3870035fc66c29d60b5391f70035fc66757798547c3870035fc66ca9d6056151f70035fc66ca935cd6151f70035fc66be9d60b614e870035fc66ca9a1cd6151f70035fc66caa260b614de70035fd3f19b2a0b614e870035fc670293e0b614e87
  | 7, 6, 11 => 0x372c667582d854303870035fc66ca9d5ea53d1f700319b2a4f7358547c0c70035fc66ca9d60b47ca270035fd46ca96e0b614e870035fc66f79d60b53ce8700372c66ca82d854304e70035fc66ca9d62d6151f700319b2a7582dc36140c70035fc66ca9d60b58d1f700374c66ca9d60b5c91f70035fc66ca9d60b6a9857003199d60b6154f3a00c70035fc667582d853a0af70035fd62b29d60b6151f70035fc66ca9d5ea5911f7
  | 7, 6, 12 => 0x35fb2a7582d853a02570035fc66f79d5e253d1f70035fc66ca9d6446151f70035fc66ca9d60b614bb700319b2a7582d1f25c0c70035fc66ca9d5cd614c670035fc66d19d60b6151f70035fc66ca9d58547c6470035fc66ca9d5c36146f70035fc66756154f3a06f70035fc66ca9d60b47ca07d7f19b2a757358547c9380035fc66ca9d5cd5e91f70035fc66ca9d60b7110070035fc66ca9860b6151f70035fc66ca871853a04e7
  | 7, 6, 13 => 0x35fc67029d60b53ce870035fc66ca9d60b47c9a70035fc66ca9d60b6d0d270035fc66ca9d60b57ce870035fc42ca9d6006151f70035fc66ca9d60b615157d7f19b2a7582d8547c5b80035fc66ca9d60347c9770035fc667582d9147c38700319b2a0b73d8547c0c70035fc66ca9d60b71ccf70035fb2a2582d8547c2570037fd7f19b29cd6151f70035fc65cd6151f37838700384d7f19b29cd6151f70035fc66df9d60b614e87
  | 7, 6, 14 => 0x35fc66ca9d60b5691f70035fc66ca6151f18c4e70035fc66ca9d60b6151b70035fc66ca9d60b650b970035fccaca9d60b4009770035fc66c19d60b6151f700319b2a7580d8547c0c70035fc66ca9d60b6150670035fc66ca9d60b6591f7d7f19b2a7582d8547c3e80035fc52ca9d60b53d1f70035fc66ca8d2246151f70035fc66758e20b6d18570035fc66ca95e0b6151f70035fd1f19b2a75614b970035fc66ca9d51f25c6f7
  | 7, 6, 15 => 0x35fc66caa260b614db70035fc66ca9d60b614b6700319b2a757354f47c0c70035fd46ca96df36151f70036ac66ca9d60b614b5700386c66bb9d60b47c9770035fc66756151f18c3870035fc66ca9d5854cd1f70035fc66ca82d8547c5f700000d7f19b2a246151f600319b2a756151f1bc0c70035fb2a7582d7d47c25700381c66ca99a0b5e91f70035fc66ca9d60b6854f70035fc66ca7658547cde70035fc66ca9d60b7051f7
  | 7, 7, 0 => 0xd7f199d60b6d0d260035fc66ca9d60b4dc8870035fc667582db4614e870035fc66ca9d5cd614f770035fc66ca9d60b6512f70036ed7f19b29cd6151f70035fc66ca9d5cd7111f70035fc66ca9d5cd614b970035fc66c29d6006151f70035fc667582df853ce870035fc66ca9d60b5e51f700332b2a7582d854000c700319b2a7582d7747c0c70035fc670293e0b614fc70035fc66ee93dcd6151f70035fc667582d9453d1f7
  | 7, 7, 1 => 0x35fc66ca9d60b5611f700386c66bb9d6036151f70038bcef06b2a7582d1f70035fc66758ae0b53d1f70035fccaca9d5854006f70035fc66ca9d57747c6f70035fc66758be0b53ce870035fb2a7582d854202570035fb2a7582d1f2902570035fc66ca9b60b614e870035fc667582d4f3a0c670035fd5b199d60b47c9770035fc66fd9d60b6151f70035fc66ca9d60b7157770035fc66ca9620b6151f70035fb2a7582d1f234257
  | 7, 7, 2 => 0x356c667582d8547c0c70035fc66c99d60b6151f700386c66bb9d58547c6f70035fc1aca96dcd6151f70035fc66ca9d60b5651f70035fcc319b2a7582d4f70035fc66ca9d60b6bd1f70035fc66ca9d5d46151f70035fc66caa7e0b5151f70035fc66759460b6151f700381d7f19b29cd47c9770035fc66ca9d5cd6152f7d7f19b2a757358547c3f80035fb2a757cd8547c2570035fc66ca9d60b6152b70035fc66ca9d627735857
  | 7, 7, 3 => 0x35fc66ca9b60b5f51f70035fc66ca88e0b614e8700381c66ca99a0b614b970035fb29cd6151f1382570035fc662582d8547c3870035fb2a7582d853f02570035fc667582d853a038700381c66ca7358547c0c70035fc66ca9d6066151f70035fc2aca9d60b6151f70035fc667582d8547c3770035fc66caa5e0b5091f70035fc66ca9d60c6151f70035fc66ca9d60b6152d70035fc66ca82d853a04e70035f9d60b6511f0e0257
  | 7, 7, 4 => 0x35f9d5cd6151f0e02570035fd5b199d58547c6f70035fc66ca9d60b66d8570036bd7f19b2a7582dc770035fc66ca9d60b6c51f70035fccb19b29cd614de7
  | 8, 0, 0 => 0x35fc66caa4a7582d4f47e000e1b19b2a7582d8547c0c800000e2f06b2a7582d8547dc00d7f19b2a7582d8547cae80035fc66caaee0b6151f13a000d7f19b2a7582d855a0b980035fc66ca9d62582d8547e000d7f19b2a7582d4f4e51f80035fc66ae9d60b6151f0e2000dfb5fc66ca9d60b6151f80035fb2a7582d854991f096000d7f19b2a7582de253d1f800386d7f19b2a7582d1f25e000d7f19b2aae82d8547c4e800370d7f19b2a7582d853a2000d7f19b2a758f20b6151f8
  | 8, 0, 1 => 0x319b2a7599a0b6151f032000d7f3ec66ca9d60b5151f80035fc667582dc76151f0e20000035fcfaca9d60b5a11f70035fc66d2b2a7582d1f25e35fc66ca9d60b6151f1bc38900386d7f19b2a7580d8547e000df35fb2a7582d8547c2580035fc66ca9d5cd6151f3a2000d7f19b2a0b71d8547c4e80035fc6702b2a757a98547e000d7f35c66ca9d60b6151f800381d7f19b0a7582d8547e000d7eca9d60b6151f0941980035fc66bb9d60b6151f0e2000d7f19b2a7599a0b47c978
  | 8, 0, 2 => 0x35fb2a7582d8547c2505e000d7f19b2a7582d854bd1f80035fc66ca82d8547c6f13a000d7f53c66ca9d60b6151f80035fc66ca9d6666151f1be000d7f19b2aa09d5cd6151f800377d7f19b2a7582dc747e000d7f5ac66ca9d60b6151f800375d7f19b2a7582d8547e0000035fc66ca9d58547c81700000d7f19b2a759253c47dc00d7f19b2a7582d8547cf780035fc66ca82d8547c4e112000d7f19b2a7582d8547cb9800386d7f19b2a756151f1be000d7f199f27582d8547c388
  | 8, 0, 3 => 0x35fc66ca9d60b614e8392000d7ecdb2a7582d8547c2580035fc66ca9d60b6151f36a000d7f19b2a7582d855151f80035fc66ca9d60b6151f24e000d7f19b2aaa9d60b6151f800361d7f199d60b6151f0e20000035fc66ca9d60b5e91f70035fc66ca9d60b614e833e000d7f19b2a7596e0b6151f80035fcfb19b2a7582d4f47e000c66ca9d60b6151f0300880035fc667582d8547c6f0e2000e2f5fc66ca9d60b47c9780035fc66ca9d60b71d8534a000d7edfb2a7582d8547c258
  | 8, 0, 4 => 0x35fc66ca9d60b6151f376000d7f19b2a7582d855911f80035fb2a7582d8547cd8096000c6706b2a7582d8547c0c80035fc66ca9d5cd6151f13a000d7f19b2a7582d854e11f800381d7f19b2a7582d4f47e000d7f199d60b6151f0e03080035fd4719b2a7582d8547e000d7f59c66ca9d60b6151f80035fc66ca9d63d82d8547e000d7f4ac66ca9d60b614b980038bc66ca9d60b6151f0320000035fc66ca9d60b614c670035fc66eab2a757358547e000d7f19c1aca9d60b47c978
  | 8, 0, 5 => 0xd7f19b2a75735853a1c00d7f19b2a7582d856051f80035fc6706b2a756151f1be0000035fc66ca9d6346151f70035fc66ca9d60b6151f37a000d7f19b2a7582d3747c9780035fc66ca9d60b53d1f096000d7f19b2a7582d8553d1f80037cd7f199d60b6151f0e2000d7f19b2a7582d1f43097800372c66ca9d60b6151f432000d7f19b2a759160b6151f80035fc66ca9d60b71d85402000e2f5fc66ca9d58547c6f80037cd7f19b2a0b6151f13a000d7f19c52ca9d60b6151f8
  | 8, 0, 6 => 0x35fc66caaba757358547e000d7f19b7eca82d8547c4e800377d7f19b2a7582d852e6000d7f36c66ca9d60b6151f80035fc7f199d60b6151f0e20000035fc66ca9d60b614f7700000d7f19b2a7582dc447dc000035fc66ca9d60b614b970035fb2a799d60b6151f096000c66ca9d60b6151f4300c800000c66ca9d60b53d1f031c00d7f26c66ca9d60b47c9780035fd62ca9d60b6151f096000d7f19b2a7582dea6151f80035fb2a7582d8547cd2096000d7eca9d60b62d8547c258
  | 8, 0, 7 => 0x35fd3f19b2a7582d8547e000d7f19b2a7582dcd47c9780035fc67029d64f82d8547e000d7eca9d60b6151f4002580035fd5b19c1a7582d8547e000d7f19b2abb9d5cd6151f800000d7f19b2a7582d854bdc00d7f19b2a7582d8547c3f80035fc66caaca7582d852e6000d7f19b2a758a20b6151f80035fc66df9d60b6151f0e2000d7eca9d60b6151f0e02580035fc66ca9d58547d0c1be000dcb5fc66ca9d60b614e8800000d7f19b2a7553d1f1bdc00d7f19bde7582de26151f8
  | 8, 0, 8 => 0xd7f19b2a757798547dc00d7f199d60b6151f3603880035fc66e2b2a7582d8547e000d7f199d60b6151f0e03480035fc66ca9d60b6151f306000c66ca9d60b7358547c0c80035fccaca9d60b6151f096000d7f51b2a7596e0b6151f800000d7eca82d8547c4e095c00d7f19b2a7582d8547c7880035fc66ca82d8547cd813a000d7f19b2a7582d8547c1180035fc66ca9d5cd71d8547e000d7f19b2a7582db86151f80035fc66caaae7582d8547e000d7f19b2a7582d853a00c8
  | 8, 0, 9 => 0x35fc66ca9d60b6157447e000d7f19b2a757358547c6f80035fd6319b2a0b6151f13a000db35fc66ca9d60b6151f80035fb2a7582d8547c25076000d7f19b2a7582dc74f11f80035fc66ca82d8547cd213a000d7f19b2a7582d8547cdb80035fb2a758460b6151f096000d7f19b2a6693e0b6151f80035fc66ca9d60b615683a2000d7f19b2a758718547c4e80035fc66ca9d60b6151f0860000035f9d60b6151f0e02570035fc66ca9d63882d8547e0000035fc66ca96dcd6151f7
  | 8, 0, 10 => 0x35fc66ca9d5cd7218547e0000035fc66ca7358547cde70035fc66ca82d8547c4e0e2000d7f2fc66ca9d60b6151f80035fc66ca9d5cd6151f352000d7f19b2a7582d8547ce880038fd7f19b2a7582d8547e000d7f19bdeca9d60b47c9780035fcc719b2a7582d8547e000d7f58c667582d8547c38800319b2a7582d8547c0c01e000c66ca9d60b6151f25c0c80035fc667582d8547cd20e2000d7f19b2a759260b614b980035fd2b19b2a757b98547e00000372c66ca9d60b6150c7
  | 8, 0, 11 => 0x35fc66f7b2a756151f1be000d7f19b2a8e9d60b6151f80035fc667582d8547d000e2000d7f19b2a7582d8547c0980037cd7f19b2a757358547e000d7f19b2aa09d60b6151f80035fc66ca82d8547d0013a000d7f19b2a7582dc16151f80035fc66ca9d60b6155a47e000d7eca9d60b6151f0941b80035fd2b19b2a756153c47e000e1b5fc66ca9d60b53d1f80035fc66ca9d60b615722e6000c66f7b2a7582d8547c0c8dcb5fc66ca9d60b6151f1be400d7f19b2a756151f25c6f8
  | 8, 0, 12 => 0x35fd2aca9d60b7b98547e000d7f19b2a759b60b6151f80035fc9319b2a756151f1be000d7f32c667582d8547c3880035fd7319b2a7582d8547e0000035fc660b6151f1383870035fd2b19b2a7582d853a2000d7f19b2a7582d8547c45800000d7f19b2a756151f18dc00d7f32c66ca82d8547c4e80035fc66ca9d60b7b9852e6000d7f41c66ca9d60b6151f80035fc6702b2a7582d1f25e000d7f19b2a7582e006151f80035fc66ca9d66682d4f47e000d7f19b2a7582d8547c2b8
  | 8, 0, 13 => 0x35fc6702b2a756151f1be000dcb5fc66ca9d60b71d8580035fc66ca9d60b6153c2e6000d7f4ac66ca9d5e26151f800366d7f19b2a7582d8547e000d7f19b2a7582d8547c4e80035fc66dfb2a757358547e000d7f19bdaca9d60b6151f80035fc66ca9d60b7e11f25e000d7f19b2a7582d8547c0a80035fc66ca9d58547c6f186000d7f19b2a7582dfd6151f80035fc66ca9d60b6151f422000c6702b2a7582d8547c0c80035fc66eab2a7582d8547e000d7f19b2a899d60b6151f8
  | 8, 0, 14 => 0x38bd7f19b2a7582d8546a000d7f3ec66ca9d60b71d1f80035fc66ca9d64f82d852e6000ddf5fc66ca9d60b614e880035fc6706b2a7582d4f47e0000035fc66ca8960b6151f700000d7f19b2a7582d853a1c00d7f19b2a9a9d60b6151f80035fc66ca9d60b6151f35a000e075fc66ca99a0b6151f80035fc66ca9d60b6151f3f2000c66ca9d60b7e18547c0c80035fd2719b2a7582d8547e000e335fc66ca9d60b6151f80038bd7f19b2a7582d4f47e000d7f28c66ca9d60b6151f8
  | 8, 0, 15 => 0x35fd6319b2a757358547e000d7f3eb2a7582d855a11f80035fc66ca9d60b53d1f432000d7f19b2a757358547cd2800000d7f19b2a7582d7d47df5fd2b19b2a7582d8547c6f90035fc66ca9d60b789852e6000d7f32c66ca9d60b6150080035fc66ca93e0b7358547e000e2b5fc66ca9d60b6151f80035fc66caaba7582d8547e000d7f19b2a0b6151f1384c80035fc66caaca7582d853a2000d7f19b2a757e18547c6f800000d7eca9d5cd6151f095c00d7f19b2a757358547cd88
  | 8, 1, 0 => 0x35fc66ca9d62c82d8547e000d7f19b6eca9d60b6151f80035fc66ca9f27582d8547e000d7f06b2a7582d8547d0080035fc66ca9d60b6151f1aa0000035fc66ca9d60b47c8d70035fc66ca9d60b71d8547e000e0f5fc66ca9d60b6151f80035fc66ca9d6496153c47e000d7f19b2a7582df66151f80035fc66caa4a7582d852e6000d7f19b2a7582d855311f80035fc66ca9d60b47cb925e000d7f19b2a7582d9447c38800372d7eca9d60b6151f096000d7f19b2abb9d60b6151f8
  | 8, 1, 1 => 0x35fc66ca9d60b80d8547e000d7f19b5aca9d60b6151f80035fc66caa5e7582d4f47e000d7f19b2a7582d8547c44800000d7f19b2a757cd8547dc00df75fc66ca9d60b6151f80035fc66ca9d60b6ad8547e000d7f19b2a757358547c38800000d7f19b2a7582d85421c000035fc66ca9d60b47ca4700319b2a7582d8547cb9032000e075fc66ca9d60b5e91f80035fb2a7582d8547c25032000df35fc66ca9d5f86151f80035fc66ca9d60b6151f01a000d7f19b2a7582d8547d0f8
  | 8, 1, 2 => 0x362d7f19b2a0b6151f13a0000035fc66ca9d60b614fc70035fc66e9b2a7582d8547e000d7f19b2a7582d8547c6880035fc66caab67582d8547e000d7f19b2a7582d8547c6f80035fc66ca9d60b6157a47e000d7f19b2a756151f2e46f80035fc66caa427582d8547e000d7f19b2a7582d4547c9780035fc66ca9d60b47c9724e000d7eca9d60b6156847c25800000d7f199d60b6511f0e1c00d7f19b2a7596e0b47c9780035fc66ca9d5cd6151f402000d7f19b2a759260b614e88
  | 8, 1, 3 => 0x35fcaf19b2a7582d8547e000d7f19b2a7582d8547cff80035fc66ca9de7582d8547e000d7f19b2a7582d8547cd480035fc66ca9d60b615723a2000d7f3ec66ca9d60b614b980035fc66ca9d60b6151f44a0000035fc66757358547c38700319b2a7582d855151f032000c66ca9d65b82d8547c0c80035fccb19b2a757358547e000d7f19b2a819d60b6151f800361d7f19b2a7582d8547e000d7f51c66ca9d60b47c97800000d7f19b29cd6151f139c00d7f19b2a7582dcd53d1f8
  | 8, 1, 4 => 0x35fc66caa527582d8547e000d7f19b2a7582d1f3789780035fc66ca9d5855151f1be000e075fc66ca9d60b614b980035fc66ca9d62182d8547e000dcb5fc66ca82d8547c4e80035fc66ca9d60b53d1f25e000d7f19b2a7596d8547c6f80035fc6710b2a7582d8547e000d7f19b2a0b6153247c4e80035fc66ca9d60b7218547e000d7f19b2a7582d854991f800371d7f19b2a7582d8547e000d4719b2a7582d8547c0c80035fc66ca9d60b6151f38e000d7f19b2a7582d8547c308
  | 8, 1, 5 => 0x319b2a7582d8547cde032000d7f19b2a7582d8547cc880035fc66ca82d8547c4e032000c66ca9d60b6154f47c0c80035fc66ca9d60b6151f2be000d7f51c66ca9d58547c6f80037cd7f19b2a7582d8547e000d7f199d60b6151f0e035800372d7f199d60b6151f0e2000d7f19b2a7582dee614e880035fc66caafa7582d8547e0000035fc66ca9d5d96151f70035fc66ca9d60b6151f066000d7f19b2a929d60b614de80035fc66ca9d60b81d8547e000d7f19c0aca93e0b6151f8
  | 8, 1, 6 => 0x35fc66ca9d60b6151f32a000d7f1fc66ca9d60b6151f80035fc66ca9d58553d1f1be000d7f4ab2a7582d8547c2580035fc66caa3e7582d8547e000d7f19b2a7582d8547c6280035fc66f8b2a7582d8547e000d7f199d60b6151f0e00c80035fc66ca9d60b6151f372000d7f19b2a7582d852e42580035fc66ca9d60b7118547e0000035fc66ca9d60b2e49770035fc66f7b2a7582d4f47e000d7f19b2a7582d896151f800381d7f19b2a0b7358547e0000035fc66caab9cd6151f7
  | 8, 1, 7 => 0x35fc66ca9d60b6a18547e000d7f19c0aca9d60b5911f80035fc66dfb2a7582d8547e000d7f19b2a758de0b6151f80035fc667582d855a11f0e2000d7f19b2a7582d8547c17800381c66ca9d66682d8547e000d7f19b2a7582d8547cb58d7f19b2a7593e0b6151f13a4000035fd3f19b2a0b6151f70035fc66ca9d60b6153c3a2000d7f19c0eca9d60b6151f800000d7f19c0a4f82d8547dc00d7f19b2a756151f3786f80035fc66ca82d855a11f13a00000319b2a7582d852e40c7
  | 8, 1, 8 => 0x35fc66ca9d60b6151f0d2000d7f21c66ca82d8547c4e80035fc66caa0a7582d8547e000d7f50c66ca9d60b6151f80035fc66caa8a7582d8547e0000035fc66ca9d60b6151270035fd5f19b2a7582d8547e000d7f19b2a758e20b47c9780035fc66ca9d60b6151f176000d7f19b2a7593e0b614e8800000d7f19b2a1c6151f139c00d7f19b36ca9d60b6151f80035fc6702b2a7582d4f47e0000035fc66ca9d5852e46f70035fc66ca9d60b6a58547e0000035fd46ca96e0b6151f7
  | 8, 1, 9 => 0x35fb2ab29d60b6151f096000d7f19b2a7582d1f3a09780035fc66d7b2a7582d8547e000d7f19b2a839d60b6151f800372d7f32c66ca9d60b616000d7f19b2a7590e0b6151f80035fc66ca9d60b6d18547e000d7f19b2a879d60b6151f800000d7f19b2a7582d5f47dc00d7f19b2a7582de2614e8800377d7eca9d60b6151f096000d7f19b2a7582df853d1f800388d7f19b2a7582d8547e000c66ca9d63882d8547c0c800000d7eca9d60b6151f095c00d7f19b2a7582d8547cd88
  | 8, 1, 10 => 0xd7f19b2a7582d854f11f1be400d7f19b2a7582d8547c5880035fd2b199d60b6151f0e2000c66ca9d60b6151f3a00c80035fc66ca9d60b6151f0ee000d7f19b2a799d60b6151f8d7f19b2a7582dc76151f20a400d7f4ac66ca82d8547c4e80035fc66ca9d6386151f1be0000035fc66ca9d60b614af70035fd6319b2a7582d8547e000d7f19c36ca9d60b6151f80035fc66ca9d60b6151f40e000d7f19b2a7582d8547cd280035fc66ca9d60b62d8547e000d7f19b2a929d60b614e88
  | 8, 1, 11 => 0x386d7f19b2a7582d852e6000d7f19b2a7582d8547c0f800373d7f19b2a7582d8547e000dcb5fc66ca9d5cd6151f800000d7f19b2a6d82d8547dc00d7f19b2a756151f3a06f80035fc66bb9d64f82d8547e000d7f19bdeca95e0b6151f80035fd2f19b2a7582d8547e000d7f19b2a7582d8547c38800000d7f199d60b6d18547dc00d7f19b2aa09d60b47c9780035fc66ca9d66982d8547e000d7f19b2a758edcd6151f80035fc66ca9d60b614e8396000d7f19b2a859d60b6151f8
  | 8, 1, 12 => 0x377d7f19b2a0b6151f13a000d7f58c66b29d60b6151f80035fccb19b2a7582d8547e000d7f19b2a7599a0b614b9800000d7f19b2a0b6151f139c00d7f19b2a757358547c0c80035fcfb19b2a7582d853a2000d7f19b2a7582d4f47cb980035fc66eab2a7582d1f25e000d7eca9d64982d8547c2580035fc66f5b2a7582d8547e000c66ca9d60b6151f0300980035fc66ca9d60b6151f402000c66caa827582d8547c0c80035fc66ca9d60b7098547e000d7f51c66ca93e0b6151f8
  | 8, 1, 13 => 0x35fc66ca9d60b6958547e000d7eca9d60b6157247c2580035fc66ca9d5cd6156847e000d7f19b2ab282d8547c4e80035fce719b2a7582d8547e000d7f19c2eca9d60b6151f80035fc66ca9d61182d8547e000e075fc66ca9d60b614e8800377d7f199d60b6151f0e2000d7f19b82ca9d60b6151f800319baaca9d60b6151f03235fc66ca9d60b7898547c6f90035fc66ca9d60b47c9713a0000035fc667582d8547c3870035fc66caa82756151f1be000dd75fc66ca9d60b53d1f8
  | 8, 1, 14 => 0x35fb2a7582dee6151f096000d7f51c66ca9d60b53d1f80035fc66ca9d60b614e8096000d7f19b2a758e60b6151f80035fc66ca9d60b6151f45a000d7f19b2a7582d8547c3d800000d7f19b2a7582ce825dc00d7f19baaca9d58547c6f80035fc66ca9d60b53d4547e000d7f19b2a7596e0b53d1f80035fc66b29d60b6151f0e2000c66ca9d60b6151f1380c800319b2a7582d8547c0c02a000d7f19b2a7582d8547c1d80035fc66ca9d60b6151f1f6000dc35fc66ca9d60b6151f8
  | 8, 1, 15 => 0x35fc66ca9d60b6154447e000d7f19b2aa49d60b6151f80035fc66ca9d6386151f362000d7f19b2a929d5d96151f80035fc66ca9d60b6151f06e000d7f19c1aca9d60b614b980035fc66caaba7582d1f25e000d7f19b2a757358547c8180035fc66ca82d8547c4e12a00000319b2a7582d853a00c70035fc66ca9d60b7c58547e000d9b5fc66ca9d58547c6f80035fc6701b2a7582d8547e000d7f19b2a9282d8547cde80038bd7f19b2a7582d852e6000d7f19b2a756151f1bc4e8
  | 8, 2, 0 => 0x319b2abb9d60b6151f032000d7f19b2a7582dc747c9780035fc66ca9d60b6151f232000d7f19b2a7582d8547c4c80035fc66759260b6151f0e2000d7eca9d60b6153c47c25800387d7f19b2a7582d8547e000d7f19b42ca9d60b6151f80035fceb19b2a7582d8547e000c66caaba7582d8547c0c80035fc66e1b2a7582d8547e0000035fc66ca9d5853a06f70035fc66ca9d60b53d1f37a000d7f19b2a4982d8547c4e80035fc66caaee7582d1f25e000d7f19b2a7582d855f51f8
  | 8, 2, 1 => 0x35fc66ca9d60b614e8356000d7f19b2a7582d8547ce4800319b2a7582dc76151f032000d7f19b2a0b6157247c4e80035fc66ca9d60b6151f33e000d7f58c66ca9d60b5b91f80035fc66caaba756151f1be000d7f19b2a7582d8547ca480035fc66ca9d60b7111f432000d7f4ac66ca9d5cd6151f800381d7f51c66ca82d8547e000d7f19b2a7582d85430b980035fcbb19b2a7582d853a20000035fc66ca9d60b53cb970035fc66ca9d60b6151f236000d7f4cc66ca9d60b6151f8
  | 8, 2, 2 => 0xd7f19b2a7582da5615c000035fd1f19b2a756151f7d7f19b2a7582d8547c9724e400d7f199d60b6518547c3880035fc66ca9d60b6f1853a2000d7f199d60b6151f0e03180036ad7f19b2a7582d852e6000d7f19b2a758aa0b6151f80035fc66d3b2a7582d8547e000d7f19b2abb9d58547c6f80035fc66ca9d64082d8547e000d7f19b2a7582d9d614b9800319b2a7582d8547c0c01a000d7eca9d64f82d8547c2580035fc667582d855c91f0e2000d7f19b2a7582d8552d1f8
  | 8, 2, 3 => 0xd7f19b2a7582d85459c00d7f199d60b7b98547c3880035fb2a7582de26151f096000d7f19b2a7582d8547cac80035fc66ca9d60b6e14f47e0000035fc66ca9d60b6511f70035fc66ca9d58547c6f1aa000d7f19b2a759060b6151f800377d7f19b2a7582d7247e000d7f19b2a0b7b98547c4e80035fc670ab2a7582d8547e000d7f19b2a7571d8547c6f8d7f19b2a7582d8547c6f096400d7f19baaca9d60b614f380035fc66ca9d60b47c971be000d7f19b2a7582de56151f8
  | 8, 2, 4 => 0x35fc66ca9d64782d8547e000d7f19b2a7582d8550d1f800319b2a779d60b6151f032000d7f19b2a759760b6151f800377d7f19b2a757358547e000d7f19b2a7582d8559d1f80035fc66ca9d60b735852e60000035fc66caa4a0b614de70035fb2a929d60b6151f0960000035fc66ca9d5cd6151f700362d7f19b2a7582d8547e000d7f06b2ab29d60b6151f80035fc66ca9d63882d4f47e000e035fc66ca9d60b6151f80035fc66ca9d60b6153447e000c66ca9d60b6151f1bc0c8
  | 8, 2, 5 => 0x35fc66e4b2a7582d8547e000d7f19b2a7582d85430de80035fc66ca9d60b6153247e000d7f58c667593e0b6151f80035fc66caa827582d4547e000d7f19b2ab29d5cd6151f80035fc66caa06756151f1be000d7f199d60b6153c47c3880037cd7f19b2a7582d1f25e0000035fc66ca9d638614d8700386d7f19b2a7582d853a2000d7f19b2a758ee0b6151f80035fc66ca9d58547c6f1a2000e2f19c1aca9d60b6151f80035fc66ca82d854f11f13a000d7f19b2a7582d8547c518
  | 8, 2, 6 => 0x35fc66ca9d60b6151f15e000daf5fc66ca9d60b6151f800319b2a7582d896151f03200000381c66ca99a0b6151f70035fc667582d8547c380ce000d7f19b2a4f82d8547c4e80035fc66ca9d60b6151f246000d7f19b2a7582df06151f80035fc66ca9d66682d853a2000df319b2a7582d8547c0c80035fc66ca9d60b614b925e000d7f19b2a7582d4f47ce880035fc66ca9d60b6151f0d6000d7f19b2a758da0b6151f800372d7f19b2a7582d8547e000d7f3ec66ca9d60b5a11f8
  | 8, 2, 7 => 0x35fc66ca82de26151f13a000e075fc66ca9d60b6151280035fc66caa827582d4f47e000d7f19b2a7587e0b614b980037cd7f19b2a756151f1be000d7f19b7eca9d60b47c9780035fc66f7b2a7582d853de000d7f3eb2a7582d8547c2580035fc66f7b2a7582d852e6000d7f3dc66ca9d60b6151f80035fc66caa1a7582d8547e000da75fc66ca9d60b6151f80035fc66ca9d60b6151f10e000d7f199d64f82d8547c38800386d7f19b2a7582d7d47e000d7f19b2a7582d8547c0c8
  | 8, 2, 8 => 0x35fc66fcb2a7582d8547e000d7f19b2a756151f1bc6280035fc66caa4a0b6151f13a000d7f19b2a7582d8547d05800319b7eca9d60b6151f032000d7f199d60b7898547c3880035fc66ca9d6497358547e000e075fb2a7582d8547c2580035fc66dcb2a7582d8547e000d7f19b2a7582d8547c9f8d7f19b2abb9d66682d8547e400d7f19b2a7582d855a11f800000d7f199d60b53d1f3a1c00d7f19b2a7582d8547cbe80037cd7f19b2a7582d7747e000d7f19b2a7582d852e4b38
  | 8, 2, 9 => 0xe1b5fc66ca9d60b6151f1be400d7f19b2a9f9d60b6151f80035fc6706b2a7582d853a2000d7f19c0aca9d60b614b980035fc66dfb2a756151f1be0000035fc66ca9d61c6151f700000d7eca9d60b47c97095c00d7f19b2a7582dfa6151f80035fc66ca9d60b47cd825e000e1b5fc66bb9d60b6151f80035fc66caa0a7582d1f25e000d7f19a4a7582d8547c3880035fc66deb2a7582d8547e000d7f19baaca9d60b53d1f80035fc7719b2a7582d8547e000e2f5fc66ca9d60b614e88
  | 8, 2, 10 => 0xd7f19b2a7599a0b6151f1be400d7f58c66ca9d60b47c9780035fc66ca9d60b47cd225e000002ca9d60b6151f0940c700000df319b2a757e18547dc00d7f21c66ca9d60b6151f800319b2a7582d8547cd8032000d7f19b2a7582d8557d1f80035fc66ca9d60b6154a47e000d7f19b2a7582d8547c8180035fc66ca9d64982d3c47e000d7f19b2a7583e0b6151f80035fc66ca9d60b53d1f13a000d7f19b2a75735855c91f80035fc66caa8e7582d8547e000d7f19b2a939d60b6151f8
  | 8, 2, 11 => 0x35fc66ca82d8547c4e122000d7f19b2a7582d8547c0080035fc66ca9d60b7998547e000d6319b2a7582d8547c0c800319b2a7582d8547cd2032000d7f3ec66ca82d8547c4e800000d7eca9d58547c6f095c00d7f19b2a7582d724f11f80035fc66ca9d58547cd81be000d7f19b2a7582da56153c80035fc66ca9d60b6150c3a20000035fc66ca9d60b53ce870035fc66ca9d5ee7358547e000d7f19b2a7582df8614b980035fc66caa327582d8547e0000035fc66ea9d60b53d1f7
  | 8, 2, 12 => 0x35fc66ca9d5cd6153c47e000d7f19b2a7582d1f40097800377d7f3ec66ca9d60b47e000d7f58c66ca9d58547c6f80035fc66ca9d58547cd21be000d7f19b2a7582d8547c2a80035fc66ca9d60b6fd8547e000e075fc66ca82d8547c4e80035fc66caaba7582d4f47e000d7f19b2a7582d1f25c3880035fd2b19b2a7582d8547e000d7f3ec667582d8547c3880035fc66ca9d60b614b92a6000def5fc66ca9d60b6151f80035fc66ca9d60b71d4547e0000035fcef19b2a7582d1f7
  | 8, 2, 13 => 0x35fc66caae67582d8547e000d7f19b56ca9d60b6151f80035fc66ca9d63482d8547e000e3b5fc66ca9d60b6151f80035fc66ca82d8547c4e096000d7f19b2a7582dc753d1f800319b2a7582d8547d00032000d7f32c66ca9d60b47c97800000d7f19b2a0b47c97139c00d7f19b2a7582d852e4ae80035fc66ca9d60b53d4c47e000de35fc66ca9d60b6151f8000000035fc667582d4f3a1800d7f19b2abb9d60b53d1f800319b2a7582d8547c38032000e075fc667582d8547c388
  | 8, 2, 14 => 0xc667582d8547c38031c00deb5fc66ca9d60b6151f80035fc66ca9d58547d001be0000035fc66ca9d60b6151f70035fc66ca9d61e82d8547e000ccb19b2a7582d8547c0c800000c66ca82d8547c4e031c00d7f19b2a7593dcd6151f8d7f19b2a7582d8547c9713a400d7f199d60b6151f0e02580035fc66758520b6151f0e2000d7f19b2a7582dcd614e880035fc66caabe7582d8547e000d7f19b2a756151f1bc38800000d7f199d60b47c970e1f5fc6706b2a7582d8547c6f9
  | 8, 2, 15 => 0x35fc66caa4a757358547e000d7f19b66ca9d60b6151f80035fc66ca9d60b6151f412000d7eca9d60b6151f0941f800386d7eca9d60b6151f096000d7f19b2a7582d8547c13800000d7f199d58547c6f0e1c00d7f19bd2ca9d60b6151f80035fd1319b2a757358547e000d7f19b2ab29d60b6151f80035fccb19b2a756151f1be000d7f19b2a75789cd6151f800000d7f19b298547c6f139c00d7f19b2a7582d853a09780035fc66ca9d60b53d1f1be000ddf5fc66ca9d60b6151f8
  | 8, 3, 0 => 0x37cd7f19b2a7582d4f47e000d7f19b2a7582d1f25c8c80035fcab19b2a7582d8547e000d7f19b2a7582d8547c5480035fc66ca9d60b6151f12a000d7f19b2a5b82dcd6151f80035fc66ca9d60b7798547e000d7f19b2a7582d8547c7480035fd4719b2a7582d852e6000d7f19b2a7582d8547c0b80035fb2a7599a0b6151f096000d7f19b2a7582d8547c8b8d7f19b2a7593e0b6151f15e400d7f19bdeca9d60b614e880035fc66ca9d60b615452e6000d7f19b2a7596e0b614b98
  | 8, 3, 1 => 0x389d7f19b2a7582d8547e0000035fc66ca9d5ea6151f70035fc6702b2a7582d853a2000d7f19beaca9d60b6151f80035fcc319b2a7582d8547e000d7f19b2a7582d85378b980035fc66ca9d63582d8547e000d7f19b2a759320b6151f80035fc66ca9d60b6154f2e6000d7f19b2a759260b6151f8d7f19b2a7582dcd6151f1be400d7f19bdeca9d5e26151f80035fc66ca9d60b47c97236000d7f19b2a7582ded6151f80035fc66ca9d65382d8547e000d7f4fc6706b2a0b6151f8
  | 8, 3, 2 => 0x386d7f19b2a0b6151f13a000e075fc66ca9d5cd6151f80035fc66dfb2a7582d4f47e000d7f19b2a7582d855c91f8d7f19b2a7582d8547c971be400d7f19b2a0b65d8547c4e80035fc66ca82dcd6151f37a000d7f19b42ca9d58547c6f80035fd2b19b2a758e18547e000d7f19b2a7582d855ad1f80035fc66ca9d60b6156c47e000e2f5fb2a7582d8547c25800386d7f58c667582d8547e000d7f19b2a757e1854f11f80035fcfb19b2a757358547e000e1b5fc66ca9b60b6151f8
  | 8, 3, 3 => 0x35fc66ca9d60b7b98547e0000035fc66ca9d5cd47c9770035fc66ca99a0b6151f13a0000035fc52ca9d60b6151f70035fca719b2a7582d8547e35fc66f7b2a7582d8547c6f90035fd4b19b2a7582d8547e000d7f3ec66ca9d60b4f11f800386d7f199d60b6151f0e2000d7f19b3eca82d8547c4e80035fc66ca9d60b7e1853a2000d7f19b2a7582d946151f80035fc1aca9d60b6151f096000d7f19b2a7582d8547c31800000d7f19bde757898547dc00d7f19b32ca9d60b6151f8
  | 8, 3, 4 => 0x35fc66ca9d63882d852e6000d7f19b2a7582d8547c0280035fc66ca9d60b6b98547e00000319b2a757358547c0c70035fc66ca9d60b6151f38a000d7f19b2a757e1e26151f80035fb2a7582d8547d0c0960000035fb2a7582d4f47c25700000d7f19b2aa082d4547dc00d7f19b2a7582d4f47cd880035fc667599a0b6151f0e2000d7f19b2a758ae0b6151f80035fc66ca9d62f82d853a2000d7f19b2a7582d8547c6380035fc66ca9d5cd6151f096000d7f19b2a7582d853a0c68
  | 8, 3, 5 => 0x372c66ca9d60b6151f032000d7f19c0aca9d60b614fc80035fc66eeb2a757358547e000d7f19b2a7582d9a6151f80035fc66ca9d60b6151f272000d7f19b2a7582d1f25c9180035fc66ca9d60b6798547e000d7f58c66ca9d60b53d1f80035fc66ca9d60b6154247e000d7f19b2a7582d4f47cd280035fc66ca9d60b6153c47e000d7f19b2aba9d60b6151f80035fc66ca9d60b6151f006000d7f19b2a756153447c6f800000d7f19b2a7582d6e47dc00dcb5fc66ca9d60b47c978
  | 8, 3, 6 => 0x372d7f19b2a756151f1be000d7f19baeca9d60b6151f80035fc66e8b2a7582d8547e000d7f19b2a7582d8547c8280035fc66ca9d64f82d8547e000d7f19b2a7582d4f47c3880035fc6706b2a0b6151f13a000d7f19b2aac9d60b6151f80035fc66ca9d60b6151f0ce000d835fb2a7582d8547c2580038bd7f199d60b6151f0e2000d7f19b2a7582d853a0b9800000d7f30c66ca9d60b615c00da75fc66ca9d60b47c9780038bd7f19b2a0b6151f13a000d7f19b2a7582d1f25c0c8
  | 8, 3, 7 => 0xd7f19b2a0b53d1f139c00d7f19b2a7596e0b614e880035fc66ca9d60b7898547e000d7f54c66ca9d60b6151f800319b2a7582d855a11f032000d7f19b2a756151f1bc0c80035fc66caa827582d852e6000d7f19b2a7582d4f47d0080035fc66ca9d60b70d8547e000d7f19b2a7582d854e91f80035fc667582d8553d1f3a2000e175fc66ca9d60b6151f8d7f19b2a7582df86151f1be400d7f19c1a7582d8547c3880035fb2a7582dcd6151f096000d7f19b2a7582d6847c978
  | 8, 3, 8 => 0x35fc66dfb2a7582d5a47e35fc66ca9d60b71d8547cb9900000d7f4ab2a757b98547dc00d7f51c66ca9d60b614e880031dc66ca9d60b6151f032000d7f19b2abd9d60b6151f80035fc66caa4a7582d8547e000d7f199d60b6151f43038800000d7f199d60b53d1f0e1c00d7eca9d60b6151f25c2580035fccb19b2a7582d4f47e0000035fc66ca9d6006151f70035fc66ca9d60b615453a2000d7f44c66ca9d60b6151f80035fc66ca82d8547d0c13a000d7f19b2a7582d854e51f8
  | 8, 3, 9 => 0x35fc66ea9d60b6154f47e000d7f19b2aa59d60b6151f80035fc66ca9d60b6151f396000d7f19b2aa89d60b6151f80035fc66ca9d63082d8547e000d7f19b2a7582df36151f800377d7f19b2a757f58547e000c66ca9d60f82d8547c0c80035fbdeca9d60b6151f0960000035fc66ca9d5fd6151f70035fc66caa467582d8547e000e1b5fc66ca9d60b6151680035fc66eab2a7582d852e6000d7f39c66ca9d60b53d1f80035fc667582d8547c380da000d7f19b2a756156847c6f8
  | 8, 3, 10 => 0x35fc66ca82dcd6151f13a000d7f19b2a75999cd6151f80035fccaca9d60b6151f40200000377c66ca9d60b5c91f70035fd2b19b2a7582d1f25e000d7f3bc66ca9d60b6151f80035fc66ca9d60b6152347e35fc66ca9d60b6151f2e46f90035fca319b2a7582d852e6000d7f19b2aa09d5de6151f80035fc66ca9d60b614e837a000d7f19b2a7582d8553ce880035fc66ca9d60b6153b47e000d7f19bdeca9d60b57d1f80035fc66ca9d60b614b913a000e1b5fc66ca9d5cd6151f8
  | 8, 3, 11 => 0x35fc66caaba7582d852e6000d7f19b2a7582d854310080035fc66ca82d8547c9713a000d7f19b2a7593a0b6151f800381d7f19b2a7582d8547e000e2f5fc1aca9d60b6151f800000d7f19b2a7582dc3615c00d7f51c66ca9d5f36151f80035fd4719b2a5b82d8547e0000035fc667582d8553ce870035fc0aca9d60b6151f09635fccb19b2a7582d8547c1590034ac66ca9d60b6151f032000d7f19b2a7582d8547c4880035fc667582dcd6151f0e2000d7f3ec66ca9d60b6151f8
  | 8, 3, 12 => 0xd7f19b2aae9d60b6151f0fe400d7f19bdeca82d8547c4e80035fc66ca9d61482d8547e000d7f19b2aae82dcd6151f800000d7f19b2a7582d1f25dc00e2f5fc66ca9d5cd6151f80035fc66ca9d61e82d1f25e000d7eca9d60b7e18547c2580035fc66ca9d60b53d1f33e000d7f19b2a7582d4f47ca480035fc66caaee7582d852e6000d7f199d60b6151f25c3880035fd2b19b2a756151f1be000d7f19b2a7582dd96151f80035fd1f19c1aca9d58547e0000035fc66ca93dcd6151f7
  | 8, 3, 13 => 0x35fc66ca9d60b7051f402000d7f19b2a759860b6151f80035fc66caa767582d8547e000d7f19c1aca9d5cd6151f80035fc66ca8e22582d8547e000d7f19bde7582d8547c3880035fc66ca9d65a82d8547e000d7f19b2a758e20b614e880035fc66ca9d60b6151f012000d7f45c66ca9d60b6151f80035fc66ca9d60b71d852e6000d7f19b2a759020b53d1f80035fc66ca9d5cd7258547e000ddf5fc66ca9d60b47c9780035fc66ca9d60b53d4b47e000d7f19b2a7582d8547c258
  | 8, 3, 14 => 0x35fc66ca9d60b614b91be0000035fc66ca9d58547c6f700319b2ab29d60b6151f032000d7f19b2a7582d8547c0d80037cd7f4ac66ca9d58547e0000035fc66ca9d6036151f70035fc66ca9d60b6151f3ce000d7f19b2a0b6151f1384680035fc66ca9d60b6151f342000ddf19b2a7582d8547c0c800386c66caaee7582d8547e000d7f19b2a7582d853a0db80035fc66caaca7582d1f25e000d7f19b2a7582d8547ca8800000c66ca9d60b6151f031c00d7f19bfeca9d60b6151f8
  | 8, 3, 15 => 0x35fc67029d60b6151f0e2000d7f19b2aa69d60b6151f80035fc66ca9d65782d8547e000ddb5fc66ca9d60b6151f800000d7f32b2a7582d85401c00dd35fc66ca9d60b6151f800000d7f19b2a7582d7747dc00d7f19c0aca82d8547c4e80035fc66ca8720b6151f13a000d7f56c66ca9d60b6151f80035fc66ca9d5cd6151f432000ddf5fc66ca9d58547c6f80035fc66eeb2a7582d8547e0000035fc66ca9d5cd53d1f70035fc66ca9d60b47c9722e000d7f19b2a7582d8547c668
  | 8, 4, 0 => 0x35fc66ca9d63282d8547e000d7f19b2a7582dc36157280035fc66ca82df86151f13a000d7f19b2a75735ca6151f80035fc66ca9d64982d1f25e000dcb5fc66ca9d60b53d1f80035fc66caa827582d853a2000d7f19b2a7582d8547cd580035fc66caa567582d8547e000d7eca9d60b6151f2e425800319b2a7582d8547c0c02e000d7f19b2a7582d8547ccd80035fc66caaca756151f1be00000386c66bb9d60b6151f70035fcbb19b2a7582d8547e000d7f19b2a7582d8547c888
  | 8, 4, 1 => 0x35fc66eab2a7582d853a2000d7f19b2a7582d8547c2e80035fc66caa267582d853a200000381d7f19b29cd6151f7d7f19b2a758e20b6151f1be400d7f19b2a7582dc747cd280035fc66ca9d60b614b92be000c66ca9d64982d8547c0c80035fc66ca9d60b53d1f032000d7f19b2a7582de06151f80037cd7f19b2a7582d852e6000d7f19b2a759920b6151f80035fc66ca9d60b71d8537a000d7f199d60b7e18547c38800000d7f56c667582d8547dc00d7f19b2a7582dbc6151f8
  | 8, 4, 2 => 0x35fc66dfb2a7582d852e6000d7f19b2a7582dee47c97800000d7f19b2a7582d853cdc00d7f19b2a7582d852e4b5800319b32ca9d60b6151f032000d7f19b2a7582d976151f80035fc66ca9d60b6f58547e000d7f19b2a7582d8547cce800319b2a7582d855c91f032000d7f51b2a7582d8547c2580035fc66ca9d60b614e813a000d7f19b2a7582d6853d1f80035fc66ca9d6496151f1be000d7eca9d60b6154547c2580035fb2a7596e0b6151f096000d7f19b2a7582d7247c978
  | 8, 4, 3 => 0x35fc66ca9d66682d8547e000d7f19b2a0b6151f2e44e80035fb2a7582d8547cde096000c66ca9d60b7b98547c0c80035fb2a7582d8553d1f096000d7f19b2aa082d855151f80035fc66ca9d5855c91f1be000d7f19b2a9c9d60b6151f80035fc66cfb2a7582d8547e0000035fc42ca9d60b6151f70035fc66cab0a7582d8547e000d7f19b2a9e9d60b6151f800379d7f19b2a757358547e000d7f19b2a7582d8547c1f80035fc66ca9d5cd6151f25e000e1b5fc66ca9d60b6151f8
  | 8, 4, 4 => 0x35fc66caa127582d8547e0000035fb2a7582d852e42570035fc66caaba7582d853a2000d7f19b2a7582d85360b980035fc66ca9d60b6151f46a000d7f19b2a7582d3c47c9780035fc66d2b2a7582d8547e000d7f19b2a758e20b71d8580035fc66ca9d60b6156e47e000e375fc66ca9d60b6151f80035fc667582d8547cb90e2000d7f3bc6706b2a7582d1f80035fc66f7b2a757358547e000d7f19b9aca9d60b6151f80035fc66ddb2a7582d8547e000d7f19b2ab79d60b6151f8
  | 8, 4, 5 => 0x35fc66ca9d67182d8547e000d7f19b2a5b82d8547c4e80035fc66ca9d60b6151f022000d7f19b2a839d60b614b9800319b2a7582d854f11f032000d7f199d60b6152f47c3880035fc66caaee7582d853a2000d7f19c12ca9d60b6151f80035fc66ca9d60b6151f346000dcb5fc66ca9d60b6150c80035fc66ca9d58547c6f18e0000035fc66c29d60b6151f70035fc66f9b2a7582d8547e000d7f19b2a7582d8547cd780035fc66ca9d5ee6151f1be000d7f19b2a759520b6151f8
  | 8, 4, 6 => 0x35fc66ca9d5854f11f1be35fc66ca9d60b6151f1bc4e90038bd7f19b2a7582d8547e000d7f19c0aca9d5cd6151f80035fd4719b2a0b6151f13a000d7f199d60b6154547c38800000d7f19b2a7582dc7349c00d7f19b2a7582dc7614e880035fd6319b2a7582d852e6000d7f19b2a7593e0b47c9780035fc667596e0b6151f0e2000d7f4ac66ca9d60b53d1f80035fc66ca9d64d82d8547e000d7f19b2a759a20b6151f80035fc66ca9d60b614d22e6000d7f19b2a0b6154547c4e8
  | 8, 4, 7 => 0x35fc66caa627582d8547e000d7eca9d63882d8547c2580035fc66ca9d66b82d8547e000d7f19b2a758fa0b6151f80035fc66ca9d60b614b90e2000d7f19b2a7582de247c9780035fc66cab027582d8547e000d7f19b2a758d18547d0080035fc6706b2a7582d8547e000d7f19b2a756698547c6f80035fc66e7b2a7582d8547e000c66ca9d64f82d8547c0c80035fd47199d60b6151f0e2000d7f19b2a7582dc96151f8d9b5fc66ca9d60b6151f1be400e075fc66ca9d6006151f8
  | 8, 4, 8 => 0x35fc66feb2a7582d8547e000d7f19bbeca9d60b6151f80037fd7f19b2a7582d8547e000d7f199d60b6151f37838800384d7f19b2a7582d8547e000c66ca9d60b7898547c0c80035fc66ca9d60b615002e6000d7f199d60b6154f47c3880035fc66ca9d64f6151f1be000d7f19b2a929d60b47c97800000d7f19b2a7582d6447dc00d7f19b2a757e1cd6151f80035fc66ca9d60b614e81be000d7f19b2a0b6151f3784e80035fc66ca82d8553d1f13a000d7eca9d60b6151f094218
  | 8, 4, 9 => 0x35fc66ca9d60b6151f0160000035fc667582d852e43870035fc66caac27582d8547e000d7f4dc66ca9d60b6151f80035fc66df9d60b6151f3a2000d7eca9d60b6151f3a02580035fc66ca9d60b6151f332000d7f19b2a7582d8547c3680035fccb19b2a7582d852e6000ddf5fc66ca9d60b53d1f800319b2a929d60b6151f032000d7f19b2a7582d854dd1f800000d7f19b2a0b614b9139c00d7f19b2a7582d8547d0c800000d7f19b2a7582d4f47dc00d7f19b2a7582d854bc388
  | 8, 4, 10 => 0x35fd2b19b2a6182d8547e000d7f58b2ab29d60b6151f80037cd7f19b2a7582d853a2000d7f19b2a7582dca6151f80035fd1f19b2a7582d8547e000d7f19b2a929d58547c6f800372d7f0ab2a7582d8547e000d7f5ec66ca9d60b6151f80035fc66caaca7582d4f47e000d7f19b2a7582d8547d0e80036ad7f19b2a7582d8547e0000035fc66ca9d60b6151a70035fc66ca9d60b6758547e000d7f26c66ca9d60b6151f80035fc66ca9d5e26151f1be000e1b5fc52ca9d60b6151f8
  | 8, 4, 11 => 0x35fc66ca8e20b6151f13a000d7f19b2a757358547cb980035fd3b19b2a7582d8547e000d835fc66ca9d60b6151f800319b2a7582d8548d1f032000d7f19bc6ca9d60b6151f80035fcfb19b2a7582d1f25e000d7f19b2a979d60b6151f80035fb2aa09d60b6151f096000dbb5fc66ca9d60b6151f80035fc66ca9d60b6151f0be000d7f19b2a7582d855a91f8d7f19b2a7582d8547c6f1aa4000035fc667582d854bc3870035fd1b19b2a7582d8547e000ddf19b2a7582d855c91f8
  | 8, 4, 12 => 0x35fc66ca9d63882d85362000d7f55c66ca9d60b6151f800000d7f58aca7582d8547dc00d7f19b7eca9d60b614e880035fc66ca9d60b6151f056000d7f06b2a7596e0b6151f80035fbaaca9d60b6151f096000d7f199d63882d8547c3880035fc66ca9d60b5c94547e000d7f19b2ab19d60b6151f80035fc66ca9d60b6151f10a000e0b5fc66ca9d60b6151f800381d7f19b2a7582d1f25e000cfb19b2a7582d8547c0c80035fc66ca9d60b6154147e000d7f19b2a7582dcd6151f8
  | 8, 4, 13 => 0x35fc66ca9d5cd6154547e377d7f19b2a7582d8547c9790035fc66ca9d65b7358547e000d7f19b2a0b6151f3a04e80035fc66ca9d60b47c97096000d7f19b2a7582d8547c07800000d7f19b2a6182d8547dc00de75fc66ca9d60b6151f80035fccb19b2a7582d8537a000d7f19b2a7582d8547c978dcb5fc66ca9d60b6151f2e6400d7f3ec66ca9d58547c6f80035fb2a7582d8547c4e096000e0719b2a7582d8547c0c80035fc66cab1a7582d8547e000d7f19b2a759260b53d1f8
  | 8, 4, 14 => 0x35fc66f7b2a7582d8547e0000035fc66df9d60b614e8700000d7eca9d60b614e8095c00d7f19b2a7582d855251f80035fc66ca9d60b614e8362000c66ca9d60b6151f0940c80035fc66ca9d60b6151f0b2000d7f51c66ca9d5cd6151f80035fc66ca9d60b5c94f47e000e075fc66ca9d58547c6f80035fc66ca9d64882d8547e00000319b2a7582d1f25c0c70035fc6705b2a7582d8547e000d7f19b2a7597a0b6151f80035fc667582d8547ce80e2000d7f19b2a7582de16151f8
  | 8, 4, 15 => 0x35fc66ca9d5cd6154f47e000d7f19b2a7582d853a0d280035fc66ca9d60b7b94f47e000d7f19a827582d8547c3880035fc66ca9d58547c6f0960000035fc66ca95e0b6151f70035fc9319b2a7582d8547e000d7f19b2a7582d8547ca6800000d7f19b2a7547c971bdc00d7f19b2a7582d8547cb380035fc66caa820b6151f13a000d7f19b4eca9d60b614b98df35fc66ca9d60b6151f1be400d7f19b2a7587e0b6151f80035fc66ca9d5cd6153847e000d7f19b52ca9d60b6151f8
  | 8, 5, 0 => 0x35fcc319c1aca9d60b616000d7f19baaca82d8547c4e80035fb2abb9d60b6151f09600000319b2a756151f1bc0c70035fc66ca9d60b47c97222000d7f19b2a7582d8547c6180035fc66ca9d60b614b92b2000d7f19b2a7582d855dd1f80035fc66ca82d8547c4e1160000035fc66ca9d60b7051f700000d7f19b2a7582d5a47dc00d7f19b2a7582d8547c4680035fc66ca9d5cd6151f37a000d7f58c66ca9d60b614e880035fc66ca9d60b6151f00e000d7ecaaba7582d8547c258
  | 8, 5, 1 => 0x390d7f19b2a7582d8547e000d7f19b2a7582d85400e880035fc66ca9d6287358547e000d7f199d60b6151f1383880037cc66ca9d60b7e18547e000d7f19b2a756151f1bc6680035fc66ca9d60b53d4247e000d7f19b2a7591a0b6151f80035fc66ca9d60b53d3c47e000d7f19b2ab59d60b6151f80035fc66ca9d60b614e80e2000d7eca9d60b71d8547c2580035fc66ea9d60b6151f0e20000035fc66ca9d5cd614b970035fc6702b2a7582d8547e000d7f19b2a758720b6151f8
  | 8, 5, 2 => 0x35fc66ca9d60b6151f2a6000e075fc42ca9d60b6151f80035fc66ca9d60b6151f31a0000035fc667582d853a0387d7f19b2abb9d60b6151f0e2400d7f58c66ca9d60b61508800000d7f0ab2a7582d8547dc00d7eca9d60b6151f1bc2580035fccb19b2a7582d853a2000d7f19b2a7593e0b53d1f800000d7f19b2a0b614e8139c00d7f19b2a8a9d60b6151f80035fc66ca9d60b7e18547e000dcb5fc66ca9d60b614b980035fc66f3b2a7582d8547e000d7f19c02ca9d60b6151f8
  | 8, 5, 3 => 0x35fc667582dc76d18547e000d7f19b2a758e1cd6151f80035fc66ca9d62f82d8547e000d7f19b2a7582d852e40c8
  | 9, 0, 0 => 0xd7f19b2a7582dc76151f8d7f19b2abb9d60b6151f8d7f19b2aae9d60b6151f80035fc66ca9d60b614e87d7f19b2a7582d8547c4e8d7f19baaca9d60b6151f8d7f19b2aa09d60b6151f8d7f19b2a7582d8547ce88d7f19b2a758e20b6151f80035fc66ca9d60b614b97d7f19b2a7582d8547cde8d7f19b2a7582d8553d1f8d7f51c66ca9d60b6151f8d7f19b2a7582d855151f8d7f19b2a7596e0b6151f8d7f19b2a7582d8547cb98
  | 9, 0, 1 => 0xd7f19b2a7582d855a11f8d7f19b2a7582d8547c0c8dcb5fc66ca9d60b6151f80035fc66ca9d5cd6151f70035fc667582d8547c387d7f32c66ca9d60b6151f80035fc66ca82d8547c4e7d7f19b2a7582d8547d008d7f19b2a7582d8547c388d7f58c66ca9d60b6151f8d7f19b2a7582d8547cd280035fb2a7582d8547c257d7f19b2a7582d8547cd88d7f19b7eca9d60b6151f8df35fc66ca9d60b6151f8d7f19b2a7582d8547c6f8
  | 9, 0, 2 => 0x319b2a7582d8547c0c7d7f19b2a7582d8547c2580035fc66ca9d60b47c977e075fc66ca9d60b6151f8d7f3ec66ca9d60b6151f8d7f19b2a929d60b6151f8d7f19b2a7582de26151f8d7f19b2a7593e0b6151f8d7f19b2a7582d854f11f8d7f19b2a7582dee6151f8d7f19b2a7582d855c91f8d7f19b2a759260b6151f8d7f19b2ab29d60b6151f8ddf5fc66ca9d60b6151f80035fc66ca9d60b6151f7d7f4ac66ca9d60b6151f8
  | 9, 0, 3 => 0xd7f19b2a7582df86151f8d7f19c0aca9d60b6151f8d7f19bdeca9d60b6151f8d7f19b2a7582d8547c978d7f19b2a7582dcd6151f8d7f19b2a7582d8547d0c80035fc66ca9d60b53d1f7d7f19c1aca9d60b6151f8e2f5fc66ca9d60b6151f8d7f19b2a7599a0b6151f8e1b5fc66ca9d60b6151f80035fc66ca9d58547c6f7
  | 10, 0, 0 => 0x35fc66ca9d60b6151f7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1cf1c78e3301f3dbc000000000000cdb66daab9cf3720000000000ff324992554630c8d0000000000e30e3871ccfe0c24300000000001f01f80fc3c1fc1c0000000000000fff8003fc003fc00000000000000007ffffc00003f000000000000000000003ffffff
  | 0, 1 => 0xfe003ffff00000000000003fc0001fffffff000007ffffc00003f001fffffff0000000000000003f0000000000fffffffffffffffff0000000000ffffffffffc0000000000000000fffff800003ffffc00000000000ff0007ffc03ffc03f0000000000e0fe07f03c3e03e3f
  | 0, 2 => 0x1c738e66000000000039cf372ffe38c7199ff324992554630c8dffe38c719900000000000630c8dffe07c0f87e30e3871ccfe0c243ffe07c0f8700000000003e0c243f0fffc007f1f01f80fc3c1fc1c0f0fffc007f000000000001fc1c00fe003ffff00fff8003fc003fc0
  | 0, 3 => 0xffe000000000000000003ffffc0f01ffc0000ff0007ffc03ffc03ff01ffc000000000000003ffc03f0f0003ff80e0fe07f03c3e03e3f0f0003ff8000000000003e03e3f001f83f0781cf1c78e3301f3dbc001f83f078000000000001f3dbc001c738e6600cdb66daab9cf372
  | 0, 4 => 0xffffffffff00fff8003ffffffffffffffffff000007fffffffffffffffffffff00000000003ffffffffffffffff00000000003ffffc0ffffffffff00000000003ffc03fffffffffff000000000039cf372ffffffffff00000000000000000ffe0000000fffff800003ffffc0
  | 0, 5 => 0x38c71990000019255400000d00007c0f8700000071ccc000003f0fffc007f0000000fc3c1fc1c0001ffc007f0000000fc3c000000000003ffff000000003fc000000fffffffffffffffffffffffffffffffffffffffffffffffc000000ffffffffffff324992557ffffff
  | 0, 6 => 0x1fffffff000007ffc0000003f001fffffff000000000000000000000000000000007ffffc000000001ffc0000000007ffc0000003f000003ff80000007f03c000003f001ff3fe7e000007efbb800003e001f83f0780000078e33000003c001c738e660000066daa8000032
  | 0, 7 => 0xe000007f0001f80003c0001c000e000007f00000000000000000ffffffffff000007fffffffffffffe0000000000007fffffffffc0001ffffffffffffffffffffffff001ffffffffffff800003ffffc0001fffffff00ffffffffc003fff001fffffff000007ffffc00003f
  | 0, 8 => 0xf0003ffe600ffb0003e8003f400f0003ff8000fe00003c0003e00000003f07800f1c000330003d800000038e6600cdb0002a80033400fe000719900324800154000c800fe0000f87000e38000cc00024000fffc007f0001f80fc3c0001c0f0fffc007f0001f80003c1fc1c0
  | 0, 9 => 0xfe003ffff00ffffffffc003fff0fe003ffff00fff8003fc003fc00fe003ffff00fff800000003fc00fe003ffff000000000000000000f0003ff8000fff8003fc003e00000000000000fff8003fc0000000fe003ff8000fff8003c0003fc00fe000000000fff800000003fc0
  | 0, 10 => 0xfffffffff00ffffffffc003fff0ffffc000000ffffffc00003fff0fffffffff00fff80fffc003fc0ffffffffff00fff8003fffffffff01ffc000000fff8003ffffc03fffffffffff00fff8003fc1fffc00fe003fffffffffffffffffffff0fe003ffffff0007ffc03ffc03f
  | 0, 11 => 0xffe38fffff1ffff8027fc033fc0f0fffc007f1f0048024141fc1c0f0e38c00191f004802414030080f0e07c007f0301f801c3c00c1c0f0e07c0f8703003871ccc00c043f0fffc007f0300380fc3c00c040f0fffc007f03003801c0c1fc1c0f0e07c000703003801c0c00c040
  | 0, 12 => 0xf0fffc00001f01f80fc001fc1c0f0e00000001f01f8000001fc1c0f01ffc00781f01c00fc301fc180f01ffc00661f01b00fc281fc140f01ffc00001f00000fc001fc000001f8000781c01c00e0301f0180001c7000660001b00d8281cc140ffffffffff1ffff8027fc1fffc0
  | 0, 13 => 0xf0fffc007f1f01f80fc3c1fc1c0f0fffc007f1f01f8000001fc1c0f0fffc007f1f00000fc001fc000f0fffc007f1c01c00e0301f0180f0fffc007f0001b00d8281cc140f0fffc007f00000000000000000f01ffc00001f01f80fc3c1fc00000000000001f01f80fc3c000000
  | 0, 14 => 0xf0003ff801f01f80fc3fe03e3fffffffffff1f01f80fc3c1fffc0f0ffffffff1f01f80fc3c1fc1fff0fffc007fffffffffffffffffff0fffc007fe0fe07f03c3e03e3ff0fffc007fff0ff87fcffffc3c3f0fffc007f1ffff80fffc1fffc0f0fffc007f1f01ffffffc1fc1ff
  | 0, 15 => 0xfffffc71ff1f33f80fd7c1fcdc0fffffc0fff1f0ff80fcfc1fc3c0f0ffffffff1f01ffffffc1fc1fff0e003ff801f01fff03c01fc1fff0fffc71ff1f01f99fd7c1fc1cdf0fffc0fff1f01f87fcfc1fc1c3f0ffffffff1f01f80fffc1fc1c0ffffffffff1f01f80fc3fffffff
  | 1, 0 => 0xffe38c0199ff024812454630081ffffffffffe3020fffffc60003fffe07c0f87e3020810447e0c243ffe00c0181ff324992554630c8dffe00c0181e30e3871ccfe0c243ffe00c0181e3020810444600001ffffffffff1ffff80fffc1fffc0ff1fffff801ffe000ffc01ffe00
  | 1, 1 => 0xffe0000f80e30e38700c3e0c243ffe0700e06e30e386188be0c242ffe0000000e30e3800003e0c240f0007c0000e3000071c03e0c0030f00000f80e00e00700c3e00203001c700e66000db06d8ab9cc3420000700e0600cdb66daab9cf3720000700e06000c306188b80c242
  | 1, 2 => 0xffe07c0f87e30e3871ccfe0c243ffe07c0f87e30e3800003e0c240ffe07c0f87e3000071c03e0c003ffe07c0f87e00e00700c3e00203ffe07c0f8700000000000000000ffe0000000e30e3871ccfe0c2400000000000e30e3871ccc000000ffe07c0000e30e3871c03e0c243
  | 1, 3 => 0xffffffffffe30e3871ccfffffff001f83f078e30e3871ccc1f3dbcffffffffffe30e3871ccfe0c27fffe07c0f87fffffffffffffffffffe07c0f871cf1c78e3301f3dbcffe07c0f87ff0ff87fcffffc3c3ffe07c0f87e3fff871fffe0ffc3ffe07c0f87e30e3ffffffe0c27f
  | 1, 4 => 0xf1f800ff8fc0fc07e0f3ff0383ffe07fffffe3fff871fffe0ffc3f0007ff078e3f1c071f33e0fd83ffffffffffe30e3ffffffe0c27fffff83f078e30e3f8e333e0c27cffe3fc7f9fe30e39f3ddfe0c24ffffffc0fffe30e387fcffe0c243ffe07fffffe30e3871fffe0c243
  | 1, 5 => 0xffe0000000ff324800000630c80f0038c0000ff00019240063000d0f0003ff80e0320190143e03e3f0f00007180e0320190140600c0d001f83f0781c3041821101f3dbc00038070181cf1c78e3301f3dbc00038070181c304182110030c8cfffffc0fffff0ff87fcffffc3c3
  | 1, 6 => 0xffe38c7199ff324800000630c80ffe38c7199ff00019240063000dffe38c719900000000000000000ffe0000000ff324992554630c800000000000ff324992554000000ffe38c0000ff324992400630c8dffe0007180ff324990140630c8dffe3807018ff324982110630c8c
  | 1, 7 => 0xffffffffffff324992554630cbfffe38c7199fffffffffffffffffffe38c719900cdb66daab9cf372ffe38c7199fffff9927fc633fcdffe38c7199ff324fffffc630cbfffe38c7199ff324992557ffffffffe38c7199ff324992554630c8dffe38c7199ff324992554000000
  | 1, 8 => 0xf0038f8e66ffcdb1926a863334dffffffffffff324fffffc630cbffffc738e66ff324e6daa8630cb2ffe3fc7f9fff3249f3ddc630c8ffffffc71ffff32499fd7c630c8dffe38fffffff3249927fc630c8dffffffffffff324992557ffffff001c738e66ff3249925579cf372
  | 1, 9 => 0xc180000001c3100001c0000000000060c0001c0030000003800000c00600200003030ffe3fc7f9fff3e79f3ddfe3cecf0003f07e1e1c3c71e399b83cecefffffc71ffff33f99fd7c7fcdcd0f1c7071e6e033b19d9687ccd4dffe38ffffffffff9927fc633fcd
  | 1, 10 => 0x38e0000000000000000000000000000000cc0660280000000000000000000cc0000003803200000000000000000660003800032fffc0f81e1e3c38e1c6647c3131001c03806000c1860c2201c3130001c03806000000000000000000000000000000c1860c220000000
  | 1, 11 => 0x1c738e660000066d8039cf372001c7000000000066d8039cc032001c7000000000000000000000000000000000000066d8000000000000000000000000000039cc000001c038e6000cd866c2a39c3332f0e38f8e191fcc4e626978332b20000038e0000cc0660283803232
  | 1, 12 => 0xcdb0000000000000000000000000000000039cc000000000000000000000000000000000000000000cdb000000000000001c738e0000cc066da839cf232001c73806000c1866da239cf1320ffc70719900324e6d9579cccb2001c700e06000c366d88b9cc272
  | 1, 13 => 0x3800000cdb6002039cf37000038c719900cdb1925579cf34d0000700e0600cdb06188b9cf342001c70006600cdb00d82b9cf3400000038e6600cdb0002ab9cf340001c738e6600cdb0000039cf372000000000000cdb66daab9cf372000000000000cdb0000039cf340
  | 1, 14 => 0x38e0000cdb6602839cf3720000038e0000cdb0000039cf340000000000000cdb6602839cf340000000000000cdb6600039cf372001c03806000cdb60c2239cf370001c03806000cdb0000039cf340000000000000cdb60c2239cf340001c00000000cdb60c0039cf370
  | 1, 15 => 0x1c738e0000cdb66da839cf372001c73806000cdb66da239cf372001c70000000cdb66d8039cf372001c70000000cdb0000039cf340001c7000000000066d8039cc032000000000000cdb66d8039cf340001c038e6000cdb66c2a39cf372
  | 2, 0 => 0xcdb66daa8000000000000000000cdb0000039cf340001c70000000cdb66daab9cc0320000038e0000cdb66daab803232001c03806000cdb66daa81c3130ffe38c719900cdb66daa8630c8d0000700e0600cdb66daab80c242000000000000cdb66daa8000000
  | 2, 1 => 0x1c738e6600cc0660283803232001c738e6600c1860c2201c3130001c738e66ff324992554630c8d001c738e6600000000000000000001c70000000cdb66daab9cf3720000038e0000cdb66daab9cf372001c03806000cdb66daab9cf370000000000000cdb66daab9cf340
  | 2, 2 => 0x1c738e6600cdb60c2239cf370001c738e6600cdb0000039cf340001c738e6600cdb000000000000001c738e6600cc066da839cf232001c738e6600c1866da239cf132001c738e660000066d8039cc032001c738e660000066d800000000001c738e66000000000039cc000
  | 2, 3 => 0x1c738e6600cdb66daab9cf372001c738e6600cdb66daab9cf340001c738e6600cdb66daab9cc032001c738e6600cdb66daab803232001c738e6600cdb66daa81c3130001c738e6600cdb66daa8000000001c738e6600cdb66d8039cf372001c738e6600cdb6602839cf372
  | 2, 4 => 0x1c73ffff00cdb66dbff9cf372ffffffffff00cdb66daabffffff001ff3fe7e00cdb66daab9ffffe001fffffff00cdb66daab9cf37f001c738e66fffffffffffffffff001c738e6600fffe6dbff9cfff2001c738e6600cdb7fffff9cf37f001c738e6600cdb66daabffffff
  | 2, 5 => 0x1fffffff00cdb7fffff9cf37f001fffffff00cdb66daab9cf372001c738e6600cdb7fffff9cf372001fff8e6600cdb7ffeab9cf37f001c73ffe600cdb7fdbeb9cf37f001ff3fe7e00cdb7efbbb9cf37e001c7f8fe700cdb67deef9cf373001fff8e7f00cdb66febf9cf372
  | 2, 6 => 0xfffc7f8fe7e3cfbe7deeffcf373fffc7f8fe7e30e3871ccfe0c243ffe07c0f87e3cfbe7deefe0c243f0ffff8e7f1fcdfe6febf9ff3f2f0fffc007f1fcdfe6febc1fc1c00ffc73ffff00fffe6dbff9cfff2001c738e6600fffe6dbff9cf372001c73fe7e00fdf66dbbb9cfff2
  | 2, 7 => 0xf0e07ff00703f03f81f0c00fc7c0f0003ff8000f00780303e03e3f001f83f07800f007803001f3dbc000003f00000f00780300003c3c000003f00000000000000000000000000000000f00780300000000000000000000f00000000003c0000000000000000078000000003c
  | 2, 8 => 0xfff800f871c0e3f8e0cc1f027c001f83f0781c00078e0001f3dbc001f8000001c00078e0001f003c001f8000000000000000000000000000000001c00078e00000000000000000001c0000000001f0000001c03f06000f1878c3201c3d3c000383f0181cf04782310033cbc
  | 2, 9 => 0x1cf1c0000001f3d8000000000001c0000000001f0000000000000000f00000000003c0000000000000000000000000000000000000001cf1c000000000000001f83f0001cf0078e3001f3c3c001f8380601cc1878e2201f313c001f8070181c30478e1101f0cbc
  | 2, 10 => 0x1c0000001cf1c60c0001f3db000000380001cf1c6002001f3db000038070181cf1c1821101f3d8c00007c0f871cf1c071ccc1f3d83001f8000781cf1c00e0301f3d80000003f0781cf1c0003301f3d80001f83f0781cf1c0000001f3dbc00000000001cf1c78e3301f3dbc
  | 2, 11 => 0x3f0001cf1c7803001f3dbc000003f0001cf1c0000001f3d80000003f00000f00780300003c3c00000000001cf1c7803001f3d8000000000001cf1c7800001f3dbc001c0380601cf1c60c2201f3db0001c0380601cf1c0000001f3d8000000000001cf1c60c2201f3d80
  | 2, 12 => 0x1f83f0001cf1c78e3001f3dbc001f8380601cf1c78e2201f3dbc001f8000001cf1c78e0001f3dbc001f8000001cf1c0000001f3d80001f8000001c00078e0001f003c00000000001cf1c78e0001f3d80001c03f0601cf1c78c3201f3dbc
  | 2, 13 => 0x1c0380601cf1c78e3301f3db000000000001cf1c78e3301f3d8000000000001cf1c0000001f3d80001f8000001cf1c78e3301f003c000003f0001cf1c78e330003c3c001c0380601cf1c78e3301c3130ffe07c0f871cf1c78e333e0c24300000000001cf1c78e330000000
  | 2, 14 => 0x1f83f07800f00780300003c3c001f83f07800f00000000003c00001f83f0780000078000000003c001f83f07800c1860c2201c3130001f83f078e30e3871ccfe0c243001f83f07800000000000000000001f8000001cf1c78e3301f3dbc000003f0001cf1c78e3301f3dbc
  | 2, 15 => 0x1f83f0781cf1c7803001f3dbc001f83f0781cf1c60c2201f3db0001f83f0781cf1c0000001f3d80001f83f0781cf0078e3001f3c3c001f83f0781cc1878e2201f313c001f83f0781c00078e0001f003c001f83f0781c0000000001f0000001f83f07800f1878c3201c3d3c
  | 3, 0 => 0x1f83f0781cffff8e3fc1f3ffc001f83f0781cf1c7ffffc1f3dbf001f83f0781cf1c78e3301f3dbc001f83f0781cf1c78e3301f3d80001f83f0781cf1c78e3301f003c001f83f0781cf1c78e330003c3c001f83f0781cf1c78e330000000001f83f0781cf1c78e0001f3dbc
  | 3, 1 => 0x1ff3fe7e1cf1c7efbb81f3dbe001f8ff1f91cf1c79e7741f3dbd001ffff07f1cf1c78ff3c1f3dbc001f83ffff1cf1c78e3fc1f3dbcffffffffff1cf1c78e333ffffff001fffffff1cf1c78e3301f3dbf001f83f078fffffffffffffffff001f83f0781ff1ff8ff3c1ffdfc
  | 3, 2 => 0xfff83ffff1cffff8e3fc1f3ffc001f83f0781cffff8e3fc1f3dbc001f83fe7e1cfdf78e3b81f3ffc001fffffff1cf1c7ffffc1f3dbf001fffffff1cf1c78e3301f3dbc001f83f0781cf1c7ffffc1f3dbc001ffff0781cf1c7fff301f3dbf001f83fff81cf1c7fe3f01f3dbf
  | 3, 3 => 0x1c738e6600cdb7edaab9cf37e000003fe0000fc07e0383803e3effff8ff1f9fff3cf9e7747f3dbdffff8ff1f9ff324992554630c8dffe38ff199fff24f92754633cbdf0fffff07f1ff1ff8ff3c1ffdfc001f83f0781ff1ff8ff3c1f3dbc001ff3f07e1cf1f78fb381ffdfc
  | 3, 4 => 0x1f83fe781cf1c78e3301f3dbc001f83f0781cfdc7ee3b01f3dbc001c73fe6600fdb7edbab9cff7e001c73fe6600cdb66daab9cf372001c738e6600fdb7edbab9cf372000003f00000fdb7803039cff7c001c738e6600fdb66daab9cff72000000000000fdb0000039cff40
  | 3, 5 => 0x1cfdf0000001f3d80001ff3f0781cf1c7efb339ffdbe001ff3f0781cf1c78e3301f3dbc001f83f0781cf1c7efb301f3dbc001ff38e661ccdb7efaab9ff37e001ff38e6600cdb66daab9cf372001ff000001c0007ef8039fc03e001f83fe781cfdc7ee3b39f3fbe
  | 3, 6 => 0x1c738e661cf1c0000001f3d80001c738e6600cdb66daab9cf37200000000001cfdf66daa81f3d8000000000001cfdf0000039fffc000000000001cfdf0000001f3d80000000000000fdb0000039cff4000000000001cf1c0000001f3d80000000000000cdb0000039cf340
  | 3, 7 => 0x1c738e661cfdf7efbbb9cf372001c738e6600cdb66daab9cf37200000000001cfdf7efbb8000000001f83f0781cfdf78e3339ffffc001f83f0781cf1c78e3301f3dbc001f83f07800cdb0000039cf340001f83f0781cfdf78e3301f3dbc001c738e661cfdf66daab9ffff2
  | 3, 8 => 0x1ff3fe7e1cfdf7efbbb9ffffe001ff3fe7e1cfdf7efbb81f3dbc001ff3fe7e00fdb7edbab9cff7e001ff3fe7e1cf1c78e3301f3dbc001ff3fe7e00cdb66daab9cf372001ff3fe7e00000000000000000001f83f0781cfdf7efbb81f3dbc001f83f0781cf1c78e3301f3dbc
  | 3, 9 => 0xff0007ffc03ffc03f0000000000e0fe07f03c3e03e3f0000000000e00007f0003e0003f0000000000e0000000003e0000000000000000000078000000003c0000000000000000000000000000000000000e00007f00000000000000000000e0000000003e00000
  | 3, 10 => 0xe0cc07f0283e0003f0000000000e0cc07f0003e0323f0000038000e0c007f0203e0303f0f00007180e03207f0143e00c3f0f00000f80e00e07f00c3e0023f00e000007fe001fff003fe001ff000003ff80e00007f03c3e0003f0f0003ff80e00007f0003e03e3f
  | 3, 11 => 0x3fe00e0fc07f0383e03e3f000003f000e0f007f0303e03c3f000003f000e00007f0003e0003f000003f00000f00780300003c3c0000000000e0f007f0303e0003f0000000000e0f007f0003e03c3f0000038e00e0cc07f0283e0323f0000038e00e00007f0003e0003f
  | 3, 12 => 0xe0fe07f0003e0003f0f0003f000e0fe0780303e03e3c0f00038e00e0fe0660283e03e320f1ffc007fe0fe000fc3fe03e000f0003ff80e0fe0000003e03e3f0f00000000e0fe0000003e03e000f00000000000000000000000000000000000e0fe0000000000000
  | 3, 13 => 0xf0fffc007fe0fe07f03c01fc1c00000000000e0fe07f03c00000000000000000000000000000000000f0003f000e0fe07f0303e03e3f0f00038e00e0fe07f0283e03e3f0f00000000e0fe07f0003e03e3f0f00000000e0fe0000003e03e000f00000000e00007f0003e0003f
  | 3, 14 => 0xf00000000e0fe07f03c3e03e3f0f00000000e0fe07f03c3e03e00000003f000e0fe07f03c3e03c3f0000038e00e0fe07f03c3e0323f0000000000e0fe07f03c3e0003f0000000000e00007f0003e0003f000003f000e0fe07f03c0003c3c0000038e00e0fe07f03c3803232
  | 3, 15 => 0xf0003ff80e0000000003e000000f0003ff8000fc07e0383803e3e0f0003ff8000f00780300003c3c0f0003ff8000f00000000003c000f0003ff800000078000000003c0f0003ff8000cc06602838032320f0003ff801f01f80fc3c1fc1c00f0003ff8000000000000000000
  | 4, 0 => 0xf0003ff80e0fe07f03c00000000f0003ff80e0fe07f0003e03e3f0f0003ff80e0fe0780303e03e3c0f0003ff80e0fe0660283e03e320f0003ff80e0fe0000003e03e000f0003ff80e0f007f0303e03c3f0f0003ff80e0cc07f0283e0323f0f0003ff80e00007f0003e0003f
  | 4, 1 => 0xf0003ff80fffffffffffffffff0f0003ff80e3fe3ff1fcfe0fe7f0f0003ff80e0fffff03ffe03fff0f0003ff80e0fe07fffffe03e3f0f0003ff80e0fe07f03c3e03e3f0f0003ff80e0fe07f03c3e03e000f0003ff80e0fe07f03c3e0003f0f0003ff80e0fe07f03c0003c3c
  | 4, 2 => 0xf0003ffe6e0ffb7f03ebe03f7f0fe003ff99e0fe4ff03d7e03ebf0fe003ff87e0fe3ff03cfe03e7f0f1fffffffe0fe07fffffe03e3f0f0003ff80e0fe07fffffe03e3f0f0003ffffe0fe07f03ffe03e3fffffffffffe0fe07f03c3ffffff0fe003ffffe0fe07f03c3e03fff
  | 4, 3 => 0xffe38fff99fffe4ff27d7e33ebfffe07fff87e3fe3ff1fcfe0fe7f0f0003ff80e3fe3ff1fcfe03e3f0fe003ffffe0fffff03ffe03fff0fe003ffffe0fe07f03c3e03e3f0f0003ff80e0fffff03ffe03e3f0fe003ff80e0fffff03c3e03fff0f0003fff8e0ffc7f03f3e03fbf
  | 4, 4 => 0x1c738e6600cdb66daab9cf3720000000000e0cdb7fdaabe0003f001c700000e00007fd803fcc03f0000000000e00007fd803e0003f0000000000e00007f0003fcc03f0000000000e00007f0003e0003f0f1c03ffe0e0ff87fc3e3fc3f3f0f0003ff80e0ff87fc3e3e03e3f
  | 4, 5 => 0xf0003ff80e0ffb7f03c3fcff7f0f0003ff80e0fe07f03c3e03e3f0f0003ff80e0ffb7f03c3e03e3f0f1c738e66e0ffb66daabfcff720f00000000e0ffb000003fcff400f1c73ff80e0fe07fdbc3fcfe3f0f0003ff80e0fe07fdbc3e03e3f001c738e66e0cdb7fdaabfcf37f
  | 4, 6 => 0xf1c73ffe6e0fe07f03c3e03e3f0f1c73ffe600cdb66daab9cf3720f1c73ffe6000000000000000000f0003ff80e0ffb7fdbebe03e3f0f0003ff80e0fe07f03c3e03e3f001c738e66e0ffb7fdbeb9cf372001c738e6600cdb66daab9cf3720000000000e0ffb7fdbe8000000
  | 4, 7 => 0xf0003ff80e0fe07f03c3e03e3f0f1f83f078fcffc78e333ff3fbc0f00000000fcffc000003ff3f800f1f83ff80fcfe07fe3c3ff3e3f001f83f078fcf1c7fe333ff3dbf001f83f0781cf1c78e3301f3dbc001f800000fc0007fe003ff003f0f1c73ffe6e0ffb7fdbebfcff7f
  | 4, 8 => 0xf1f83fff81cf1c78e3301f3dbc0f1f83fff8000000000000000000f0003ff80fcffc7fe3f3e03e3f0f0003ff80e0fe07f03c3e03e3f001f83f078fcffc7fe3f01f3dbc001f83f0781cf1c78e3301f3dbc0000000000fcffc7fe3f00000000f0003ff80fcffc7f03c3ff3fbf
  | 4, 9 => 0xf000000000ff000000003ffc000f000000000000000000000000000000000000ff0000000000000000f1ff3fffefcfff7ffbfbffffff0f00000000fcfff000003ffffc0001ff00000fc0007ff803ffc03f0f1f83fff8fcffc7fe3f3ff3fbf0f1f83fff8e0fe07f03c3e03e3f
  | 4, 10 => 0xf000000000ff0007f0003ffc03ff000000000ff000000003ffc0000000000000ff0007f0003e0003ff01f800000ff00078e003ffc03cf01c700000ff00066d803ffc032f00003ffffff0000003ffffc000ffe0000000ff000000003ffffc0f01ffc0000ff000000003ffc03f
  | 4, 11 => 0xe00007f0003e0003f001f800000ff0007ffc001f003c001c700000ff0007ffc039cc0320fe003ffffff0007ffc00003fc00000000000ff0007ffc00000000000000000000000000000000000f01f800000ff0007fe003ffc03ff01c700000ff0007fd803ffc03f
  | 4, 12 => 0xf01ffc000000fff8003fc003fc0f01ffc000000000000000000000f000000000ff0007ffc03ffc03ff000000000ff0007ffc03ffc000001f800000ff0007ffc03ff003f001c700000ff0007ffc03fcc03f0000000000ff0007ffc03e0003f0000000000e00007fd803e0003f
  | 4, 13 => 0xf01ffc0000ff00078e003ffc03cf01ffc0000ff00066d803ffc032f01ffc0000ff000000003ffc000f01ffc0000e00007fd803fcc03ff01ffc0000e00007f0003e0003ff01ffc00001c0007ef8039fc03ef01ffc00001c00078e0001f003cf01ffc00000000066d8039cc032
  | 4, 14 => 0xf01ffc0000ffffffffffffffffff01ffc0000ff0007fffffffc03ff01ffc0000ff0007ffc03ffc03ff01ffc0000ff0007ffc03ffc000f01ffc0000ff0007ffc03e0003ff01ffc0000ff0007ffc001f003cf01ffc0000ff0007ffc00000000f01ffc0000ff0007f0003ffc03f
  | 4, 15 => 0xf0fffc007f1f01f80fc3c1fc1c0f0fffc007f00000000000000000f0fffc0019ff004fffc17ffc0bff01fffffffff0007fffffffc03ff01ffc0000ff0007fffffffc03ff01ffc007fff0007ffc3fffc03fffffffffffff0007ffc03fffffff0fffc007fff0007ffc03ffc1ff
  | 5, 0 => 0xf01c738e66ffcdb66daabfff372f000000000ffcdb000003fff340f01fff8e00ffcc07ffe83fff23ff01fff8060ffc187ffe23fff13ffffffc7199ff324fffd57ffccbffffffc0f87ff0e3fffccfffc27ff0fffc007fff01ffffc3fffc1fff0fffc007fff0007ffc03ffc03f
  | 5, 1 => 0xf01fff8e6600000000000000000f01ffc0000ffcdb7ffeabffc03ff01ffc0000ff0007ffc03ffc03f001c738e66ffcdb7ffeab9cf372001c738e6600cdb66daab9cf3720000000000ffcdb7ffea8000000f01ffc0000ffcdb7ffc03fff37ff01ffc0000ff0007ffc03ffc03f
  | 5, 2 => 0xf01ffc0000fff1c7ffc03fffdbff01ffc0000ff0007ffc03ffc03ff01f83f078fff1c78e333fffdbcf000000000fff1c000003fffd80f01ffff000fff007fff03fffc3ff01fff8e66ffcdb7ffeabfff37ff01fff8e66ff0007ffc03ffc03ff01fff8e6600cdb66daab9cf372
  | 5, 3 => 0xf01ffff078ff0007ffc03ffc03ff01ffff0781cf1c78e3301f3dbcf01ffff07800000000000000000f01ffc0000fff1c7fff33ffc03ff01ffc0000ff0007ffc03ffc03f001f83f078fff1c7fff301f3dbc001f83f0781cf1c78e3301f3dbc0000000000fff1c7fff30000000
  | 5, 4 => 0xf0003ff80e0fe07f03c3e03e3f0000000000fffe07fffc0000000ff1ffc0000fffe07ffc03fffe3fff0003ff80fffe07f03c3fffe3fff00000000fffe0000003fffe00f01ffffe7efffdf7fffbbfffffff000000000fffdf000003ffffc0f01ffff078fff1c7fff33fffdbf
  | 5, 5 => 0xff1fffffe6ffffb7fffebffff7fff1fffff80fffe07fffc3fffe3fff1fffff80ff0007ffc03ffc03fff1fffff80e0fe07f03c3e03e3fff1fffff8000000000000000000f01ffc0000fffe07fffc3ffc03ff01ffc0000ff0007ffc03ffc03f0f0003ff80fffe07fffc3e03e3f
  | 5, 6 => 0xfffff8000001f3d8000000000001cf1c0000001f3d800000000000fffff8000039cf340000000000000cdb0000039cf340001ffffffffffff80000000003f0000000000fffff800000000000000000000000000000000000000ff1ffffff8ffffc7ffff3ffffbf
  | 5, 7 => 0xffe00000001cfdf0000039fffc0ffe00000001cf1c0000001f3d80ffe000000000cdb0000039cf340ffe0000000000007ffffc00003fffe000000000000000000000000f000000000fffff800003ffc0000f00000000fffff800003e03e000000000000fffff8000039fffc0
  | 5, 8 => 0xffe0000000fffff8000001f3d80ffe0000000fffff800000000000ffe0000000fffe0000003fffe00ffe0000000fff1c000003fffd80ffe0000000ffcdb000003fff340ffe0000000ff000000003ffc000ffe0000000e0ffb000003fcff40ffe0000000e0fe0000003e03e00
  | 5, 9 => 0xffe003fffffffff8003ffffffc0ffe0000000fffff8003ffffffc0fffffffffffffff800003ffffffffe0000000fffffffffffffffffffe0000000fffff8003ffffffc0ffe0000000fffff800003ffffc0ffe0000000fffff800003ffc000ffe0000000fffff800003e03e00
  | 5, 10 => 0xfffffe6daa8000000fffc700000fffffe6d803fffff2ffe0038e00fffffe60283fffff2fffc038060fffffe0c223fffff0ffe38c7199fffff992557ffffcdffe07c0f87fffff871ccfffffc3ffe00c0181fffff810447ffffc1fffffc007ffffff80fc3fffffc0
  | 5, 11 => 0xfffc738e66fffffe6daabfffff2fffc738e66fffff800003ffffc0fffc738e6600cdb66daab9cf372fffc738e6600000000000000000ffe0000000fffffe6daabffffc0ffe0000000fffff800003ffffc0001c738e66fffffe6daab9cf372001c738e6600cdb66daab9cf372
  | 5, 12 => 0xffff83f07800000000000000000ffe0000000ffffff8e333ffffc0ffe0000000fffff800003ffffc0001f83f078ffffff8e3301f3dbc001f83f0781cf1c78e3301f3dbc0000000000ffffff8e330000000ffff800000ffffff8e003fffffcffe003f000ffffff80303fffffc
  | 5, 13 => 0xfffffff03c0000000ffe0000000fffffff0003ffffffffe0000000fffff800003ffffc0ffe000000000000000000000000fffff3fe7effffffefbbbfffffeffff83f078ffffff8e333fffffcffff83f078fffff800003ffffc0ffff83f0781cf1c78e3301f3dbc
  | 5, 14 => 0xffe003ff80fffffff03c3ffffffffe003ff80fffff800003ffffc0ffe003ff80e0fe07f03c3e03e3fffe003ff8000000000000000000ffe0000000fffffff03c3ffffc0ffe0000000fffff800003ffffc00f0003ff80fffffff03c3e03e3f0f0003ff80e0fe07f03c3e03e3f
  | 5, 15 => 0xfffffc000000000000000000000ffe0000000ffffffffc03ffffc0ffe0000000fffff800003ffffc0f01ffc0000ffffffffc03ffc03ff01ffc0000ff0007ffc03ffc03f0000000000ffffffffc00000000ffff83fff8fffffffe3f3fffffffffc73ffe6fffffffdbebffffff
  | 6, 0 => 0x3ffffff000000000000000000000000000ffffffff80fffffffffc3fffffffffffff078fffffffff33ffffffffffff8e66ffffffffeabfffffffffffc0000ffffffffc03fffffffffffc0000fffff800003ffffc0fffffc0000ff0007ffc03ffc03f
  | 6, 1 => 0xff0000000000000000000000000e0ffb7fdbe80000000000000000e0fe07f03c000000000000000001cfdf7efbb800000000000000001cf1c78e330000000000000000000cdb66daa8000000000000000000cdb00000000000000000000000000066d800000000
  | 6, 2 => 0xfffffff03c00000000000000000ffffff8e3300000000000000000fffffe6daa80000000000000000fffff8000000000000000000000fffe07fffc00000000000000000fff1c7fff300000000000000000ffcdb7ffea80000000000000000ff0007ffc00000000
  | 6, 3 => 0x1fffffffffffffffffc00003f001fffffff000007ffffc00003f0000000000fffffffffffffffff0000000000ffffffffffc630c8d0000000000ffffffffffc003fc00000000000ffffffffffc00003f0000000000ffffffffffc0000000000000000ffffffffc00000000
  | 6, 4 => 0xffe38c7199ff324992554630c8dffe07c0f87fffffffffffe0c243ffe07c0f87e30e3871ccfe0c243f0fffc007fffffffffffc1fc1c0f0fffc007f1f01f80fc3c1fc1c0f0fffc007f000000000000000000fe003ffffffffffffffc003fc00fe003ffff00fff8003fc003fc0
  | 6, 5 => 0x1c738e66000000000000000000000000000fffffffffff9cf3400000000000ffffffffffc000000000000000000cdb0000039cf340001c700000fffffffffff9cc0320000038e00fffffffffff803232001c038060ffffffffffc1c3130ffe38c7199ffffffffffc630c8d
  | 6, 6 => 0x1cf1c0000001f3d80001f800000ffffffffffc1f003c000003f000ffffffffffc003c3c0000000000ffffffffffc003c000000000000ffffffffffc00003c001c738e66fffffffffff9cf372001c738e66ffffffffffc000000001c738e6600cdb66daab9cf372
  | 6, 7 => 0x1ff3fe7e00cdb66daab9cf372001f83f078ffffffffffc1f3dbc001f83f078ffffffffffc000000001f83f0781cfdf7efbb81f3dbc001f83f0781cf1c78e3301f3dbc001f83f078000000000000000000000000000ffffffffffc1f3d800000000000ffffffffffc000000
  | 6, 8 => 0xf0003ff80e0fe07f03c3e03e3f0f0003ff80000000000000000000f00000000fffffffffffe03e000000000000fffffffffffe0003f0000000000ffffffffffc0000000000000000e00007f0003e0003f001ff3fe7efffffffffff9ffffe001ff3fe7e1cf1c78e3301f3dbc
  | 6, 9 => 0xf01ffc0000ff0007ffc03ffc03ff01ffc000000000000000000000f000000000fffffffffffffc0000f1f83fff8fffffffffffff3fbf0f1c73ffe6ffffffffffffcff7f0f0003ff80fffffffffffe03e3f0f0003ff80ffffffffffc0000000f0003ff80e0ffb7fdbebe03e3f
  | 6, 10 => 0xffe0000000ffffffffffc000000ffe0000000fffff800003ffffc0ffe000000000000000000000000ff1fffff80ffffffffffffffe3ff01ffff078ffffffffffffffdbff01fff8e66ffffffffffffff37ff01ffc0000fffffffffffffc03ff01ffc0000ffffffffffc000000
  | 6, 11 => 0xffffffffff00000000000000000fffffc0000ffffffffffffffffffffffc000000000000000000000ffe003ff80fffffffffffffffffffe003ff8000000000000000000ffff83f078ffffffffffffffffcfffc738e66ffffffffffffffff2ffe0000000fffffffffffffffc0
  | 6, 12 => 0xffffffffff000c306188b80c242ffffffffff1f01f80fc3c1fc1c0ffffffffff1f01f80fc3c000000ffffffffff0001b00d8281cc140ffffffffff03003801c0c00c040ffffffffff00fff8003fc003fc0ffffffffff000007ffffc00003fffffffffff00000000003ffffff
  | 6, 13 => 0xffffffffff00cdb000000000000ffffffffff0000066d8039cc032ffffffffff0000066d800000000ffffffffff00cc0660283803232ffffffffff00c1860c2201c3130ffffffffffff324992554630c8dffffffffffe30e3871ccfe0c243ffffffffffe30e3871ccc000000
  | 6, 14 => 0xffffffffff1cf1c78e3301f3dbcffffffffff1cf1c78e330000000ffffffffff1cf1c0000001f3d80ffffffffff1c00078e0001f003cffffffffff00f00780300003c3cffffffffff00cdb66daab9cf372ffffffffff00cdb66daa8000000ffffffffff00cdb0000039cf340
  | 6, 15 => 0xffffffffffff000000003ffc000fffffffffffcffc7fe3f3ff3fbfffffffffffe0ffb7fdbebfcff7fffffffffffe0fe07f03c3e03e3fffffffffffe0fe07f03c0000000ffffffffffe0fe0000003e03e00ffffffffffe00007f0003e0003fffffffffff1cfdf7efbbb9ffffe
  | 7, 0 => 0xfffffffffffffffe6daabfffff2fffffffffffffff800003ffffc0fffffffffffffff800000000000fffffffffffffe07fffc3fffe3ffffffffffffff1c7fff33fffdbfffffffffffffcdb7ffeabfff37fffffffffffff0007ffc03ffc03fffffffffffff0007ffc00000000
  | 7, 1 => 0xfffffffffffffffffffffffc03ffffffffffffffffffffffe03e3fffffffffffffffffffffc1f3dbcfffffffffffffffffffff9cf372ffffffffffffffffffffc000000ffffffffffffffffffc03fffffffffffffffffffffff03c3ffffffffffffffffffffff8e333fffffc
  | 7, 2 => 0xfffffffffffffffffffffffffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4c508284000ad14140000000000254492248018c5010000000000048100080000210404000000000021041020801004000000000000005009004800084000000000000000000000000000000000000000000000000000000000000000000000000000000a51414
  | 0, 1 => 0x36001242a00000000000002bc000049492800000000000000002b00049492800000000000000002b00000000006d5492a4801ad541400000000006d5492a480108400000000000006d5492a4801ad541400000000006d5492a4801ad54140000000000685402a0001a51414
  | 0, 2 => 0x112c3186220000000000294b372664184308848100080000630c8d664184308800000000000630c8d55203406822104102080340c243552034068200000000002408243306920002a050090048001ac1c0306920002a000000000001281c0036001242a00000000000002bc0
  | 0, 3 => 0x776921242a00000000002f7bfd4740db492806d5492a4803ffd43f740db4928000000000002f7943f470495b680685402a0003e53e3f470495b68000000000002e53e3f224d81b0284c508284000bf3dbc224d81b02800000000000b73dbc112c318622254492248039cf372
  | 0, 4 => 0x776db5b6aa00000000002f7bfff776db5b6aa00000000002f7bfff776db5b6aa00000000002f7bfff776db5b6aa00000000002f7bfff776db5b6aa00000000002f7bfff776db5b6aa00000000002d6bbfb776db5b6aa0000000000252abeb776921242a6d5492a4803ffffd4
  | 0, 5 => 0x28c51910000011255400000900005c0b85000000514cc000003307b68007f0000000b43c1281c000124800550000000b43c0000000000024955000000003fc000000776db5b6aa6d5492a4803ffffff776db5b6aa6d5492a48035aebeb776db5b6aa48100080002f7bfff
  | 0, 6 => 0x16dedbd50000055b7fc00002b0016dedbd50000055b7fc00002b00124a49550000055b7fc0000000016dc92800000055b40000002b000496db80000005503c000002b0016d2da540000054b3b800002a001682d0500000050a3300000280014528a44000004492a8000022
  | 0, 7 => 0xe000007f0001680003c0001c000e000007f0001680003c0001c0777fffffff0000055b7fef7bfff777b6b6d7f0000055b7fef7bfd40016dedbd56d5497ffffdad543f0016dedbd56d5497ffffdad543f0016dedbd50000055b7fc00002b0016dedbd50000055b7fc00002b
  | 0, 8 => 0xb20036d6600ab20003e8002b400b00036d0000aa00003c0002a00024003607800a140003300029800120030c66008920002a80023400ac00061190022480015400088009a0000d07000a28000cc00024000f248007f0001680b43c0001c030e920007f0001680003c1281c0
  | 0, 9 => 0xbe0036d7f00ab68003fc002bc00be0036d7f00ab68003fc002bc00be0036d7f00ab68003fc002bc00be0036d7f00ab68003fc002bc00b80036d5500ab68003fc002a00088002495500ab68003fc0000000be0036d2a00ab68003c0002bc00be001242a00ab6800000002bc0
  | 0, 10 => 0xbf6dfffff00ab6d5b7fc002beb0bf6ddb6aa00ab6d5b400002beb0bf24b6d7f00ab680b7fc002bc07fedb7ffff00ab68003fef7bfff7c8db6dbd500ab68003fef7943f3be9236d7f00ab68003fc12abc00be0036d7f6dfffaa4bfdad7fd40be0036d7f6dfffaa4bfdad7fd4
  | 0, 11 => 0xabe30b6d7f12ab68027fc022bc0b0eb28003b120048024141281c0a0c30800191200480241402008090e068007f03017801c3c00c1c090a07c0b8703003851ccc00c04390b26800570300380bc3c00c040b0e968002f03003801c0c12c1c090a068000703003801c0c00c040
  | 0, 12 => 0xb0fb68002a1701f80fc001ac1c0b0e920002a1701f8048001ac1c0b05b6800781701d00fc301ac180b03b6800661701b00fc281ac140b01b6800001700900fc001ac000205b0000781401c00e0301a018010386000660501b00d82818c140bbeb2b6d7f12ab68027fc12abc0
  | 0, 13 => 0xb0fb68007f1701f80fc3c1ac1c0b0fb68007f1701f80fc3c1ac1c0b0fb68007f1701f80fc3c1ac1c0b0fb68007f1601e80f43c1a81c0b0fb68007f1701f80fc3c1ac1c0b0fb68007f1201680b43c1281c0b09b6800551701f80fc3c1ac00080924800551701f80fc3c084000
  | 0, 14 => 0xc796ddb6d51701f80fc3eed7e3fb3fb69247f1701f80fc3c1aebc0b0fffc92ff1701f80fc3c1ac1ebb0fb68007f7f55faafc3dbfd5d4b0fb68007f7a556aab43db795d4b0fb68007f3705f82fc3d1ac1c0b0fb68007f1701f80fc3c1ac1c0b0fb68007f1701f80fc3c1ac1c0
  | 0, 15 => 0xbafb68617f1723f80fd7c1ac9c0b9fb680d7f170bf80fcfc1ac3c0b0fffedbff1701fd5fffc1ac1ebb0edb6dbaa1701fd54bc01ac1ebb0fbec51ff1701f91fd7c1ac1c9b0fb7c0bff1701f85fcfc1ac1c3b0fb6a497f1701f80fffc1ac1c0f7fffdb6ff1701f80fc3effffff
  | 1, 0 => 0xecc30c019992024812454420081cc96dedbd582020d5b7fc40002bdda03c078382020810446408243cc800c0181ca120890444610405cc800c0181a3061830c45404001cc800c018182020810444400001bbfb6b6d7f17abf80fffc1aebc0bb1b6b6d0017aa900ffc01aea00
  | 1, 1 => 0xdda0340f82a30e38708c340c243dda0700e06a30e386188b40c242dda0200402a30e382080340c240d4007c0280a3041071c0340c0034d00140f80a00e00700c34002031138700e66250db06d8ab18c3421120700e06254cb26588b8cd2521120700e06210c306188b00c242
  | 1, 2 => 0xdda07c0f87a30e3871ccf40c243dda07c0f87a30e3871ccf40c243dda07c0f87a30e3871ccf40c243dda07c0f87a20e28714cf408243dda07c0f87820a28514ce408243dda0680d07a30e3871ccf40c2408880480905a30e3871ccd004000dda07c0682a30e3871c0340c243
  | 1, 3 => 0xffedfdbfafa30e3871ccff7ffffaacdc9b92da30e3871ccdb77dbcdda4fc9f87a30e3871ccf40c26bdda07c0f87ef5ebaf5ccfedd657dda07c0f87ce5aaad54ceed9657dda07c0f87a70eb875ccf48c243dda07c0f87a30e3871ccf40c243dda07c0f87a30e3871ccf40c243
  | 1, 4 => 0x6d5b140ff8b40fc07e0f35a0383dfe07f6fffa3af7871fff40ebc3d6407f62f8a3a55071f3340e983ddb6fedfd7a30e3d7bfff40c26bddb6a2d452a30e3d2ab3340c268dda2fc5f97a30e3973ddf40c24bddb27c0fd7a30e387bcff40c243dda07e4fd7a30e3871fff40c243
  | 1, 5 => 0xeec1002008da324880000630c84e4038c1080da10019240063040d4f0495f780c8320190142e53e3f4e00847180c8320190140610c0d224f81f03858304182110b73dbc22438070185c70c386110af1c9c224380701858304182110230c8cfdfb7c0fffb70ff87fcff5ac3c3
  | 1, 6 => 0xeec38c7199da324992554630c8deec38c7199da324992554630c8deec38c719992224912554420889eec3086119da324992554630c848882084111da324992554000000eec38c3088da324992400630c8deec1847188da324990140630c8deec3807018da324982110630c8c
  | 1, 7 => 0xeec79cf399da324992554630cafeec38c7199ff76dbb6d55ef5c9deec38c7199b766db36d55ce5899eec38c7199da324992554630c8deec38c7199da324992554630c8deec38c7199da324992554e71c9deec38c7199da324992554630c8deec38c7199da324992554420889
  | 1, 8 => 0xe5238f1ce6da9921926a863274deed7defbddda324ddb7fc630cafeed552aa4cda324cc92a8630ca6eec3dc7b9dda3249d35dc630c8feed3cc71ddda32499b57c630c8deec38e79ddda3249927fc630c8dffefbdf7bbda324992556f7bfff99ae39c733da32499255694b372
  | 1, 9 => 0x801002004c182040009c3110001c0080000440860c0009c1030000403800000c00600200843030ffe3fc7f9ffb3e79f3ddf63cecf3363f07e1e793c71e399b23cecefefbec71ffdf33f99fd7c7bcdcd5e38e471e6cd33b19d96879cd4defe38f7dffdabb69927fc632fcd
  | 1, 10 => 0x104138e0000880440282002222000002080020cc0660281000000010001040020cc0220003843210000410820020440660003841032cc9c0f81e186c38e1c664dc3131001c03806004c1860c2209c3130001c03806000810408220102120001002004004c1860c220080000
  | 1, 11 => 0x113c7186222544966d8039cf372101c7082002544966d8039cd032101c7082000000044900210802200104000002544966d8010840001008200000254492248039cd010011c138e6024cd866c2a39c3332a1c71b8e1932cc4e626978632b20104138e0020cc0660283843232
  | 1, 12 => 0x112821042225cdb22480318e340112821042225cdb2248039cf35011282104220089200000210a340000000000025cdb224801084000111c738e0025cc966da839cf232101c73826025c5966da239cf1321adc70e3192566de6d9579cd8b2113c708e06254cb66d88b9cd272
  | 1, 13 => 0x112c23842225cdb624a039cf370112aad55b325cdb336d579cf3591128710e2625cdb26588b9cf352113861046625cdb22d82b9cf3501128230c6625cdb224aab9cf350112c31862225cdb2248039cf372112821042225cdb2248039cf350112821042225cdb2248039cf350
  | 1, 14 => 0x112c338e2225cdb664a839cf372112c338e2225cdb664a839cf3721128230c2225cdb664a839cf350112c31862225cdb6648039cf372113c23846225cdb62ca239cf370113c23846225cdb62ca239cf370113823046225cdb62ca239cf350113c21842225cdb62c8039cf370
  | 1, 15 => 0x10420844008924492a8000000113c738e2225cdb66da839cf372113c73866225cdb66da239cf372113c71862225cdb66d8039cf372113c71862225cdb66d8039cf372113c71862225cdb66d8039cf372113861042225cdb66d8039cf350113c338e6225cdb66caa39cf372
  | 2, 0 => 0x1138630c6625cdb66daab18e3401138630c6625cdb66daab9cf350101c728a4425cdb66daab9cd0320114538e4425cdb66daab8c7232001c43886425cdb66daa99c71306651c638cc25cdb66daa96b4c8d1130720e4625cdb66daab08c242001042084425cdb66daa9084000
  | 2, 1 => 0x113c738e6620cd26692ab94b372113c738e6604c9a64d2aa9cb372113c738e66489924c92aa31a766113c738e66008924492aa10a362113c738e6625cdb66daab9cf372113c738e6625cdb66daab9cf372113c638c6625cdb66daab9cf3701138630c6625cdb66daab9cf350
  | 2, 2 => 0x113c738e6625cdb66daab9cf372113c738e6625cdb66daab9cf372113c738e6625cdb66daab18e362113c738e6625cdb66daab9cf372113c738e6625cdb66daab9cf372113c738e6625cdb66daab9cf372113c738e6625cdb66daab18e362113c738e6625cdb66daab9cf372
  | 2, 3 => 0x113c738e6625cdb66daab9cf372113c738e6625cdb66daab9cf372113c738e6625cdb66daab9cf372113c738e6625cdb66daab9cf372113c738e6625cdb66daab9cf372113c738e6625cdb66daab18e362113c738e6625cdb66daab9cf372113c738e6625cdb66daab9cf372
  | 2, 4 => 0x113c73cf7725cdb66dbff9cf372777df7beee25cdb66daabffffff337df3be6e25cdb66daabbffffe113cf79ee625cdb66daab9cf37b113c738e666dddb6edaabbdf776113c738e6625cdb66daab9cf372113c738e6625cdb66daab9cf372113c738e6625cdb66daabbdf776
  | 2, 5 => 0x113effdff725cdb77ffff9cf37b113effdff725cdb77ffff9cf37b113e7bcf7725cdb77ffff9cf372113eff9ee625cdb77feab9cf37b113cf7dfe625cdb77dbeb9cf37b113ef3de7625cdb76fbbb9cf37a113c7f8fe725cdb67deef9cf373113e7b8e7725cdb66febf9cf372
  | 2, 6 => 0xddbc7f8fe7a7cfbe7deefdcf373ddbc7f8fe7a38f3c79eef50e363ddb07e0fc7a7cfbe7deef48c243b1ff7b8e7f37cdfe6febf9ef3f2b0fb6a087f37cdfe6febd1ac1c01bfc73ef7f25effe6dbff9cfbf219bc73cf7725effe6dbff9cf372137c73ee7e25edf66dbbb9cfbf2
  | 2, 7 => 0x92a4ebf0074bf03f81f0ca5fc7c470497f68048f00780302e53e3f224d83f02848f00780300b73dbc020483f00048f00780300a53c3c020483f00000a00500300002828000002400048f00780300000000020001200048f00280000a53c14000480900048500780000a5143c
  | 2, 8 => 0x29bf809d075c5aaf8e0ccbf167c225f81b0285c50878e000bf3dbc201f8090005c50878e000bf143c201f8090001000050a00012002800120000005c50878e00008000020090000005c508284000bf1414021c83f0604cf1878c320bd3d3c224783f01858f04782310a73cbc
  | 2, 9 => 0x22490120285cf1c284000bf3d9422490120285cf1c284000bf3d94224901202858f14280000b73d94224901202810a1400000012298000000000005cf1c284000080000221f83f0005cf0878e300bf3c3c201f8390605cd1878e220bf353c225f80f0185c70c78e110bf1cbc
  | 2, 10 => 0x225d01a0285cf1c68c000bf3db4224d03a0285cf1c684200bf3db4224b8170385cf1c386110bf3d9c22495d2bad5cf1c2d54ccbf3d97225b0120785cf1c28e030bf3d9422490360785cf1c284330bf3d94224d81b0285cf1c284000bf3dbc22490120285cf1c284000bf3d94
  | 2, 11 => 0x224d83f0285cf1c784300bf3dbc224d83f0285cf1c784300bf3dbc224d83f02858f14780300b73dbc22490360285cf1c784300bf3d94224d81b0285cf1c784000bf3dbc225d03a0685cf1c68c220bf3db4225d03a0685cf1c68c220bf3db422590320685cf1c68c220bf3d94
  | 2, 12 => 0x1202405010a1450a330000000225f83f0285cf1c78e300bf3dbc225f83b0685cf1c78e220bf3dbc225f81b0285cf1c78e000bf3dbc225f81b0285cf1c78e000bf3dbc225f81b0285cf1c78e000bf3dbc225b0120285cf1c78e000bf3d94225d83f0685cf1c78c320bf3dbc
  | 2, 13 => 0x225f03e0785cf1c78e330bf3db4225b0360785cf1c78e330bf3d94225b0360785cf1c78e330bf3d94201f82d0505cf1c78e330bf143c021683f0505cf1c78e330ad3c3c001e03c0705cf1c78e3309c313055323646d25cf1c78e33248824300120240505cf1c78e330080000
  | 2, 14 => 0x225f83f07858f1478a330b73dbc225f83f07858f1478a330b73dbc225f83f07858f1478a330b73dbc225f83f07814e1c70e3309e39b8225f83f07831a5552ab311269a8225f83f07810a1450a3301229a8225f83f0785cf1c78e330bf3dbc225f83f0785cf1c78e330bf3dbc
  | 2, 15 => 0x225f83f0785cf1c78e330bf3dbc225f83f0785cf1c78e330bf3dbc225f83f0785cf1c78e330bf3dbc225f83f0785cf1c78e330bf3dbc225f83f0785cf1c78e330bf3dbc225f83f0785cf1c78e330bf3dbc225f83f0785cf1c78e330bf3dbc225f83f0785cf1c78e330bf3dbc
  | 3, 0 => 0x225f83f0785cf1c78e330bf3dbc225f83f0785cf1c78e330bf3dbc225f83f0785cf1c78e330bf3dbc225f83f0785cf1c78e330bf3dbc225f83f0785cf1c78e330bf3dbc225f83f0785cf1c78e330bf3dbc225f83f0785cf1c78e3301a29a8225f83f0785cf1c78e330bf3dbc
  | 3, 1 => 0x225fd3fa7c5cf1c7cf3b8bf3dbe225f8ff1f95cf1c79e774bf3dbd225fcbf07d5cf1c78f73cbf3dbc225f83f97d5cf1c78e3fcbf3dbc777fb7f6fa5cf1c78e332ffbfff225f97f2f85cf1c78e330bf3dbf225f83f0787df5d7aeb31bf7dbc225f83f0785df1d78eb30bf7dbc
  | 3, 2 => 0x2bff83fd7f5cfbef8e3fcbf3ffc2adf83f97d5cfbef8e3fcbf3dbc237f83fc7e5cf9e78e3b8bf3ffc225fdffbfd5cf1c7df7fcbf3dbf225fdffbfd5cf1c7df7fcbf3dbf225fcbf97d5cf1c7df7fcbf3dbc225fdff2f85cf1c7df730bf3dbf225f97fbf85cf1c7de3f0bf3dbf
  | 3, 3 => 0x113cf39e666dddb7edaabbdf77e030493fe0068fc07e0383a53e3eeedf8ff1f9def3cf9e774ff3dbdeedf8ff1f9dab34d9a774732dadeec78ff199daf24f92754e73cbdb2ffebf07f5ff1ff8ff3cbffdfca2dfcbf07d5ff1ff8ff3cbf7dbc327fe3f07e5df1f78fb38bffdfc
  | 3, 4 => 0x235f93fe785cf9c7ce3b2bf3fbe225f83f8787cfdc7ee3b1bf3dbc133cf3fe666dfdb7edbabbdff7e133cf3fe6625edb76dbab9cfb7a113c73ce666dfdb7edbab9cf372132ca3f4226dfdb7a4b03bdff7c133c73ae666dfdb6edaabbdff7613282124226dfdb2a4803bdff54
  | 3, 5 => 0x22490120287dfdf2a4801bf7d94325ff3f2787df5d7efb33bffdbe325ff3f2785cf1c7cf332bfbdbe225fc3f0787df5d7efb31bf7dbc313ff39e667dddb7efaabbff77e313ff39e6635cdb76faab9ef37a301ff092007d5497ef803bfd43e235f93fe787cfdc7ee3b3bf3fbe
  | 3, 6 => 0x337d73ae6e5cf9e6cd2aabfbff6337d73ae6e35edf66daab9efbf2225943286c7dfdf6edaa9bf7d94336921242a7dfdf2a4803bfffd4336921242a7dfdf2a4803bfffd4336921242a7dfdf2a4803bfffd4336921242a5cf9e284002bfbfd4336921242a35edf2248039efbd0
  | 3, 7 => 0x113e73ce767dfdf7efbbb9cf372113e73ce7635edf76fbbb9cf37200124248547dfdf7efbb9084000337fa3f47a7dfdf7aeb33bffffc337fa3f47a5cf9e78e332bfbffc337fa3f47a35edf72eb339efbf8225f83f0787dfdf7aeb31bf7dbc337d73ae6e7dfdf6edaabbffff6
  | 3, 8 => 0x337ff3fe7e7dfdf7efbbbbffffe337ff3fe7e7dfdf7efbbbbffffe337ff3fe7e7dfdf7efbbbbffffe337ff3fe7e5cf9e7cf3babfbffe337ff3fe7e35edf76fbbb9efbfa337ff3fe7e10a9654b3ba12abea225fc3f87c7dfdf7efbb9bf7dbc225fc3f87c5cf9e7cf3b8bf3dbc
  | 3, 9 => 0x4404949280ed5497f4803ed543f4404949280e85407f0003e5143f4404949280e85407f0003e5143f4404949280e85407f0003e5143f4404949280c85007d0002e5143f44049492808000055000240002b0000000000e85407f00010000004400000000e85402a0003e51414
  | 3, 10 => 0x4404969a80e8dc07f0283e5143f4504959680e8dc07f0003e5363f4404979280e8d407f0203e5343f4e0494f380e87607f0143e51c3f4d04949f80e85e07f00c3e5163f44e49492ffe8556ff003fe515ff440496db80e85407f03c3e5143f470495b680e85407f0003e53e3f
  | 3, 11 => 0x470497fe80e8fc07f0383e53e3f460497f280e8f407f0303e53c3f460497f280e8f407f0303e53c3f460497f280c8f007d0302e53c3f440496d280e8f407f0303e5143f460495b280e8f407f0003e53c3f4504979e80e8dc07f0283e5363f4504979e80e8dc07f0283e5363f
  | 3, 12 => 0x4c04949280e8fe07f0003e5143f4f0483f400e8fe07a0303e53e3c4f0413ae00e8fe06e0283e53e364f12492455e8fe02ab43fe53e144f0495b680e8fe02a0003e53e3f4f00012400e8fe02a0003e53e144f0001240080aa0000002402a000800000000e8fe02a0001000000
  | 3, 13 => 0x386922492ae8fe07f03c11281c00800024900e8fe07f03c1000000080002490080aa05503c00000004f0497f680e8fe07f0303e53e3f4f0497be80e8fe07f0283e53e3f4f0495b680e8fe07f0003e53e3f4f0495b680e8fe07f0003e53e3f4f0495b680e8fe07f0003e53e3f
  | 3, 14 => 0x4f0497ff80e8fe07f03c3e53e3f4f00036d00e8fe07f03c3e53e144e0497fb80e8fe07f03c3e53c3f4d0497df80e8fe07f03c3e5363f4c0496db80e8fe07f03c3e5143f4c0496db80e8fe07f03c3e5143f0a0483f900e8fe07f03c1a53c3c090413cf00e8fe07f03c3843232
  | 3, 15 => 0x4f0497ff80e8fe07f03c3e53e3f4f0497ff80e8fe07f03c3e53e3f4f0497ff80c8fa07d03c2e53e3f4f0497ff80c8fa07d03c2e53e3f4f0497ff80c8fa07d03c2e53e3f4f0497ff80a0ee07703c3c43a3b4f0497ff8085aa9554bc2486a2b4f0497ff8080aa05503c2402a2b
  | 4, 0 => 0x4f0497ff80e8fe07f03c3402a2b4f0497ff80e8fe07f03c3e53e3f4f0497ff80e8fe07f03c3e53e3f4f0497ff80e8fe07f03c3e53e3f4f0497ff80e8fe07f03c3e53e3f4f0497ff80e8fe07f03c3e53e3f4f0497ff80e8fe07f03c3e53e3f4f0497ff80e8fe07f03c3e53e3f
  | 4, 1 => 0x4f0497ff80edfe97f4bc3ed7e3f4f0497ff80e9fe17f0bc3e57e3f4f0497ff80e8fe07f03c3e53e3f4f0497ff80e8fe07f03c3e53e3f4f0497ff80e8fe07f03c3e53e3f4f0497ff80e8fe07f03c3e53e3f4f0497ff80e8fe07f03c3e53e3f4f0497ff80e8fe07f03c3e53e3f
  | 4, 2 => 0x4f2497ffe6e8ff27f03ebe53f7f4fc497ff99e8fe4ff03d7e53ebf4fa497ff87e8fe2ff03cfe53e7f4f16dfffd5e8fe07fb7ffe53e3f4f16dfffd5e8fe07fb7ffe53e3f4f0497ffd5e8fe07f03ffe53e3f7f6db7ffaae8fe07f03c3f7bfff4f6497ffaae8fe07f03c3e53fff
  | 4, 3 => 0xefc79fff99fafe4ff27d7e73ebfdfa4ffff87ebfe3ff1fcfe5fe7fcf84dfff85ebfe3ff1fcfe57e3f4fe497ffffe8ff6ff03ffe53fff4fe497ffffe8ff6ff03ffe53fff4f8497ffd5e8ff6ff03ffe53e3f4fe497ffaae8ff6ff03c3e53fff4f4497fff8e8ff47f03f3e53fbf
  | 4, 4 => 0x553cf79ee6a5cdb77daabdcf37b4414d69ac4edddb7fdaabed543f541cf49280ed5497fd803fdd43f4414d49280ed5497fd803ed543f540cb49280ed5497f4803fdd43f4404949280ed5497f4803ed543f4f1c97ffe0ecff87fc3e3fd3f3f4f1497ffc0ecff87fc3e3ed3e3f
  | 4, 5 => 0x5f2cb7ffa2edffb7f4bc3fdff7f5f2cb7ffa2e8ff27f03c3f5bf7f4f0497ff80edffb7f4bc3ed7e3f5f3c73ae66edffb6edaabfdff765f28212422edffb2a4803fdff545f1cf7ff80edfe97fdbc3fdfe3f4f14d7ff80edfe97fdbc3ed7e3f553cf79ee6edddb7fdaabfdf77f
  | 4, 6 => 0x5f3cf7ffe6e8ff27f93ebf5bf7f5f3cf7ffe6a5efb77dbebdcfb7b5f3cf7ffe680ab25593ea50ab6b4f14d7ffc4edffb7fdbebed7e3f4f14d7ffc4e8ff27f93ebe53e3f193c73cf66edffb7fdbeb9cf372193c73cf66a5efb77dbeb9cf3720810424944edffb7fdbe9084000
  | 4, 7 => 0x6f4d97ffa8f8ff47f03c3f73fbf6f5f83f478fcffc7ae333ff3fbc6f49012428fcffc2a4003ff3f946f1f97ff80fcfe87fe3c3ff3e3f665f97f2f8fcf5c7fe333ff3dbf665f97f2f8dcf1c7de332ff3dbf641f949280fc5487fe003ff143f5f3cf7ffe6edffb7fdbebfdff7f
  | 4, 8 => 0x6f5f97fff8dcfbc7de3f2ff3fbf6f5f97fff890ab455a3f2522bab4f1697ffd0fcffc7fe3f3ed3e3f4f1697ffd0f8ff47fa3f3e53e3f2a5f83f978fcffc7fe3f1bf3dbc2a5f83f978dcfbc7de3f0bf3dbc0812024950fcffc7fe3f10800006f4d97ffa8fcffc7f43c3ff3fbf
  | 4, 9 => 0xf409200000ff5492a4803ffd414f409200000920000000025280008000000000ff5492a48010840007f7ff7fffefdfff7ffbfbffffff7f6921242afdfff2a4803ffffd4741ff49280fd5497ff803ffd43f6f5f97fff8fcffc7fe3f3ff3fbf6f5f97fff8f8ff47fa3f3f73fbf
  | 4, 10 => 0xf40db49280ff5497f4803ffd43ff40db49280ff5497f4803ffd43fc404949280ff5497f4803ed543ff41fa09000ff5497ae803ffd43cf41d708200ff5496ed803ffd436f409224955ff5492a4bffffd414f76921242aff5492a4803ffffd4f40db49280ff5492a4803ffd43f
  | 4, 11 => 0xc416dc9280fa5407fb403e5143fa01fc89000ff5497ffc01bf543c901e788200ff5497ffc039cd032837249242aff5497ffc01086bc08012480000ff5497ffc0108400080124800009200055b400000000f41fb49280ff5497fe803ffd43ff41df49280ff5497fd803ffd43f
  | 4, 12 => 0xf41ffc92809200055b40252802bf41ffc92809200055b40252802bf41ffc9280ff5497ffc03ffd43ff41b680000ff5497ffc03ffd414e41fdc9280ff5497ffc03ff543fd41efc9280ff5497ffc03fdd43fc416dc9280ff5497ffc03ed543fc416dc9280ff5497ffc03ed543f
  | 4, 13 => 0xf41ffc9280ff5497ffc03ffd43ff41ffc9280ff5497ffc03ffd43ff41ffc9280ff5497ffc03ffd43ff41ffc9280ff5497ffc03ffd43ff41ffc9280fa5407fb403f7943ff41ffc9280ff5497ffc03ffd43ff41ffc9280de5087df402ff943ff41ffc9280b744977fc03ded03b
  | 4, 14 => 0xf41ffc9280ff5497ffc03ffd43ff41ffc9280ff5497ffc03ffd43ff41ffc9280ff5497ffc03ffd43ff41ffc9280ff5497ffc03ffd43ff41ffc9280ff5497ffc03ffd43ff41ffc9280ff5497ffc03ffd43ff41ffc9280ff5497ffc035ac02bf41ffc9280ff5497ffc03ffd43f
  | 4, 15 => 0xf4fffc92ff9701fd5fc3e5ac1ebf4fffc92ff92016d5b43e5281ebf4dffc9299ff54dfffc17ffd4bff41ffedbd5ff5497fffffffd43ff41ffedbd5ff5497fffffffd43ff41ffc92d5ff5497ffc3fffd43ff77ffdb6aaff5497ffc03fffffff47ffc92aaff5497ffc03ffd5ff
  | 5, 0 => 0xf53d738e66ffddb6edaabfff776f529210422ffddb2a4803fff754f51fff9e80ffdc97ffe83fff63ff41fff92e0ffd597ffe23fff53ffedffcf399ff76dfffd57ffdcbffdbffc9f87ff5ebfffccfffd67ff4fffc92ffff55ffffc3fffd5fff4fffc92ffff55ffffc3fffd5ff
  | 5, 1 => 0xf53fff9ee69289255b6aa52a36bf41ffe9ac4ffddb7ffeabffd43ff41ffe9ac4ffddb7ffeabffd43f913e7b8e66ffddb7ffeab9cf372913e7b8e66b7cdb77feab9cf37280124a0844ffddb7ffea9084000f53ffd96a2ffddb7ffc03fff77ff53ffd96a2ffddb7ffc03fff77f
  | 5, 2 => 0xf65ffdb2a8fff5d7ffc03fffdbff65ffdb2a8fff5d7ffc03fffdbff65fa3f078fff5d7aeb33fffdbcf649212028fff5d2a4803fffd94f61ffff280fff497fff03fffc3ff53fff9ee6ffddb7ffeabfff77ff53fff9ee6ffddb7ffeabfff77ff53fff9ee6b7cdb77feabdef37b
  | 5, 3 => 0xf65ffff2f8fff5d7fff33fffdbff65ffff2f8def1c7df732ffbdbff65ffff2f892a1455b73252a9abf41ffed2d0fff5d7fff33ffd43ff41ffed2d0fff5d7fff33ffd43fa25fcbf078fff5d7fff31bf7dbca25fcbf078def1c7df730bf3dbc80124a4050fff5d7fff31084000
  | 5, 4 => 0xcf16dfff80fafe07fb7c3e53e3f88124a4900fffe97fffc1084000ff1ffdb680fffe97ffc03fffe3fff0db7ff80fffe97f4bc3fffe3fff09212400fffe92a4803fffe14f77ffffefefffdf7fffbbfffffff76921242afffdf2a4803ffffd4f65ffff2f8fff5d7fff33fffdbf
  | 5, 5 => 0xff3fffffe6ffffb7fffebffff7fff1fffff80fffe97fffc3fffe3fff1fffff80fffe97fffc3fffe3fff1fffff80fafe07fb7c3f7be3fff1fffff8092aa055b7c252aa2bfc1ffedb80fffe97fffc3ffd43ffc1ffedb80fffe97fffc3ffd43fcf16dfff80fffe97fffc3ed7e3f
  | 5, 6 => 0xaac9012028fffffaa4801bf7d94aac9012028defbea84000bf3d9499a8210422fffffaa48039cf35099a8210422b7effa248039cf3508884949280fffffaa480108402b8880000000fffffaa4801084000888000000092ab6800000000000ff5ffffff8ffffd7ffff3ffffbf
  | 5, 7 => 0xffe921242afffffaa4803ffffd4ffe921242adefbea84002ffbfd4ffe921242ab7effa24803defbd0ffe921242a92ab680000252abc0ffe921242a92ab680000252abc0fc89200000fffffaa4803ffd414cf80012400fffffaa4803ed7e14bbe921242afffffaa4803bfffd4
  | 5, 8 => 0xffe921242afffffaa4803ffffd4ffe921242afffffaa48035aebc0ffe921242afffffaa4803ffffd4ffe921242afffffaa4803ffffd4ffe921242afffffaa4803ffffd4ffe921242afffffaa4803ffffd4ffe921242afffffaa4803ffffd4ffe921242afaff6aa0003f7bfd4
  | 5, 9 => 0xffe9236d7ffffffaa4bffffffd4ffe9236d7ffffffaa4bffffffd4ffedb5b6aafffffaa4803ffffffffe921242afffffaa4803ffffd4ffe921242afffffaa4803ffffd4ffe921242afffffaa4803ffffd4ffe921242afffffaa4803ffffd4ffe921242afffffaa4803ffffd4
  | 5, 10 => 0x8890420844fffffeedaa9084000fffd71a62afffffeed803fffff6ffed33ae2afffffee4a83fffff6fffd23a46afffffeaca23fffff4ffebad75bbfffffbb6d57ffffddffe97d2faffffffaf5ccfffffd7ffe92d25abfffffab4c47ffffd5fffb69247ffffffaafc3fffffd4
  | 5, 11 => 0xfffd73ae6efffffeedaabfffff6fffd73ae6efffffeedaabfffff6fffd73ae6eb7effe6daabdefbf2fffd73ae6e92ab6c492aa52abe2fff9632c6efffffeedaabffffd4fff9632c6efffffeedaabffffd499bc738e66fffffeedaab9cf37299bc738e66b7effe6daab9cf372
  | 5, 12 => 0xffffa3f47a92ab6d0a33252abe8fffb23647affffffaeb33ffffd4fffb23647affffffaeb33ffffd4aadf83f078ffffffaeb31bf7dbcaadf83f078defbef8e330bf3dbc8892024050ffffffaeb31084000ffffa1b42affffffae803fffffcffeda3f42affffffa4b03fffffc
  | 5, 13 => 0x8880024900fffffff4bc1084000ffedb5b6aafffffff4803ffffffffedb5b6aafffffff4803ffffffffedb5b6aa92ab6d5000252abebfffff3fe7effffffefbbbfffffeffffa3f47affffffaeb33fffffcffffa3f47affffffaeb33fffffcffffa3f47adefbef8e332ffbffc
  | 5, 14 => 0xffedb7ffaafffffff4bc3ffffffffedb7ffaafffffff4bc3ffffffffedb7ffaafaff6ff03c3f7bfffffedb7ffaa92ab6d503c252abebffe9236d2afffffff4bc3ffffd4ffe9236d2afffffff4bc3ffffd4cf8497ff80fffffff4bc3ed7e3fcf8497ff80faff6ff03c3e53e3f
  | 5, 15 => 0xfffffdb6aa92ab6d5b40252abebfffb69242affffffffc03ffffd4fffb69242affffffffc03ffffd4fc9ffc9280ffffffffc03ffd43ffc9ffc9280ffffffffc03ffd43f8892480000ffffffffc01084000ffffb7fffafffffffebf3fffffffffdf7ffeefffffffdbebffffff
  | 6, 0 => 0x88924a495592ab6d5b7fca5141488924a495592ab6d5b7fc000000ffffffffaafffffffffc3fffffffffffff6fafffffffff33ffffffffffffbeeeffffffffeabfffffffffffdb6aaffffffffc03fffffffffffdb6aaffffffffc03fffffffffffdb6aaffffffffc03ffffff
  | 6, 1 => 0x88924a4955ffffffffffd08400088924a4955ffffffffffd08400088924a4955faff6ffb7fd00000088924a4955ffffffffffd08400088924a4955defbefdf7fc08000088924a4955b7efff7fffd08400088924a4955b7efff7fffd08400088924a4955b7efff7fffd084000
  | 6, 2 => 0x88924a4955ffffffffffd08400088924a4955ffffffffffd08400088924a4955ffffffffffd08400088924a4955ffffffffffd08400088924a4955ffffffffffd08400088924a4955ffffffffffd08400088924a4955ffffffffffd08400088924a4955ffffffffffd084000
  | 6, 3 => 0x8896dedbd5ffffffffffd08402b8896dedbd592ab6d5b7fc00002b88924a4955ffffffffffdad541488924a4955ffffffffffd29440488924a4955ffffffffffd08400088924a4955ffffffffffd08400088924a4955ffffffffffd08400088924a4955ffffffffffd084000
  | 6, 4 => 0xeed3ce79dddabb6ddb7fc630c8dddb27e4fd7fffffffffff48c243ddb27e4fd7b3af7d7bfff40c243b8fb6a497fffffffffffd1ac1c0b8fb6a497f97abfd5fffc1ac1c0b8fb6a497f92ab6d5b7fc1281c08bf24b6d7fffffffffffd086bc08bf24b6d7f92ab6d5b7fc002bc0
  | 6, 5 => 0x99be7bcf7792ab6d5b7fe10a36299ba6b4d77fffffffffff9cf35099ba6b4d77fffffffffff18e34099ba6b4d77b7efff7ffff9cf350989e7acb55fffffffffff9cd03289965bcf55fffffffffff8c7232889e4bc975ffffffffffd9c7130eed3ce79ddffffffffffd6b4c8d
  | 6, 6 => 0xaadb4b697ddefbefdf7fcbf3d94a89fcad955ffffffffffdbf543c8a96cbf955ffffffffffdad7c3c8a924b6955ffffffffffdad7c148896cad955ffffffffffdad543c99be7bcf77fffffffffff9cf37299be7bcf77fffffffffff18e36299be7bcf77b7efff7ffff9cf372
  | 6, 7 => 0xbbfffbff7fb7efff7ffff9efbfaaadfcbf97dffffffffffdbf7dbcaadfcbf97dffffffffffd1a69a8aadfcbf97dffffffffffdbf7dbcaadfcbf97ddefbefdf7fcbf3dbcaadfcbf97d92ab6d5b7fc1229a8aadb4b697dffffffffffdbf7d94aadb4b697dffffffffffd1a6980
  | 6, 8 => 0xcf96dfffd5faff6ffb7ffe53e3fcf96dfffd592ab6d5b7fe402a2bcf924b6d55fffffffffffed7e14cc96dedbd5fffffffffffed543fcc96dedbd5fffffffffff48402bcc96dedbd5faff6ffb7ffe5143fbbfffbff7ffffffffffffbffffebbfffbff7fdefbefdf7febfbffe
  | 6, 9 => 0xfc9ffedbd5fffffffffffffd43ffc9ffedbd592ab6d5b7fe52802bfc9b6a4955fffffffffffffd414efdfdffffdfffffffffffff7fbfdfbefffff7ffffffffffffdff7fcf96dfffd5fffffffffffed7e3fcf96dfffd5fffffffffff486a2bcf96dfffd5fffffffffffed7e3f
  | 6, 10 => 0xfffb6b6d7ffffffffffff5aebc0fffb6b6d7ffffffffffffffffd4fffb6b6d7f92ab6d5b7fe52abc0ff9fffffd5ffffffffffffffe3ffedffffbfdffffffffffffffdbffdbfffdff7ffffffffffffff77ffc9ffedbd5fffffffffffffd43ffc9ffedbd5fffffffffff5ac02b
  | 6, 11 => 0xffffffffff92ab6d5b7fe52abebfffffffffffffffffffffffffffffffffffff92ab6d5b7fe52abebfffffffffffffffffffffffffffffffffffff92ab6d5b7fe52abebffffebfd7fffffffffffffffffcffff7bef7fffffffffffffffff6fffb6b6d7ffffffffffffffffd4
  | 6, 12 => 0xffffffffffb3af7d7bfff52ebebffffffffff97abfd5fffe5aebebffffffffff97abfd5fffe5aebebffffffffff97abfd5fffe5aebebffffffffff93ab7d5bffe52ebebffffffffff92ab6d5b7fe52abebffffffffff92ab6d5b7fe52abebffffffffff92ab6d5b7fef7bfff
  | 6, 13 => 0xffffffffffb7efff7ffff5aebebffffffffffb7efff7ffffdefbfbffffffffffb7efff7ffff5aebebffffffffffb2ef6f7b7ffd6bbfbffffffffff96ebef5f7fedebbfbffffffffffdabb6ddb7fe73afefffffffffffb3af7d7bfff52ebebffffffffffb3af7d7bfff52ebeb
  | 6, 14 => 0xffffffffffdefbefdf7feffbfffffffffffffdefbefdf7fe5aabebffffffffffdefbefdf7feffbfffffffffffffdefbefdf7feffbfffffffffffffdafb6fdb7fef7bfffffffffffffb7efff7ffffdefbfbffffffffffb7efff7ffff5aebebffffffffffb7efff7ffffdefbfb
  | 6, 15 => 0xffffffffffffffffffffffffffffffffffffffeffefff7ffffbfffffffffffffffffffffffffffffffffffffffffaff6ffb7fff7bffffffffffffffaff6ffb7ff52abebfffffffffffaff6ffb7fff7bffffffffffffffaff6ffb7fff7bffffffffffffffffffffffffffffff
  | 7, 0 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5aebebfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5aebeb
  | 7, 1 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdefbfbfffffffffffffffffffff5aebebfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 7, 2 => 0xfffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 913 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_912 : ∀ i, 912 ≤ i → i < 913 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 1 912 = true)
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
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_768_864 : ∀ i, 768 ≤ i → i < 864 → wireDOK i = true := range_split wjoin_768_816 wjoin_816_864
private theorem wjoin_864_913 : ∀ i, 864 ≤ i → i < 913 → wireDOK i = true := range_split wjoin_864_912 wcheck_912
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_768_913 : ∀ i, 768 ≤ i → i < 913 → wireDOK i = true := range_split wjoin_768_864 wjoin_864_913
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_913 : ∀ i, 0 ≤ i → i < 913 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_913
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 913 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_913 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 913 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c0 : span (Z 5) 6 0 = true := by decide +kernel
private theorem z5_b0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok z5_c0
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := z5_b0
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
private theorem z6_c8 : span (Z 6) 20 256 = true := by decide +kernel
private theorem z6_b8 : ∀ i, 256 ≤ i → i < 276 → Z 6 i = true := span_ok z6_c8
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 276 → Z 6 i = true := range_split z6_m2_0 z6_b8
private theorem z6 : ∀ i, 0 ≤ i → i < 276 → Z 6 i = true := z6_m3_0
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
private theorem z7_c58 : span (Z 7) 6 1856 = true := by decide +kernel
private theorem z7_b58 : ∀ i, 1856 ≤ i → i < 1862 → Z 7 i = true := span_ok z7_c58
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
private theorem z7_m1_14 : ∀ i, 1792 ≤ i → i < 1862 → Z 7 i = true := range_split z7_m0_28 z7_b58
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 7 i = true := range_split z7_m1_8 z7_m1_9
private theorem z7_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 7 i = true := range_split z7_m1_10 z7_m1_11
private theorem z7_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 7 i = true := range_split z7_m1_12 z7_m1_13
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 7 i = true := range_split z7_m2_4 z7_m2_5
private theorem z7_m3_3 : ∀ i, 1536 ≤ i → i < 1862 → Z 7 i = true := range_split z7_m2_6 z7_m1_14
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m4_1 : ∀ i, 1024 ≤ i → i < 1862 → Z 7 i = true := range_split z7_m3_2 z7_m3_3
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1862 → Z 7 i = true := range_split z7_m4_0 z7_m4_1
private theorem z7 : ∀ i, 0 ≤ i → i < 1862 → Z 7 i = true := z7_m5_0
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
private theorem z8_c41 : span (Z 8) 20 1312 = true := by decide +kernel
private theorem z8_b41 : ∀ i, 1312 ≤ i → i < 1332 → Z 8 i = true := span_ok z8_c41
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
private theorem z8_m0_20 : ∀ i, 1280 ≤ i → i < 1332 → Z 8 i = true := range_split z8_b40 z8_b41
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
private theorem z8_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 8 i = true := range_split z8_m1_0 z8_m1_1
private theorem z8_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 8 i = true := range_split z8_m1_2 z8_m1_3
private theorem z8_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 8 i = true := range_split z8_m1_4 z8_m1_5
private theorem z8_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 8 i = true := range_split z8_m1_6 z8_m1_7
private theorem z8_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 8 i = true := range_split z8_m1_8 z8_m1_9
private theorem z8_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 8 i = true := range_split z8_m2_0 z8_m2_1
private theorem z8_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 8 i = true := range_split z8_m2_2 z8_m2_3
private theorem z8_m3_2 : ∀ i, 1024 ≤ i → i < 1332 → Z 8 i = true := range_split z8_m2_4 z8_m0_20
private theorem z8_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 8 i = true := range_split z8_m3_0 z8_m3_1
private theorem z8_m5_0 : ∀ i, 0 ≤ i → i < 1332 → Z 8 i = true := range_split z8_m4_0 z8_m3_2
private theorem z8 : ∀ i, 0 ≤ i → i < 1332 → Z 8 i = true := z8_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c0 : span (Z 9) 32 0 = true := by decide +kernel
private theorem z9_b0 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := span_ok z9_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c1 : span (Z 9) 28 32 = true := by decide +kernel
private theorem z9_b1 : ∀ i, 32 ≤ i → i < 60 → Z 9 i = true := span_ok z9_c1
private theorem z9_m0_0 : ∀ i, 0 ≤ i → i < 60 → Z 9 i = true := range_split z9_b0 z9_b1
private theorem z9 : ∀ i, 0 ≤ i → i < 60 → Z 9 i = true := z9_m0_0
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920608351173617564760846368768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (340282366920608351173617564760846368768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920608351173617564760846368768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 7 → Bool => (340282366920608351173617564760846368768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_full

end PEqualNP.Outside.V_meta_105592__k11_aux

theorem PEqualNP.Outside.V_meta_105592__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920608351173617564760846368768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920608351173617564760846368768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105592__k11_aux.upper, PEqualNP.Outside.V_meta_105592__k11_aux.lower⟩
