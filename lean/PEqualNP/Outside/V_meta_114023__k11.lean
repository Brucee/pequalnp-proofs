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

namespace PEqualNP.Outside.V_meta_114023__k11_aux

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
def goal_63 : Nat := 0xffffffeeffffffeeffffff80e0e0c080ffffffeeffffffeeffffff80e0e0c080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 65), (2, 66), (3, 7), (3, 67), (5, 7), (5, 21), (5, 69), (6, 7), (6, 14), (6, 22), (6, 70), (8, 40), (8, 72), (9, 41), (9, 73), (10, 14), (10, 42), (10, 74), (11, 15), (11, 43), (11, 75), (12, 14), (12, 44), (12, 76), (13, 15), (13, 29), (13, 45), (13, 77), (16, 48), (16, 80), (17, 21), (17, 49), (17, 81), (18, 22), (18, 50), (18, 82), (19, 23), (19, 51), (19, 83), (20, 21), (20, 22), (20, 52), (20, 84), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 29), (28, 30), (28, 60), (28, 92), (32, 40), (32, 48), (33, 41), (33, 49), (33, 97), (34, 42), (34, 50), (34, 98), (35, 39), (35, 43), (35, 51), (35, 99), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53), (37, 101), (38, 39), (38, 46), (38, 54), (38, 102), (64, 65), (64, 66), (64, 72), (64, 80), (68, 69), (68, 70), (68, 76), (68, 84), (96, 97), (96, 98), (96, 104), (96, 112), (100, 101), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [1, 2, 3, 3, 5, 5, 5, 6, 6, 6, 6, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 20, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 28, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 35, 36, 36, 37, 37, 37, 37, 38, 38, 38, 38, 64, 64, 64, 64, 68, 68, 68, 68, 96, 96, 96, 96, 100, 100, 100, 100]
def r2sG : List Nat := [65, 66, 7, 67, 7, 21, 69, 7, 14, 22, 70, 40, 72, 41, 73, 14, 42, 74, 15, 43, 75, 14, 44, 76, 15, 29, 45, 77, 48, 80, 21, 49, 81, 22, 50, 82, 23, 51, 83, 21, 22, 52, 84, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 29, 30, 60, 92, 40, 48, 41, 49, 97, 42, 50, 98, 39, 43, 51, 99, 44, 52, 39, 45, 53, 101, 39, 46, 54, 102, 65, 66, 72, 80, 69, 70, 76, 84, 97, 98, 104, 112, 101, 102, 108, 116]
def mpG : Nat := 0xffffffffffffffffffffffff
def pool6G : List Nat := [41837897656334, 14723785900609, 41897996322582, 30116781903938, 29850243437872, 40802828289813, 38912874860609, 31216444457296, 110067598108738, 40802645446192, 30116952544840, 110110714570817, 30951216333326, 42211410972226, 30116901044816, 110101706114882, 30902747932712, 110067718360648, 41942038626567, 110114593900354, 30843842216199, 110071641360432, 41932236867591, 110072059871816, 110114590561602, 110101957783617]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 24
  | 6 => 339
  | 7 => 2169
  | 8 => 1385
  | 9 => 60
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x40a1290a
  | 5, 0 => 0xf10cb664e218489ae08887afdd7f1076d703ecf8c8e6a7f2c4253155b64c8c34af1b333f9fed9e3e997dba948cb7944d6d70bc1665c6371165b4b4e45608b29c54bda7635074b8a7499dd45346401b4932d7933c194fea8e0c23195d0237bf3a
  | 6, 0 => 0x2ddf40852d068a482b1572ed2ac08e2a2a3340c929e7c0a82959f1e02716a74d253181022509d8022375fc012299d545221667ca220ff10c21de291821c3397c20f8aff21fcb46b41df36ff01dcdb2ab1d9d69d41cf6d4211c89afef1c19b9d91a4c28f819af33961973ba96195b733d18eb362e17c7dba5178ad40c17230de4166e168b1597e99c14e086fd141a76b913c66c2e112f8e3c10a9c6ff0fddc3580e19a4720d9354250d8b2d3c0d0ae2e60b0fd9760abf820b0a24ace6099c00e90708e0ff06afc90806af89b50564ef3204fe62e904dfc0be0460847a03c790e103777c55017a8bc9016c00ff0166564f00d1de6600a1ce6a0097b801002e0d70
  | 6, 1 => 0x6871509467e76f8367e1f06867c2a1fd6695720f65da373b65c48f5e62e6b6fe61b79bd061656cc561028e035ff218655da40d5c5c3d46b15c2230435ae147445ac89a0d5839681056b43278561d944655ee66a655a570ec54e9a5ed54da1a5553c4412253575de6531721835266b96151028f704f7074494f2fb3214aa33b4e485c4296483f1cce47a84aeb46f41195464e4e70454fd151451925f343ac037541f79dc341e07eae40f57c804024a09b3f4643733efba0993e77e15b3e35c2573e2668ed3ddff9da3986b7d43951afb63895a764377b82da375d99d53754e864356f09093359054a32fb844632e3770a31f75c6431462b78311919892f4ea388
  | 6, 2 => 0x95ea419695ba976a95b78279952d437594f491cb94d686ff9491451b92775be190f9640e900ee7d78fe891a58ee8dc768e1c8e2d8d1250de891ef90588c0512d88bf2ea188b0e71188a0c849885ba7308785e5c684c61eba83250bba82ba3c5481f0deb7814c0eee813db798812872a880f033f680ce1f59804e796e8034cf637fcbb1ac7f0860a37eef6b787ea15c127d7c14897d2083c67d08392e7bcad9557b5a55ad7aaeda94780a6d1d7635d246762b993175bd69bb752a9f6a74d9eca573f291db735b1c3072cdcecf6e4f3b366d515fb66d172da76c0b9b8b6bdaf34d6bd75e716b0d019f6ae878d06ac240326a5dc78269dab9c66944f713691e3a8a
  | 6, 3 => 0xc55add92c4f09f36c4b2302fc4977615c40e5f39c334e970c1b11ad9bffd0c21bfd8da3ebf263356bed14732bea0ccafbe64f809bdb7da74bd44e31abcbb5323bc94d1f7bbbca919bb1d1224b8c09f5eb608b0e2b5b340e1b2d64c00b27f23c6b18e9e29b04a3e89b02e8af4b0149a4eaf839bb6adbec4e2acac48b8ac986ca6ac8204e9aa02f89ea84a8668a68d4d4fa636d692a5890a3fa4657177a4536eb8a43a06fba3b16d32a1519d71a02461119fccd2cc9f1017879f0ceb619ed1dbf99e47ec2d9e444e2a9e1ed8a49d5ef0bb9c6cd9409c692a479c4ed8a89c301c7d9b5503b499626ac098ea05939898c2b2988d280b980b024f97d771779685063e
  | 6, 4 => 0xf13c561bf05879b0ee95da71ea63c9e4ea59ae82ea103acce926ddfee896400de81b1bfee7e2afcbe6f860b4e6eb3fb6e6e2c1dde5d8d28be5c84abbe51be44de2815011e1e371a2e1717721e1486bc8e130ec17e0bf63dae05e19ccded6dfaadd18cfd1dc872237dc80188fdbef465cdb859689dafa8e5eda874f31d9dea1ced93ad0d8d85e21ecd841e7c5d718e420d62bbfafd5fe3f8fd4e97b69d4ae23abd44eb2ccd44c6640d441e03fd39e6323d318453ad1eea083d1cdaab7d1828903d16b7f05d0f63536d0d92c90cf7b2735cc636a94cbe537e6caef3b36ca901ad1ca86292cc93a572ac7d0a230c7c78e4ec7c5a2eac6105cbfc6086beac5a2c734
  | 6, 5 => 0xfffc234effaa747dfededdaafe1ef63ffdfb8d23fbe58605fbd185c2facfc0a5fa878646f9631bd5f867a2d6f6884ea4f65952e8f5923239f4cca248f4cb0d82f3f16373f2ac37d2f2a4606d
  | 7, 0 => 0x7c1c5570793755e077c8e93077514a507488251073d08cc0738e0b9072ee8fc0722d66e0712ebdc0700583106e90f1a06e165da06a6b0140680ebd90673dec2065dd9d706470fe60623cdd00603ddaa05ec3ba605d0aab705b6bc7a05428e53053731230503857204fe62e904bdfd1504bd81f704a8181004a28404047b27a104786ca0047669ac046178710460847a0450d4910405b97903ee89f903d4d73703be739903b98f080342a7840319aac602fe4b1902fa3bd902ce2faf02cb75240295ab380258293a01f7a49f01bd4a740199ef1901925d00018fe0530189360f0172b0ac013e725900dc471800619bb30059c49d005933f70032277600124666
  | 7, 1 => 0x105f823510475c461029da22101f45e0100d5fb8100352240ffdbd690fe31d770f9a16040f878d160f3190460efb4af70eecac370ea2d7c50e7c10da0e4ff7aa0e4638ae0e3346e60e28f0df0e249aba0e16c2770dede98d0d6be8f70d2771800cb4ecc70ca8ad240ca6a9960ca29f6c0c99fe930c7960220c0d63bd0be671f10be1c84c0bc199b40baa24c80b7ecd520b50f6b20afb9e5b0ae5501c0adf61cb0adb161f0acd4d620ac140660aa6416d0a893a910a8378680a807cfa0a125f2c09d8e4e50975738c093428aa0931285a091ff9130912b50c09109aca08fb920e08f0121308de687b08c15b5f08a5546b089f21c4082c005d08254cc8080b0f24
  | 7, 2 => 0x1662f6a616530c7a161a5e7916126e5d15ee41cb15e2e7b015e13cc615cda23b15b52dbb15a4be2715a4668a159bef77157a16aa156800731553002b154e51e5151e2b79151ca17e151ae87415117c8914e4aed314a3a748146a9338143ec0de143705be142de24c1424cf7d14217717140ff2fe140e33d113d04df11378f22f137672e11372a75013693ca61349d39913428f67132f1a241313b6fa130d48c812fc14f612e8d30712bd2c8012b4a51b12a4c8e5128a3455125bcd51125267a3124338121224272b120886d611d20d8211c91c7711be8faa11a5faed116cbd10111aecc81107cd2010f9a30110f6726110f16e6b10ed5fcc10996439108162d0
  | 7, 3 => 0x1e2a7bd41e260be61df114301dbb7fd21dada13f1da771331d9c0e9f1d8e88471d6f8d5e1d52b30f1cff23441cfee3f11cbca0fa1caa9c0f1c2289631bf8491b1bf68bfb1be43f331bc39c651bb712981bb4496e1ba0d3601b905c121b8ef7b71b8059401b3a45c11b0946801af019971ad6a6421a8589ee1a2537cd19eae05b19c2af6319bc7cbc19a54b741999622a1992a2ad197a5e28193e69f5190e85ea18f1a19c18d512b918d1730418bbd53a189968f718994aee1821f8bb182122b4180f451117f6497f17f5f77317ab6a7017a7071917950b341786d88117717c4e174aa7b2174157d9172138a216dcd2fd16c30bdc16be81ab167d67ac16774edb
  | 7, 4 => 0x25ed559225e4ec0925a9655d259d160d25884174258763022576098c2575ec37257476352561db3425574ca22535df9a251e389224f7147924e527a024d5cedf24d4a93324a15c022483f34b243111f2242209b22421138123da877823ce1206238d40fc23795c4f236b14c2231ee142231774e022d3ad4f22bb68a622b174d222a477ef227cc1d122653b9c22651fcd22087f4c21bb727a21a342242194fd3a212e124b212c9b45211eab8220dbb25120ab37ce2075fe1f206f6328205bf47420583c20204dbb5e2044d94d1fed65941fd22d291fcd05d01fc63bf11f6340861f0dc7031efc86e81ecbde521ec5be421e826b4d1e653a331e5889591e563e89
  | 7, 5 => 0x2d3fe45b2d2f4cf52d29e2182d127dbf2d10c91f2d0d44ea2cf9a6552cc8b9c62ca35b662c9a85f02c9805282c493e332c1d7aed2c16d4db2bd6687b2bba6a7b2b3d326c2b3373f32af7d8be2ae514422acdbe6e2acc11962abdbd742a92c32b2a88c9c62a5a06972a4711e22a3f509f2a2be0e22a0efc9429f2277d29d1f96d29afdea129a077102984555a29789be5295746f1292d13202921914b29173e972907065a29033fcc28f0f19a28c422be28bea14d2870616e285f5618285aac73284f3cb0283a7ddb27fe83f427f3b4bf276548b12725a666271f96dc270a85e726d5629c26d288b326bc9b4e2653e8c1263b8671262b2e41261f43b625fe154b
  | 7, 6 => 0x348db3293442ca2c343774a9342848813406560033b2d4f8339a1cc93375ea243363b98e32f64bd332f22b1c32debba432d9f44932c27631328f6657328c5b413276eabb324680e0322f2089321cd60a32109d9a3208e43931ec69d331dfcf3f31c892c63183834d3173919c312a8df1310d84db30ea60c830e742463083bad53082962a3079c353306afc653068291430505e12303fdf993032ab25302bc9523020fa3e300d158a2fedef962fe3d8702fe25be82fdd1fd42fc314d22fb0a23c2f7ac83e2f68bc782f3610a72eea7c342ee4f8bb2e6dd5b32e4907fe2e462a412e3adb2e2de5ea1b2db933cc2da6c5f42d8c042d2d6815702d66fd262d6262f4
  | 7, 7 => 0x3b6d32043b5c10533b167bcf3b0548803af7821b3af0c4f53ad1e1403abcee063a81fc6e3a7e79003a76d6763a4c52e43a1a184c3a121e0c39ac08ed397d78223978076b3977c818396e15c6394f7137392c3bf3391ebf2b39110fb739050cc838e4e63f38cbbb4338b7deeb38b0118d3895a7643864e596385d43f53858153238310845382d2d953828db033808aaae37b4511437b3937a379074c6375d99d53731c482372a0b8536b12f8836ad8f843668b7b236683c863656d15f363b938a360969923602829835ff770035e29fdd35cbda3835776649355cbeb9354df6e0354404e43524e85034fc857034f8495934ef13af34ecbab334c87e9934b0057d
  | 7, 8 => 0x444a4e8f4438855244322a9c441cc6504405be8043f6471243eddcc1437be24043582205434085ab432c54ff4300bf5c42cace364265f7eb423ea27942385cd641cc292941a4b9874186236d416ac0f74152f51b413821d140da4d8c407082c840536b9f3fed874e3febe2223f93431f3f8a0e9e3f50007f3f3ef8653eefa88f3ee546983ea9a5e53e9bd2693e8a83ae3e349ca53e15e83a3df9b17b3de929c33de2f2633dcc8fa03da68a853d9db1bd3d9001a83d7f7e043d58a7573d54e4433d22fa363cf235383ce080ed3cd120473cb48d673ca73e6c3c91ba503c4d95d93c39625e3be90ced3be5a3843bdba2c13ba79ab53ba78a603b9872593b8b69b1
  | 7, 9 => 0x4a93f1cc4a7f689d4a6fd2424a28d3b54a25110049f05a3d49ed1aea49dfe14d49cd6c8549b0f14f4993ba254991ebbc4973bef3494b7a384910e94f4902cbd348ed2cfc48adcfbe48a5bfba48a2c65c484d4a4e484ac22c483beb194824d0d8481521d047f1890d47e5206447dbdb1e47d45f7a47d0201c47c45ad347b84d32479b4b6a478c3cce470e143d4701062346f79a3846e989a846e64b9746ca874d46a72b1346a6b44b4660eddc465ff16246458b2845b9e34345b4f11945a94b6b45850a19457c23f34579abad4574bee645633099455c19c84543a9a34540e1954521951945010ded44f9d4a944e232a544dc9c8544a0072a447534ea446d1794
  | 7, 10 => 0x516ddd40516873b551620b9350a12ca850a04590506757ff506545f7505ce1aa505c535d50325661500f8d5c4fa64fc74fa1e5214fa19d814f7c03e24f75d13b4f5652e44ee66d144ee501a04eb22e654e84c65c4e8332cb4e76024f4e6a249a4e58b3664e31695f4e2b36b84e12694d4e07d1434df0e2584ddfbfcb4dddcaa34dbecc444d8108654d64fe424cda8d214cd350ca4cb43de64c9d5ca04c81fc0d4c5b400f4c577c964c3bf8f94c3770e34c1aa5eb4c14dd134c04ce9c4bf869714bcd9fdf4b9ea4234b9d67d64b8ff29e4b8b69234b87360d4b8419324b6f30d24b2194454b1054384b0c93fd4b0abad04adc68f04ad7bf4b4ad732f64ab790b3
  | 7, 11 => 0x5a624d935a591db05a4573c75a1947395a1754355a10c26759d7032659cef29559cdd0ad5993dbf75959651459566317593f8f5f592aa25c5918c73958cc9aca58b8a662589fcbee5853f49b584941745823efbd5805616557d9d19157cb09b857ac7833579c5c13579092d3577e48d4577e2ca7575bbe21575a2e55571bbe0c56d70d6756cc8c3956cbeaba56bfdd0456802890564aa2c056172fa155fbce9255bd6b42557fcfc355735eab5563eaa45540aee954ddc9bd54a9ec6c53e0fde253d423bc52e8cbce52d55c1152b877c352ab1d7552705cae5262e4cf52629a41522736a751fcf87951f8302b51e7f83151b3237f51afe07a519e23e851791ac1
  | 7, 12 => 0x5fe535615fdf82e55fb80b9c5fb042ab5fada6465fabbb4f5fa00d0e5f4e331f5f466cd85f1bfec65f0e3d505ededc125eae0a9b5eabfdc75eaa856c5ea342f05e9a9ade5e7db6905e7d74675e6171315dfb5c0f5deff1245dcbb5485dc76b1c5dbb9c445d99a1cf5d8d19f95d7d5bf25d5b761f5d59db7b5d54cbdb5d4931875d3e0c245cfc3e225cd413135ca3db235c9431b45c825d9a5c7fb21d5c7562555c7150595c6f476e5c6612a25c5b33f75bf51a435bf4daf05b9f46cd5b7aae305b705f3c5b6eccd45b6e118b5b5068295b41d5465b4142af5b368de45b2f3c265b2e93c05af1613e5ad381ee5ac93b6e5aaa406d5aa7bac65a7b93be5a720df5
  | 7, 13 => 0x67a33bd0679fb0806781e745676adbce6761099c675a18fe6725d6f06701274d668ba23666871f83666aef9966374cc265f230e165ddad8965c3c2a565b78154659186626585e9a065724f1a65591ac4651942ec6504390164d372a1646921696432eaf864153e3863fb1a5a63b48ee263b34e5c63b29d7463b0db5a6376b4c863766c1e63715b4b636645386358160d62f938da62e81c5662e4e88662d2d3c962d07e7762c4de5c62ac398962995d7062834d1b624eb956621d397a6203ce9961c83a5a61ba8ae661b1026d61ae9e5761914494618c4d0761344ddc6118eb5160e5fbbb60c332b66085a5686047369a6046a595601ac4955ff8a51e5fe946b4
  | 7, 14 => 0x6eb390da6e88c24c6e73dada6e73c9ed6e676c596de6c1676dd382f16dbfc1e16db76bc36d8d79276d81e8236d7fc9b36d6ff0866d5445ce6d23c0186ce590ee6ce544c66ca223d86c8f3dfd6c8109446c76f2e56c6217df6c5cf4256c4af91c6c3dc0e26c2c393c6c00ed3b6bf4e8096bb356ab6ba66c086b99119c6b8dfc276b8b6b006b60c2906b5de5c76b09addd6b054a146ab0b4656aaa4d866a713c946a56cf5c6a48c6b36a2af70e6a11dc5f69edc73c695371486931a10569134c1e68d446ba68b5c0c16881079e68791919685e7eac684fc31d6840cb53683204aa68316aa9681fcbe1681587156808d6c56800ede367f936cb67c3dec267aee5f0
  | 7, 15 => 0x77cd323d77b008aa77a254bb7776f49a775f5296775adc95772961477726ff44771f7d7e76eaf21c76dcaf5376d4dc4c76ce001e76b5a5437699eb42765808c1764baf19761e2dba760cc01e75fe8c0275f0cd997592865f7547ee27753c07e775179cba74c2259b74be584274bddbd574b57cc774a03589744b9f7e73815f3f731e9c42731e3f8072b4321e72a67766728a1777726facdd723acafc722d2e887212ec4672021bde7195406670d5c63e70d09a8870b1bc9670868e186fbcf67e6f9dbf446f9d1c3c6f7d1c4a6f61aff56f5c367a6f4e40386f3b01f26f315bea6f04f15e6effa4736edb78e66ed852e76ed813aa6ed316d36eca64366eb90bd1
  | 7, 16 => 0x7d8df34c7d812bf37d5988e17d54df3c7d53849f7d34b0a47d1c89ba7d031f0e7cfc888e7ccff6de7cc2869f7cba99f57ca505fc7c82e1f47c7b40bf7c4c056d7c22fab67bd677ec7bc36a2a7bb813d57bb011c97bafdfc47ba3c7b37b989b9c7b7a4d537b7a3e9e7b65de5c7b5452f07b24e1ee7b19d7dd7af598d37ae0e5f97ad67c5d7acec0117ac81cb47ab812207ab3687b7a9630577a9339e37a6ea8fe7a5b11cd7a537c2a7a517f6b79fb3f7f79f2192479e0579479d246c479cf944979b0f3fa79af579e79a76ea5797e2614794d9a32791e48db7905ce8c78fc479b78ef703378cc40e878a7f128788cd1fa7884620878729f7478015d7677dd87c9
  | 7, 17 => 0x839b218083972e478395fe298389d7c7837e0d8c83630e938345f3558340458e832fce4082fbb57f82e4bc4b8281ac568263b932822b43cf821ae0aa81d4cf5581ce319281bb8ba18192b2ab818eccaf816956f581622191815beeea815837f58138d458811f46a88104524080cdc17780cd7d5880ad21be8095fcc28083970f80712485806fd2218038fc6f8038af1c801faf4f8005df9d7fef98ef7faeb73f7f9569a17f8d99237f86c1047f5fc63c7f421e0e7f1b81d37ec0aad07e9f431b7e7ebdc07e79bf1e7e67243d7e5af0207e47f6497e411e817e3c26817e35f38a7e336f0d7e2424f87e1bc4147e1a4b8d7debdfac7de040f07daf72f57dab1cdf
  | 7, 18 => 0x8a85e99d8a4829a98a417df38a3065db89d40a1c89bad9c489b17fe789b07a67895cf8428949b3d1893e98cb8921239e891d290b88d10d4b88cc68e988c8dce588b6a50988944f92885ba7308841a23688339c298829b12d8822ae6d8819113887f07e9c87e10a9587d322c887b7b87f87a6b2e8877160f6876ab8e287557940874c88b9873bec21871460a386eac2fb86e1058086df16aa86986728868233cd867af178866489bb8639a48586198ad08615a7dc85fe470a85a32ca2858a57b485806720854f07db8544b6a684fd8c9084e9e30984cb0d5984c3184e849e95728486811384695780843bf73a84304370842f56ce8420d2e984095fdf83c874e5
  | 7, 19 => 0x9275dab6920856b191dec2cd91cb531091ca301b91c385d791b5ca7f91ae6ec2914681b991373c699122944890fcc76490e47f3190b8a66690740fd7906690569063d43f903344ed8fd2db0b8fce728e8f95c5b38f62b4668f628bc28f417ff08f29dc4f8f10f5678f09f82a8ed3e7068e723a348e721bd68e71fae18e5c50de8e30ab1c8e19f1088ddaf89f8dbef5378d9392868d8b6de68d849d8a8d6fe40c8d4ce60c8d379d538d27605e8d07bb588cec0a138c841c378c7a63fd8c3112298bfe40f18bed02d08bd0c3738bd084208baa31828ba81eae8b79f9a68b7172418b2d777d8b2cf27d8b2c75018b01a6738acae1c18abadd4d8aae3d4c8aa76153
  | 7, 20 => 0x9b5c1ad59b50e68e9b398ef79b3392a69af563099aef50439a989aca9a7656bc9a50368599e9c3e199bf326d99a92f69996804f4995f538399562500994b12f698b88bb798b3cc0498b18e7a9892b5489889d2f69819b7f3980d13d997ea080897d4dffb9792bc04977319f09756ff7d973f3873970e908096f58e7e96833396965af0b69652c0e495d78da9957eb2b395673a18956438c8954d9e689525cb8594ede22994df568994d686ff94c70db9949a596b949046d8948933c7947ea7da946ec997946001be941ba994939861a5937cf74c9354d50a93509697933431bd932384a8931c876b9314ca9e930e205a930b1de192cbdfa492b4397f92ac27a7
  | 7, 21 => 0xa286b0cba2772b31a26cabc7a238f61ba1f8c9f6a1f4bb9fa1eef376a1cb6b22a18c1288a175bc17a15572d8a150ae92a1509fe5a1478ff9a1362bc2a131b1f5a1177999a0be3159a0b16f6ea0b081e5a0afdc9ba07a2417a046de26a00106239fbd96909f9d969e9f8f76ce9f7780a29f617b229f609a299f5ca97a9f576d669f3d62649f0892d19ef4ceb89eda14169ebf6cac9eb3fc179eaeee7c9e94b5019e8739399e326d989e0b1c189df0e40b9ddb05b89db2ca9d9da1f4c69d97bef59d89fdb09d7ad4b09d2605e59d1c78889d10d5159d07cada9ce7d3159cd8fa729cab334d9c9633059c785f3c9c389d559c3505149bee76e29b69a5579b5ed8eb
  | 7, 22 => 0xaaeac227aaba6789aa91c6c2aa5f8795aa329b54aa23edbdaa1f1d7caa02f89ea9fb3fd2a9e7cbbaa9a41f35a9a2b29fa9371bdea92fc687a8e1f0a2a8687b2aa8436bf6a8367773a822f42da80ff4f6a7f2ddcda7ec3683a7bb6ba9a7599dc2a756a8fea748be4aa73e437da738a31ba73685c5a702a874a6fdba69a6f8d173a6f4f4a7a6e11e2ba6e06938a6b358d3a68f5a10a67b5c5ba661bc90a61c0bc3a5e436ada5dc22d1a5c7bcb8a5b66e94a59b5f71a5960d32a4ad7d65a48e2ed1a4729fa3a46df18fa44216cba4309ca6a3983594a37197e3a35bd581a352e62fa33dbd12a2ffe79fa2f9e8b0a2f77c48a2e32547a2ab506da29b1ce1a291a1ff
  | 7, 23 => 0xb2271d67b20f4470b1ffbdf1b1a45df0b175da8fb16cdeb3b13dcac1b137981ab1355a57b1332c53b0e3f0f6b0817133b07df96eb04d41ecb0322bdeb018852ab0075598afb4d351afb39494afafd62cafaaf631af8f63b6af7b4d4caf6fb7d6af4117cdaf3fa690af36d6b0af18430caed79d5aae859567ae54bbc3ae5397ddae4665ccae418b45ae4044aeae2e300dadec3f70ade18f30adb38dfdada987d9ad9b786fad8d02d7ad8a3464ad7eb94bad6e078dad6abe44ad43b60aad3afae4ad147067accb744eacada66dac9e2fcfac8e30cbac86dff6ac785f70abb4e7bfabb2211cabaa2218ab67eda6ab4e03d7ab439648ab33b7e1ab2d9718ab09f1eb
  | 7, 24 => 0xb967e2ecb9577ea5b9497329b933891ab91ca265b8f9d960b8d76aaab8cec011b8b9647cb8aab136b8a97912b894572eb8928ca6b8753454b85ffbf9b826c9c3b7fdfaa3b7fbc58bb7e94af6b7aec6dcb7ae2f3fb7ac76cdb785aa79b75105fab73f9a0cb71bb563b6990f0cb6903785b6879fd6b615747db6131e1ab5e02e84b5c26758b5bd657fb55f71c3b521ca00b5049927b4cf3707b4a7bc20b4a595ceb47a3ea2b4712480b452b54fb4490a5cb4139795b3efd49bb3ef8589b3baed04b3b44f41b3ab63b5b387a89eb383e35fb371a759b33eb7c3b33600f0b30dfd17b2ff7a09b2efbd56b2cdf65eb29eb14db293f00fb2938408b27c1a71b25afb16
  | 7, 25 => 0xc2d79357c29fb517c29e4d83c2933f10c278c4dfc23362b2c215141ac1c83e42c1ba6bfdc1b79570c1a6fc40c18a17f2c15550e6c1517f6cc11c4f67c100d962c0bafaf2c07d514fc06cfaedc0581890c03f7d6fc0007aacbff80699bfea7c0abfd53d94bfcd712fbfc960cbbfbb575dbfa318bdbf70606fbf1dbb02bf168c14bf140108be4da411be2c9b62be2039e3be16f09bbdf71997bdeea03ebde8cf46bddfe7aabdd6975ebdb6a1cfbdaf7e02bdaa961cbd88adb4bd7b8d4ebd39d625bd03098ebc78eb75bbff8fb9bb9ae1a9bb55a2d6bb41032ebb2f9153bb200a34bb1706fcbaaf4393ba3a77b2ba392a8eba0fcedcb9eb35ceb9c3c907b98da961
  | 7, 26 => 0xca98ea5bca6ff0a5ca4cf7a5ca47d943ca28f773ca0e0110c9ec5b87c9d643acc9cd0d1cc9bf5ae3c9bc5864c9b086a7c9aa150ec99104f0c950749bc8cb8a37c8bc69d8c8a06d6bc89c7971c88111aec8657c26c83a6f7fc838f1fdc8139b88c813200ac811300ec7f43270c798569fc75c767ac757f473c71ae1a3c70aedd1c6adaf7ec693ace8c6298e6ac5c2f0c6c5a0a13bc590c204c56cb0c9c548ff95c530c5b7c4fae84dc4fad46fc4f43e09c4ce771bc4baffb9c4b7a673c468935fc45be2bec43d7ce9c42b8eb3c410afd3c3c206efc3c1a271c3bc3a09c3b039ecc3948c71c379e755c32c9f68c327340dc32243ddc31a205ec30962d0c2e0f430
  | 7, 27 => 0xd1f6418ad1e592afd1d855ead1cea398d1c2fac1d1c29b77d1744e8fd14287ecd120a047d1182d6ad0f63536d0f322c9d099da89d0874d1fd0643c96d0591c42d053bf5fd01f14b7d01bae82d0188b47d00f905bd00c9537cfe5f936cfd72cc5cfcd92e7cfa31860cf5bcad5cf493185cf34bbe7cf2198c6cefec192ced3df3dcecf33aace87d5c2ce73bad3ce587dddce4c1e61ce4681b6ce2c28b7ce263894ce1d4217cdb6aee8cd7d9df6cd653601cd57a393cd30f890cd2e917dcd176cbecd1053fcccd8c3b0ccb8b51acc8bf9f6cc25657fcbe524e5cbc5b979cb9eb3d6cb7f7110cb7bb82ccb5561eccb302512cb28a5a9cb06f2e7cab38a4bcaac4db6
  | 7, 28 => 0xd93cc6add9169014d9158c3fd90f6e84d90ca086d8ff9db6d8dcab8bd887a978d82930fbd8263f99d823f883d7ea02d1d7ce86fdd7c7d4dad7c66e10d77a7504d709f464d6fc603bd6db3db0d6d3ab04d677c52bd6720974d66a15b7d661f442d65fa46dd65d092cd64ef825d63ea03fd628347ad6159fb1d5fcfcfad5ee0678d5ea2eccd5e403b7d5e00bd6d5bf59e1d5b40a94d5afbee8d57e4ba4d5738ed0d550f0b9d54f45ddd548cb4dd540cbd5d51102e7d4e9cbb8d49b0d67d4650acad3fe30cad3f2ed67d394998ad3511374d33b514ad32da1d6d32cfc8cd30034bed2e1d6fdd2871594d2860448d272abded22a28bcd21f9bcad20678f1d1f83390
  | 7, 29 => 0xe20e88aae1ed7347e1d23d17e1a5806de19113e0e18fcf5fe180469fe14887e3e0f0f0abe0ed4bb3e0d044f2e0bdbb09e06bb316e050d2cde04f5267e034ed4ce028eb1ce027a8f4e026a7cadffbd93cdfb6e8fddf8b7f5cdf867fa8df6193f5df48943fdf231c2ddf0e3c92df0c2337df01a3cddec0b875de89b3a5de744e7addfff954ddf92ff8dde67a4fddb0d7d2dd967d01dd95338edd903fc7dd853109dd65eeeedd619bbfdd5a627bdd53295fdd4579ebdcb69185dc991324dc851713dc795ed3dbee08e5dbb80e74dbabd0eedb8242d1db2b5c08db0f6111dafdf39cdae05f2cdada47b8da6ffdbeda69a4a9da2989a5da27460ed9de5e16d9515143
  | 7, 30 => 0xeacabc4ceac8810beaab3368ea7b32b5ea44a126ea427f77ea3e7fdfea13b151ea029e2ee9fafa9be9eb780ce9ce2bbfe9c90187e99050e5e8ff62efe8beb8d6e88fbd1ae8801c1ee863abe9e7d76ebbe7c8afe7e775d8f7e7458f72e7267285e70d5ee9e6e65891e69165f9e675b20de658c27fe63eb549e6316f32e5e86c37e5a70326e58ad9bbe56426c4e54b7ab0e53685c5e4f90b58e4e2a204e4bb185fe4b1d624e49b0f0de42e2db1e3e9fea4e3e7848ce3e4a704e3b1e176e38ff871e381e2c4e36ce27ce3631babe34822b7e3384d1de3380dcae332ddc7e329f155e3181e85e2ca61dde29cea09e281d280e2678ee2e24a4abae240ea3de22247f9
  | 7, 31 => 0xf26477a2f2578942f23c18b8f22038aef1ee8b15f1b1323bf19adaf3f1750566f1581007f150f215f149d7c0f0edf4d1f09a54eff084efecf0804683f0757e12f0690b39f065ef37f0537673f0509b5df03a5f63f033c1c0f0276f50f025a432f00820e5effb195eefe11464efc962aeef7ec1edef7294f6ef605589ef3c69a5ef2ac8d8ef1cbbfdeef96432eedaf0f7ee96fff5ee8077aeee6c6bf5ee203ef3ee01d6b9ede01e42edb5595ded79f361ed479479ed3cbbceecfd24abec9fe7e1ec9583bfec907bc7ec8f489fec8ceecdec6d36b7ec3d62a9ec1ebf8dec162882ebdd0ed1ebdb6968ebcf084feb8f6beceb74b190eb16c8d7eafc307eeaf586e5
  | 7, 32 => 0xfa08a6a1f9e42316f9e1dc96f911e4dff8e6333af8e5f3e7f8ad9a4ff8a1e7abf897769df8533437f81618aff80c09cef7eec93af7d5f4c2f7c50289f7aec0f1f79b5964f778083ef7715dfaf770ca1ef753b118f74af844f70ad3ebf6fb7bf4f6e0f21ef6d94fc2f6b68e0af6ac083ef6a4c6e2f68958aef677fd35f66f5c4af6482438f61b85c1f611ac62f5fc3eabf5d854d3f5c03968f5a9bf59f55cac8ff54b6f3ef52ae014f4d74ed4f4d6917df490bd91f481c700f47cca0ef45568c2f41331caf3ef00cdf3b0f5fbf3aa715bf3a223c5f3a026fff39db31ff37035a1f34ee06af3084898f2eaed9bf2d5ed53f2d12f01f2b9ab82f2aa6c83f2a118a1
  | 7, 33 => 0xfff43477ffd004d4ffc1976eff9698aeff27a048fef671abfef5a527fecb7d6bfebea222feb1dc00fe9e0f6ffe84deb6fe77445ffe6a321efe5f3c32fe3a879cfdfe596afdccb3dcfd8db87afd6fb3a5fd6d07d1fd492919fd3a4433fced1096fcddfe6afcccb5a3fcc9b7d7fc6d5c43fc674350fc53639dfc3810c3fc11692cfc0480a0fbf8ec9cfbdec14bfbc0adeafbb2b308fba2642efb87b37efb7c4545fb6cd5dffb2b6ac7fb1c270dfae3deabfad6ac82fabefa9dfab68a94fab47c1ffaadd1dbfa903ffbfa742099fa721f36fa571e1dfa4b99d5fa31aac2fa20e9edfa1c3782
  | 8, 0 => 0xc4275ce0c3765b00c359c1e0c3382bf0c1256550c0d63bd0bef26120baf37b10b5c89ec0ae73bb40aca57660ac9c7180ab3dc890a6f2ba00a6d03160a1c270d09ea54f009e248cc097fbce309787fa40969b65c08f0121308320c6d082676e2081d600007a07851072ee8fc06f8c65406f28f8006dbacdf0697c5c5067d0ac20640a8a8062d427b05ad804e053731230536905c0531325f0495e24a0462e5cb0459a41b03be739903b0233a03af7e69038de910038bcbba034096e102fe4b1902f017b00264e3e6023f935702141e1801d380ce01cc040501b61bb501a205270189360f0161d885015f2a830147cd83009f20200088e64b001246660002fecb
  | 8, 1 => 0x18ab08f7185bc132183a1b5617f1917b17bdec2f177cdc66176d2b5f1769dce21758e01d16bddd6a16974ddc163241e316023be415cda23b15a422ca15887434156800731553002b15406c0f151e2b7915168b2514e6ddd8141c6c3c13d253a113aec90f136638d7135cee4f133a298f1324ade41318894012e1a7e2129a63bd1225d94d11ef8f1411ae4df011a5bb9a1199ced5117af57b113fd63d113c8ba5110dbdc71091c72b105b211710451a90101e185c0febee640fb301df0fafedc10fa6dcba0fa6aace0f6ad35f0f5defdc0f1884d50e0ac7bf0dda92540dcb75420d873f940d7258c50d629c640d586ef60d55534a0d41825d0cbc791b0c8e2233
  | 8, 2 => 0x2540d519253f2be324c5668d24497865241faae123dcdef323d7dfa923d2a96123b5d79c232f1baf232dff0a21b5e2f821ad83dc219c89f9213668e8210ec67120e72c4520bea25f20969f65207963bb204a02df2011c0ce1ffbe91a1fc78f7e1fc63bf11fc202921fc01a201f8e24741f7407dc1f6291dd1f6186e71f0fe1a91eff685c1e8356941e809a5d1e7ff75c1e4f268e1e3444511d53bf5a1d107a491cfee3f11cf219421cd463761cb6841e1ca598921c9184271c66f8a91c51b0931c3acdba1c3483d41bb4496e1b8ef7b71b6be99b1af3bcb71a8c62cb1a6a8be61a47fa961a33623d19f3b61519ce66f419b039d219a6a44419a30d121975c7f1
  | 8, 3 => 0x306afc653027ad362fb30db62f3c13a62f15f25f2ec04e8f2ebff71b2ea988cf2e9808942e6c38ea2e53064f2e213d662defb7be2daa357a2d6f2b412d6262f42d436c0f2d3a90312d1fff9d2ce011202cd037e52c5f5ba42c3362922c1f8ef52c08120e2be0aecb2b6b5e552b32fe422acc11962aa6e4902a913bd02a6dc1992a1d8b2929f2277d298024ef29692a9029625f922957764e2956aa6c294aa70a290cf43028f0f19a28c422be2874f83b2854021628000c8727e23a1127d07af527cc4ad827c4aafa272879e2271f96dc2714538a26fa2e8e26e5e73d26b2e66226871ef8266988a8263b8671260afbe82588417425684bdf256278f2254a4cf3
  | 8, 4 => 0x3e0166703dfd6c183df874043db63b843d57dec33d35c7273d0d42c93cd311d83cb075153c51cf7d3c5159973c338e443c312aff3c130ee03c11454e3c06697e3b8ae0e13b1ff75e3afc530f3a2347b23a121e0c39c56f693977c818394df9c63914e5b638ff950938c7938b38c160e438bbcecd38b3b1e1387aa06f3851a43538490b5e382d2d953826c65737edd7e837939dfd3791bb1b37748af73759b0fc371c1c5836fccded368be4ac36736ef5361bf13935eafd8c35d0049d35959c18357cd31e353d05d934ec421c348599ae347535df343ba28233ebfca033e2c10933b99e7d33b987f832a6ecfa31e5fcb031ced80a31875896313f2706312f1bc6
  | 8, 5 => 0x476e91e34767e1c24754752f4729728b471dc7004701062346e61f9d46099d1445f7ff9045d76cdb45aa940445a2820c4598a226454761e144f9d4a944eddc6244e81a6e44e232a544a2f93e448dd021448cd25844388552442b6de144224d0e4421414b43942626438bd949433a06ab432cbdcb42fad6dc42cace3642c0bdb142a61a39428ae1754278fbf2425c81fe4259bd864201827d41f0f98241e372b541c6a3c541b03c594189f7204168cb83413c9dd041330a3040cb239440ac12b4409fdc2b406e2708406746364057b245402a66b33ff0e56e3fc13f943f807b8f3f54d3ec3f3db45e3f18ebac3eef5bb53eda10bf3eb485a13e60fc0b3e2c57a2
  | 8, 6 => 0x52a4c00e52a07ea15263e1b3523db5535231da6f5230208e521aa4e352128c045200f17d51cc4d9e51b3237f51892d0c5126c97850e50b9650aad10950a16b14508d943e5038089b503646a44fc9120b4f845e804f6f39334ee501a04ebad1534e9ca1cd4e77a1d64e4345f64e3dfe184e16d4b14dfecbb04dee9c0c4dcca4f04d0a8d594ccdc2724c5a8a8d4c4f0c454b9ea4234b8419324adc68f04ad7bf4b4ab790b34a7fd9964a7f689d4a770fa24a6f8a5a4a470a80498044164962fa15493473eb4930c50a491642ce49121e0c490ff7cc48f6a41748cc5db648442fb7481a28e547f31c6447f1890d47df6d1f47d45f7a47cba84b479b4b6a477f4f88
  | 8, 7 => 0x5edc7b955e5dcebc5e577de65e427be25e0eebbf5e0357bb5de771575de681085dc6304a5da6afb85d565aa75d451d8d5ce3b2375cd8eb5b5cc965bc5c9aab1a5c7e8bb85c3b04d45bf51a435bf4daf05bd8beee5bc48fba5b8e50d85b55b6fa5b30c4b95af355645aaa406d5aa1e1bc59f9345959d896f559879bba598711485924a2e059043ee958b8a66258b0ee215899041158881bd9587f4da5585c43f05806a9ca5805616557d9d19157cb09b857c51660576717ae56bfdd0456bc9781565fd3e1565a1bd756172fa155e6a51855e0e26b55735eab554077b254976a0b543f5a0f54394bdb542aa3cd53e0f7f253dcd4d75300cdad52eeb15852abad14
  | 8, 8 => 0x6b4466116b42b8d96b38eebe6b05fd2d6af65a586aec79e76a4266946a10bdee69abbfd569933ef56973324f696bfbfe692404c269177c1e691753d768f453aa68f37a3968e27f25682e38ef6826e3706812bc0967f936cb67f8a625676f472d6738c55566ea402a66e8704566b2832f66a6e747668b237f666aef996666a109665b3fb06636be6e65f8f518659dd5c2657145486541b366649b5a71649a7c876497d9cc6436cc18642402c56412f45b63a256b2639547ad62d07e7762ce076c62cadcf5629ff3ee628c90476289cbb762642fbc624f608a621b66336218ef7661a910386124dfbc6074954e6069a751604b10675fd71efb5f4e331f5f10cacd
  | 8, 9 => 0x750f987574e0f48b74b17eb5747e274d7463c262742896037421c6fe73bafa4273b6c09773678279735dba487338c12b731e3f8072e6d0ae72c6d69b729b1089727898ab726c2614722a941e71f442c471f1356c71eb9c4a71e316c271d1f3dd71a3d26e71649e8c7117c37c70d5c63e70c3a414708896f5708347ff704e9683703bdf1c6f6137856f3fba506f2d95066ed852e76eb90bd16eb8e9886eb318436e79d5a46e55d9dd6e3bcd366da76bba6d942d026d7ae6776d6e4f056d6569566d4d31cf6d34cba86d06097a6c8c1e456c75cd386c5cf4256c41f6326c10b05c6c09f0f46bfb5a8e6bb29be66bac88196b8dfc276b7fdeab6b5de5c76b4f2fea
  | 8, 10 => 0x7f1c8de77f01a9f57ec0aad07e8202f17e784afd7e21f45f7e1321787dda74e07dd37d647dce07847dab3e7f7d83de6d7d3d153c7ce8d3187ccab0bd7cc2869f7c9fb36f7c88e2e17c4219467c086fc57be01a067bd677ec7bc2f1937baa48dc7b9cd9617b95da117afc607d7aa7d06b7aa51eb37a7d31327a7857107a5f652f79ffda1d79fb3f7f79e750a8798d684879456d1b793ea34578dfc1d3789df292788cd1fa786a5fa5785d7799783d1cad7833460c7815d67d77bd8a8a77af2946779d2f9777653a5f775adc95773261ad7726ff4476cb3bfa76b6bb7a76783edb765a676f76517b1c764026507608f93a75415dbd753f76a47520245a7512660f
  | 8, 11 => 0x8b1624028b0c6de98a85e99d8a334a8a8a22325b89bb4d8a8957eef688dcf3d288ba222c8874ad4188740fe3885e53e08858f3a78826568f8808806a87e9b46087cec442877ee1548777a5bf876f87a9865cd19c863b7d1186287eac861f698a85f7f21b85ef9b2385d00cdd85b5fe138553510a854ae3408547efcd85294c618521dfff84ad407f84a500a0849e95728458bbb38456359f8395fe29836f9bb883630e9383585d198340458e832916a1831fcb6e82cf7ab78280693e82351e74820bc9be81622191815beeea81478ce3811b27ed8119c1be80a896298075e2668074a0ce804ad1a080426dff7fb1dc527facfbc07f98f3667f5ea3107f33d482
  | 8, 12 => 0x97c5bcbf97823faa9743f3f3973f387397146e8596a428499680bfcd967504ad95febf9e95d8b5789558a5fa955603e2952dfc17951dc52e95028f0694e1ba9f94df568994ba2b8b948cf6b094662135937a988a92f4cbe792f26a8b9237cba591f4ad5b91e78af391e07f7591dec2cd91cd7ff191cb531091c1a3dc91ae6ec291ad4cf1915833f490f6e87c90ea588b908cba9e9063d43f8f39b8148f3576a78ec518948ebf090a8e71fae18e53a9528e5297e38ddaf89f8dcbe8ee8dade4aa8d3c883b8d27605e8c7931838c40eab28c2c44368c1967b38bd084208baae22f8baa686f8b999d1e8b95cce18b948ef68b79f9a68b3199d38b2e97008b2bfc6a
  | 8, 13 => 0xa67e4b98a63b2026a5e11150a59cde46a545fcb3a536c01ea51c28caa50b2a7ba4f94e22a4bc9dbba497f382a4354c1ca40fc583a3da2136a3908e8ca38c99e0a3674c38a2f2fe7aa2a9554ca26cabc7a1ca04dba1a94706a19479bda151461ea1177999a0be3159a0b081e5a09f0737a07f6a58a039a0dd9fca57c29f50d9fc9ef853979edd59419e96a96b9df00ea39dead8ec9de1783d9ddb05b89da1f4c69d9ebedb9d92bebe9cdc78079ca0bea69c24836b9bf05d9b9be3c1af9be23c5a9b398ef79a5b24e69a465f289a3b188199c83b4199690c27996804f4993b55c49935b427991faec398f180ca98ce8df49889d2f698232d03980cedb79809e21f
  | 8, 14 => 0xb264c8b9b1dcc42bb175ec91b16cdeb3b160be03b1330fb2b0e75b2db0bdc282b0b5f44fb04d41ecb000fe5eafea2aeaafb99b13afb92e9caf064ccbae83be7fae6e9419ae6e6326ae4fa7beae466418adce60b6ada987d9ada90f42ad9de8ddad7eb94bad79806ead771e5cad4e2ec2acc446ebaca13c30abc6c6a9ab896928ab866158ab33b7e1ab032519aafab23caade99a3aad809adaabbc8b5aa9a885daa86671faa611753aa40e17aaa339ab6aa0edbc2aa0770f8a9fbf42ca9b017b9a986e509a9187f5ca911288da8f215aaa8f0b6b6a84ff647a818c5dda8076a8ca7f2ddcda7a77b27a79933baa75e147ca6ef72ada6c61e1ea69474b9a69264aa
  | 8, 15 => 0xbfa318bdbf8907b4bf74a209bf67fc7cbf223973bf1f469abf1dbb02bede7e32bed6d0d7be9ab23abe6b89babe5f4f32be2a0786be270861bdfe1b49bdb6a1cfbda7921ebd3671dfbcd8cef2bcab0741bc16261bbbd8fd5cbbc30ee2bb62cb71bafcd157bacb8b98bac3b7d0baa03fdbba63bd13ba0fcedcba0e11aeb9f9b62fb8faaaa9b89c897bb884093cb7fbc58bb7ee72f3b7e65d1eb7d5b8d2b7915883b6a3d870b6a3c01db6748299b624388ab615747db5fb12bab5e5e840b583e091b5647040b552a714b4528290b3e76d06b3b44f41b3a28e7eb385e789b35fab65b3462f17b3311d88b32e06b0b32c30ffb32a467bb2e226c4b2bf8df0b276a524
  | 8, 16 => 0xcb456df5cacf0c23ca6ff0a5ca68e9cbca56b96eca515fa2ca464b2fc9ada6efc94b24a8c9114e44c8fbb0acc8aa3724c8a1ee2ec82986fcc813200ac7fc9c00c7ce2dc4c7a1cec6c77faef7c7577dcac72084edc6d8651bc6b8c54ec6b07c4ec6adaf7ec6738c88c633e951c630cc8bc60a83f9c5d010efc5619111c522e571c4fae84dc4f94da9c4f43e09c4bfe976c4b59df1c48f5eedc48db83ac4789cdcc4487dfac441ca65c423fdbbc3f3a7efc3948c71c374086dc33eb8fbc32c9f68c2b46190c27e18fbc24f7026c1f3b1d3c1d3af03c18254a1c17b3f0fc13c28fbc118a86fc0d291acc083ca66c0767496c0581890c050604fbfc9043fbfc6a140
  | 8, 17 => 0xd6f01cecd66c9d4ad65d2d27d6589b09d6560a9dd64196dcd628347ad5dfd4a7d5dcbe3dd5788776d5738ed0d56385fad55ae72cd51102e7d50b5b2bd4f3b7fcd4b1a816d43799a7d3e1292ed3d138fbd3b0228ad3670d93d32fe24ed31c2728d2b856f1d2b24dc2d2960bd9d2624941d2452a87d1c7619dd1accaf6d1a7875bd166a199d0f623e0d0dd81f2d0c376f0d0a62cefd07ab067d051e11cd039d6f1d01bdeccd0188b47cff42bcfcfd176d8cfc00ff9cfa00f99cf5997f8cee49b55ceddace0ce8821c6cdf629eacdc52a14cd8be082cd416eb1ccb940b2ccb82137cc9c3054cc5331d2cc1a2c4fcba323f1cb7f30f2cb657fe8cb540110cb4bade5
  | 8, 18 => 0xe0a9ae3ae0a53bbee06bb316e053aa36e0405ea9e03fbb9ee03f6b70e027a8f4e0262f33dfdc36ebdfc83041dfb587fedf954443def69d94def5211bde7d95bede744e7ade2d65d5de1a834ade05faadddfc2243ddf76ac5ddba4ae3dda306bbdd903fc7dd84b872dd5ebe0fdd33ff3ddce0cfebdca9067fdc9f585ddc79141ddbf474a5dbf14eb3dbec671bdb567218db34d81adad83359daa9da22da514801da2989a5d9e7f2e8d9d79d5cd9c91a02d9af5606d9973b54d978ee12d9735368d971700dd906ad7ed8d86b3dd8a14b62d87e7f7fd86a1bc3d8283e70d819fe37d8043741d7db514ad7d96b46d787700bd72badebd727623fd71b0852d70ad9f0
  | 8, 19 => 0xeadf3457ea9f776eea97ee80ea90ae60ea7be90bea52d8c3ea424883ea3e0748e9ea6938e9d490a2e9c16110e9ba52d8e93224d9e8ddcfc9e8855c97e85a0f65e8071f8ce8010082e7f43b8be7b16202e7458f72e71d1baae71504e9e709f652e6fd2f9fe6e5ef06e6e32207e690ec32e685abd0e65be4f4e65b1678e6466259e63eb549e5dfec0ce5a58c9fe578dcc9e5732ee5e4dc876ae47d89cee46f690ce41ab2ede3ff85ffe3f6aa71e362a314e34b63b6e3380dcae310e216e2d82c96e2ca8c61e2b78cdde2b74b4ee2a3e031e273f793e2678ee2e236bb04e231d64ce213e5e4e1ed7347e1c387e7e19f4c4be192fd5ee19113e0e0d24e69e0bdbb09
  | 8, 20 => 0xf5b1ca83f57f0010f539e004f52349e4f5046735f4f26090f4c3a77ef46ab0d8f45568c2f424de39f418e304f39db31ff39d169af391528bf37b3450f37035a1f339fe58f2da43b6f2c31185f2a118a1f24a356ef1d8ddadf15abfb8f150f215f102de84f0f991e3f0dc6f23f0c095ccf0b48393f09a54eff064950af059d3adf042e7e8f033c1c0f0138211efe444b9efc7662defa8c675ef566a9aef313b18eec061b3ee7ccbaaee3af862ee197f74ee03fbe9edfc43caed9dc1b1ed8f4ca4ed6964a5ed429ed0ed1d5fccecd3cc46ec4e9319ec3a2824ec06abfdebdb6968ebbbeb06eb9d94f5eb768b55eb5d7f7ceb27942aeb0bfb93eb054de0eae673ed
  | 8, 21 => 0xff307104ff1f7721ff024ea3ff00bd64fef671abfe8cda03fe82ca5bfdba7e16fd721e43fced1096fccfbcc9fcb1e6cdfc2c68defc242765fbb39a88fba742b4fb557e15faf44738fabe3723fabbf999fa793df5fa77d78efa75066afa4b99d5f9dd918df92b6a14f918fb9ff8d4b213f89da6fef838768bf8376d7af7f0a1a8f7e65623f73537e1f6ecd2f7f6e0f21ef6b9a2fcf6a96a58f69fa519f611ac62f60f9281
  | 9, 0 => 0xfc2c68def7f0a1a8f15abfb8edfc43cae9d490a2e19f4c4bdce0cfebdad83359d3b0228ad0c376f0ca6ff0a5c3948c71c0581890be5f4f32bdb6a1cfbaa03fdbb7d5b8d2afb99b13ada90f42a9fbf42ca59cde46a09f07379cdc780798ce8df490f6e87c8ebf090a8ddaf89f861f698a7afc607d77bd8a8a74e0f48b6b5de5c75bf4daf05b30c4b95aaa406d58990411565fd3e152a4c00e5230208e4ee501a04e9ca1cd4962fa15438bd9493cb0751537939dfd35959c1833b99e7d2c5f5ba42a1d8b29263b8671260afbe821ad83dc1cf21942151e2b791225d94d11ae4df00dda92540c3765b00baf37b10697c5c5
  | 10, 0 => 0x8ddaf89f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f000000000000000000ff00ffffffffff000000000000000000ff00ff00ff00ff00000000000000000000ffffffffffff00000000000000000000ffff0000ffff0000000000000000000000ffffffffff000000000000000000000000ffffffff00000000000000000000000000ff00ff
  | 0, 1 => 0xffffffff000000000000000000000000ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f00000000000000000cccccccccccccccc0000000000000000aaaaaaaaaaaaaaaa0000000000000000555555555555555500000000000000003333333333333333
  | 0, 2 => 0xf0f0f0f00000000ffffffff000000000f0f0f0f000000000f0f0f0f0000000000ff00ff00000000ffffffff0000000000ff00ff0000000000ff00ff000000000000ffff00000000ffffffff000000000000ffff000000000000ffff00000000000000ff00000000000000ff0000000000000000ffffffffffffffff
  | 0, 3 => 0x55ff55ff0000000055ff55ff000000005555555500000000ffffffff00000000555555550000000055555555000000003f3f3f3f000000003f3f3f3f000000003333333300000000ffffffff00000000333333330000000033333333000000000fff0fff000000000fff0fff000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 4 => 0xffffffff000000000000000000000000ffffff0000000000ffffff0000000000ffff000000000000ffff000000000000ff00ff0000000000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000cccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa
  | 0, 5 => 0xff000000ff00ff00ff00ff00ff000000ff000000ff0000ffff0000ffff000000ff000000ff000000ff000000ff00000000ffffffffffffffffffffffff00000000ffffffffffffffff0000000000000000ffffffff33333333ffffffff00000000ffffffff0f0f0f0fffffffff00000000ffffffff00000000ffffffff
  | 0, 6 => 0x3333000033330000ffff0000ffff0000333300003333000033330000333300000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f000000ffffffffff000000ffffffffff000000ff00ff00ff000000ff00ff00ff000000ff0000ffff000000ff0000ffff
  | 0, 7 => 0xaaaa0000aaaa0000aaaa0000aaaa000055555555555500005555555555550000555500005555555555555555555500005555000055550000ffff0000ffff00005555000055550000555500005555000033ff000033ff000033ff000033ff0000333333333333000033333333333300003333000033333333333333333333
  | 0, 8 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f00000cccccccccccc0000cccccccccccc0000cccc0000cccccccccccccccccccc0000cccc0000cccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa
  | 0, 9 => 0xffff0000ffffffff0000ffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000000000000000ffff00000000ffffffff000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ff000000ff00ff00ff00ff00ff000000ff000000ff000000ff000000ff00
  | 0, 10 => 0xf000f0f0f0f0f000f000f0f0f0f0f000f000f00ff00ff000f000f00ff00ff000f000f000f000f0f0f0f0f0f0f0f0f000f000f000f000f000f000f000f000f0000ffffffffffff0000ffffffffffff0000ffffffffffff00000000000000000000ffffffff00000000ffffffff00000000ffff0000ffffffffffffffffffff
  | 0, 11 => 0x550055005500550055005500550055003300ff003300ff003300ff003300ff0033003333333333003300333333333300330033003300333333333333333333003300330033003300ff00ff00ff00ff00330033003300330033003300330033000f00ff000f00ff000f00ff000f00ff000f000fffffffff000f000fffffffff
  | 0, 12 => 0xaa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa005500ff005500ff005500ff005500ff005500555555555500550055555555550055005500ff00ff0055005500ff00ff00550055005500555555555555555555005500550055005500ff00ff00ff00ff
  | 0, 13 => 0xff000000ff0000ffff0000ffff000000ff000000ff000000ff000000ff000000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f000f000f000f000f000f000f000f000f000cc00cccccccccc00cc00cccccccccc00cc00cc00cc00cccccccccccccccccc00cc00cc00cc00cc00cc00cc00cc00cc
  | 0, 14 => 0xff00ffff00ff0000ff00ffff00ff0000ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000ff00ff00000000ffffffff0000000000ff00ff0000000000ff00ff0000000000ff0000ffff000000ff0000ffff0000
  | 0, 15 => 0x3030303ffffffff03030303ffffffff03030303030303030f0f0f0f0f0f0f0f0303030303030303030303030303030300ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffff0000ffff0000ff55ff00ff55ff00ff55ff00ff55ff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff0000000000000000
  | 1, 0 => 0xf00ff000f00ff000f00ff000f00ff000f000f000f000f000f000f000f000f000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a05050505ffffffff05050505ffffffff05050505050505050f0f0f0f0f0f0f0f05050505050505050505050505050505
  | 1, 1 => 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000f0f0f0f00000000ffffffff000000000f0f0f0f000000000f0f0f0f000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f00000f0f00000f0f0000
  | 1, 2 => 0xf0fffff0f0fffff0f0fffff0f0fffff0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0fffffffffffffffff
  | 1, 3 => 0x1155115511551155115511551155115511115555111155551111555511115555111133331111333311113333111133331111111111111111555555555555555511111111111111113333333333333333111111111111111111111111111111110fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ff00ff00ff00ff0
  | 1, 4 => 0x330033003300330033003300330033003030303030303030f0f0f0f0f0f0f0f03030303030303030303030303030303022aa22aa22aa22aa22aa22aa22aa22aa2222aaaa2222aaaa2222aaaa2222aaaa2222222222222222aaaaaaaaaaaaaaaa222222222222222222222222222222221f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f
  | 1, 5 => 0x33333333333333333030303030303030333333333333333300000000000000003333333300000000ffffffff00000000333333330000000033333333000000003333000033330000ffff0000ffff0000333300003333000033330000333300003300ff003300ff003300ff003300ff003300330033003300ff00ff00ff00ff00
  | 1, 6 => 0x3333cccc3333cccc3333cccc3333cccc33333333ffffffff33333333ffffffff33333333cccccccc33333333cccccccc3333333333333333ffffffffffffffff3333333333333333cccccccccccccccc33333333333333333f3f3f3f3f3f3f3f333333333333333333333333ffffffff33333333333333333333333333333333
  | 1, 7 => 0x444444444444444444444444444444443f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f000000003f3f3f3f000000003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33ff33ff33ff33ff33ff33ff33ff33ff33ff000033ff000033ff000033ff000033cc33cc33cc33cc33cc33cc33cc33cc3333ffff3333ffff3333ffff3333ffff
  | 1, 8 => 0x555500005555000055550000555500005500ff005500ff005500ff005500ff005500550055005500ff00ff00ff00ff00550055005500550055005500550055005050505050505050f0f0f0f0f0f0f0f0505050505050505050505050505050504444cccc4444cccc4444cccc4444cccc4444444444444444cccccccccccccccc
  | 1, 9 => 0x5555555555555555aaaaaaaaaaaaaaaa55555555555555555f5f5f5f5f5f5f5f5555555555555555555555555555555555555555555555555050505050505050555555555555555500000000000000005555555500000000ffffffff00000000555555550000000055555555000000005555000055550000ffff0000ffff0000
  | 1, 10 => 0x55ff55ff55ff55ff55ff55ff55ff55ff55aa55aa55aa55aa55aa55aa55aa55aa5555ffff5555ffff5555ffff5555ffff5555aaaa5555aaaa5555aaaa5555aaaa55555555ffffffff55555555ffffffff55555555aaaaaaaa55555555aaaaaaaa5555555555ff55ff5555555555ff55ff5555555555555555ffffffffffffffff
  | 1, 11 => 0x8888888800000000888888880000000088880000888800008888000088880000880088008800880088008800880088008080808080808080808080808080808077777777777777777777777777777777666666666666666666666666666666665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
  | 1, 12 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000a0a00000a0a00000a0a00000a0a00000a000a000a000a000a000a000a000a000999999999999999999999999999999998888888888888888888888888888888888888888888888880000000000000000
  | 1, 13 => 0xaa000000aa000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0
  | 1, 14 => 0xaaaa000000000000aaaa000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa88aa88aa88aa55aa55aa55aa55aa55aa55aa55aa55aa00ff00aa00ff00aa00ff00aa00ff00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa00aa0000000000aa00aa0000000000
  | 1, 15 => 0xaaaaaaaa000000000000000000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa8888aaaa8888aaaa5555aaaa5555aaaa5555aaaa5555aaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa00000000000000000000
  | 2, 0 => 0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa00000000ffffffff00000000aaaaaaaa00000000aaaaaaaa00000000
  | 2, 1 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa0a08080a0a08080aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa5555555555555555
  | 2, 2 => 0xaaaaaaaaffffffff00000000ffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaaaaaa8888aaaa8888
  | 2, 3 => 0xaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff0000aaff0000aaff0000aaff0000aaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffffaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaffffffffaaaaaaaaffffffff
  | 2, 4 => 0xbbbbbbbbbbbbbbbb3333333333333333bbbb3333bbbb3333bbbb3333bbbb3333afafafafffffffffafafafafffffffffafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0fafafaaaaafafaaaaafafaaaaafafaaaaafaaafaaafaaafaaafaaafaaafaaafaaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
  | 2, 5 => 0xc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000c0c0c0c000000000c0c0c0c000000000c0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
  | 2, 6 => 0xcc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0c0c0ffffffffc0c0c0c0ffffffff
  | 2, 7 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc88cc88cc88cc33cc33cc33cc33cc33cc33cc33cc33cc00ffffcc00ffffcc00ffffcc00ffffcc00ff00cc00ff00cc00ff00cc00ff00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000000000000000cc00cc0000000000cc00cc0000000000
  | 2, 8 => 0xcccccccc000000000000000000000000cccccc00cccccc00cccccc00cccccc00ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc8888cccc3333cccc3333cccc3333cccc3333cccc0000cccc0000cccc0000cccc0000cccc0000cccc00000000000000000000cccc000000000000cccc000000000000
  | 2, 9 => 0xcccccccccccccccc0000000000000000cccccccccccc0000cccccccccccc0000cccccccccc00cc00cccccccccc00cc00ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc88888888cccccccc88888888cccccccc33333333cccccccc33333333cccccccc00000000ffffffff00000000cccccccc00000000cccccccc00000000
  | 2, 10 => 0xccccccccccccccccccccc0c0ccccc0c0cccccccccccccccccccc0000cccc0000ccccccccccccccccccc0ccc0ccc0ccc0cccccccccccccccccc00cc00cc00cc00ccccccccccccccccc8c8c8c8c8c8c8c8ccccccccccccccccc0c0c0c0c0c0c0c0cccccccccccccccc8888888888888888cccccccccccccccc3333333333333333
  | 2, 11 => 0xccccffffccccffff0000ffff0000ffffccccccccffffffffccccccccffffffffccccccccffffffff00000000ffffffffccccccccccccccccffffffffffffffffcccccccccccccccccfcfcfcfcfcfcfcfccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0c0c0c0cccccccccccccccccccccccc00000000
  | 2, 12 => 0xcfcfcccccfcfcccccfcfcccccfcfcccccfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcccfcccfcccfcccfcccfcccfcccfcccececececececececececececececececcffccffccffccffccffccffccffccffccffccffccffccff00ff00ff00ff00ffccff00ffccff00ffccff00ffccff00ffccccffffccccffffccccffffccccffff
  | 2, 13 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0dddddddddddddddddddddddddddddddddddddddddddddddd5555555555555555dddd5555dddd5555dddd5555dddd5555dd55dd55dd55dd55dd55dd55dd55dd55cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f
  | 2, 14 => 0xee00ee00ee00ee00ee00ee00ee00ee00ececececececececececececececececececececececececccccccccccccccccececccccececccccececccccececcccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa
  | 2, 15 => 0xeecceecceecceecceecceecceecceecceecceecceecceecccccccccccccccccceecceecccccccccceecceecccccccccceecccccceecccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaeeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaa
  | 3, 0 => 0xeeeecccceeeecccceeeecccceeeecccceeeecccceeeecccce0e0c0c0e0e0c0c0eeeecccceeeecccccccccccccccccccceeeecccccccccccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000eeee0000
  | 3, 1 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeecccccccceeeeeeeecccccccceeeeeeeecccccccccccccccccccccccceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeee00000000eeeeeeee00000000eeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaa
  | 3, 2 => 0xf000f00000000000f000f00000000000f0000000f0000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeecccceeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaeeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaaeeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0eeeeeeeeeeeeeeeecccccccccccccccc
  | 3, 3 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff00ff00ff00ff00ff000ff00f000ff00f000ff00f000ff00f000f000f000f000f0f0f0f0f0f0f0f0f000f000f000f000f000f000f000f000f000f000f000f0000000000000000000
  | 3, 4 => 0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f00000f0f000000000000000000000f0f0000000000000f0f0000000000000
  | 3, 5 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f000000000ffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000000000000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f0f000
  | 3, 6 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 3, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 3, 8 => 0xf0ff0000f0ff0000f0ff0000f0ff0000f0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000fffffffff0f0f0f0f0f0f0f0ffffffffffffffff
  | 3, 9 => 0xf5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0f0ff00fff0ff00fff0ff00fff0ff00ff
  | 3, 10 => 0xfaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaaaaaaaaafaaafaaaaaaaaaaafaaafaaaaaaaaaaafa00fa00fa00fa00fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0
  | 3, 11 => 0xfafaf0f0f0f0f0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaaaaaaaaaaaaaaafafaaaaaaaaaaaaafafaaaaaaaaaaaaafafa0000fafa0000fafa0000fafa0000faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0f0f0f0f0f0f0f0f0faf0faf0f0f0f0f0faf0faf0f0f0f0f0
  | 3, 12 => 0xfafafafafafafafaaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaf0f0f0f0f0f0f0f0f0f0f0f0fafafafaaaaaaaaafafafafaaaaaaaaafafafafa00000000fafafafa00000000fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0f0f0f0f0
  | 3, 13 => 0xfcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0fcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0fcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccfcccfcccccccccccfcccfcccccccccccfc00fc00fc00fc00fc00fc00fc00fc00fafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0
  | 3, 14 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccfcfcccccfcfcccccfcfcccccccccccccccccccccfcfcccccccccccccfcfcccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 3, 15 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcccccccccccccccccfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0fcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfc00000000fcfcfcfc00000000
  | 4, 0 => 0xff00cc00ff00cc00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff00aa00ff0000ffff0000ffff0000ffff0000ffff000000ff000000ff000000ff000000ff000000ff0000000000000000000000ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefefefefefefefefefef0f0f0f0f0f0f0f0
  | 4, 1 => 0xff00ff0055005500ff00ff0055005500ff00ff0000ff00ffff00ff0000ff00ffff00ff000000ff00ff00ff000000ff00ff00ff0000000000ffffffffffffffffff00ff0000000000ffffffff00000000ff00ff0000000000ff00ff0000000000ff00ff00000000000000000000000000ff00f000ff00f000ff00f000ff00f000
  | 4, 2 => 0xff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff000000ff000000ff00ff00ff00ff00ff000000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff00f000f000ff00ff00f000f000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff00aa00aa00
  | 4, 3 => 0xff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f000f000ff00ff00ff00ff00ff00ff00cc00cc00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00cc00cc00cc00cc00
  | 4, 4 => 0xff00ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000ffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffffff00ff00ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ff00ff00ffffffffffffffff
  | 4, 5 => 0xff33ff33ff33ff333333333333333333ff33ff3333333333ff33ff3333333333ff33ff00ff33ff00ff33ff00ff33ff00ff0fff0fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff00ff0fff00ff0fff00ff0fff00
  | 4, 6 => 0xff88ff88ff88ff88ff00ff00ff00ff00ff88ff00ff88ff00ff88ff00ff88ff00ff80ff80ff80ff80ff80ff80ff80ff80ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff555555555555555555ff55ff5555555555ff55ff5555555555ff55ff00ff55ff00ff55ff00ff55ff00ff33ff33ff33ff33ff33ff33ff33ff33
  | 4, 7 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff00ff00ffa0ff00ffa0ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff88ff88ff88
  | 4, 8 => 0xffaaffaaff00ff00ff00ff00ff00ff00ffaaffaaeeaaeeaaffaaffaaeeaaeeaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaa00000000ffaaffaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ff00ff00ffaaff00ff00ff00ffaaff00ff00ff00
  | 4, 9 => 0xffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaffaaffaaffaaffaaff00ffaaff00ffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaaeeaaeeaaeeaaeeaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffaaffaaff00ff00ffaaffaaff00ff00
  | 4, 10 => 0xffccff00ff00ff00ffccff00ff00ff00ffccccccffccccccffccccccffccccccffccccccffccccccccccccccccccccccffccccccccccccccffccccccccccccccffcc0000ffcc0000ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff00ff00ffc0ff00ffc0ff00ffc0ff00ffc0ff00
  | 4, 11 => 0xffccffccffccffcc0000000000000000ffccffccff00ff00ffccffccff00ff00ffccffccff00ff00ff00ff00ff00ff00ffccffccccccccccffccffccccccccccffccffccccccccccccccccccccccccccffccffcc00000000ffccffcc00000000ffccff00ffccff00ffccff00ffccff00ffccff00ffccff00ff00ff00ff00ff00
  | 4, 12 => 0xffeeffeeffeeffeeccccccccccccccccffeeffeeffeeffeeaaaaaaaaaaaaaaaaffeeff00ffeeff00ffeeff00ffeeff00ffccffccffccffccffccffccffccffccffccffccffccffccffccffccccccccccffccffccffccffccffccff00ffccff00ffccffccffccffccff00ff00ff00ff00ffccffccffccffcccccccccccccccccc
  | 4, 13 => 0xfff0ff00fff0ff00ff00ff00ff00ff00fff0ff00ff00ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff00000fff00000fff00000fff00000ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeff00ff00ff00ff00
  | 4, 14 => 0xfff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff00000000000000000fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff000000000fff0fff000000000fff0ff00fff0ff00fff0ff00fff0ff00
  | 4, 15 => 0xfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcf0f0f0f0f0f0f0f0fffcff00fffcff00fffcff00fffcff00fffafffafffafffafffafffafffafffafffafffafffafffaf0f0f0f0f0f0f0f0fffaff00fffaff00fffaff00fffaff00fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0
  | 5, 0 => 0xffff0000f0f00000ffff0000f0f00000ffff0000cccc0000ffff0000cccc0000ffff0000aaaa0000ffff0000aaaa0000ffff00000000ffffffff00000000ffffffff000000000000ffffffffffffffffffff000000000000ffffffff00000000ffff000000000000ffff000000000000ffff0000000000000000000000000000
  | 5, 1 => 0xffff0000ffff0000ffff000000000000ffff0000ffff0000ff000000ff000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff00000000ffff0000ffffffff0000ffff00000000000000000000ffff0000ff000000ffff0000ff000000
  | 5, 2 => 0xffff00ff00ff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffffff0000ffff00ffffff0000ffff00ffffff0000ffff0000ffffffffffffffffffff0000ffff0000ffff0000ffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000f0f00000
  | 5, 3 => 0xffff333333333333ffff333333333333ffff0f0fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f00ffff0f00ffff0f00ffff0f00ffff00ffffff00ffffff00ffffff00ffffff00ffffff00ff00ff00ff00ff00ff
  | 5, 4 => 0xffff8800ffff8800ffff8800ffff8800ffff8080ffff8080ffff8080ffff8080ffff5555ffff5555ffff5555ffff5555ffff5555ffff55555555555555555555ffff555555555555ffff555555555555ffff5500ffff5500ffff5500ffff5500ffff3333ffff3333ffff3333ffff3333ffff3333ffff33333333333333333333
  | 5, 5 => 0xffffaaaa00000000ffffaaaa00000000ffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffff0000ffff0000ffffaa00ffff0000ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff0000ffff0000ffff8888ffff8888ffff8888ffff8888ffff8888ffff8888ffff0000ffff0000
  | 5, 6 => 0xffffaaaaffffaaaaeeeeaaaaeeeeaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000ffffaaaaffff0000ffffaaaaffff0000ffffaaaaffff0000ffff0000ffff0000ffffaaaaeeeeaaaaffffaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 5, 7 => 0xffffcc00ffff0000ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffff0000ffff0000ffffc000ffffc000ffffc000ffffc000ffffaaaaffffffffffffaaaaffffffffffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaffffaaaaffffaaaaffff0000ffff0000
  | 5, 8 => 0xffffccccffff0000ffffccccffff0000ffffccccffff0000ffff0000ffff0000ffffcccceeeeccccffffcccceeeeccccffffccccccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffcccc00000000ffffcccc00000000ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffff0000ffff0000
  | 5, 9 => 0xffffccccffffccccffffccccffffccccffffccccffffccccffffccccccccccccffffccccffffccccffffcc00ffffcc00ffffccccffffccccffff0000ffff0000ffffccccffffccccf0f0c0c0f0f0c0c0ffffccccffffcccceeeecccceeeeccccffffccccffffccccccccccccccccccccffffccccffffcccc0000000000000000
  | 5, 10 => 0xfffff0f000000000fffff0f000000000fffff000fffff000fffff000fffff000fffff000fffff000ffff0000ffff0000fffff000ffff0000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffff0000ffff0000ffffeeeeffffeeeeccccccccccccccccffffeeeeffffeeeeaaaaaaaaaaaaaaaa
  | 5, 11 => 0xfffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0fffff0f0fffff0f0ffff0000ffff0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffff0f0ffff0000fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 5, 12 => 0xffffff00ffaaff00ffffff00ffaaff00ffffff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ffffff0000000000ffffff0000000000fffffcfcfffffcfcfffffcfcfffffcfcfffffcfcfffffcfcf0f0f0f0f0f0f0f0fffffafafffffafafffffafafffffafafffffafafffffafaf0f0f0f0f0f0f0f0
  | 5, 13 => 0xffffff00ffffff00ff00ff00ff00ff00ffffff00ffffff000000000000000000ffffff00ffffcc00ffffff00ffffcc00ffffff00ffff5500ffffff00ffff5500ffffff00ffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000ffffff00fff0ff00ffffff00fff0ff00ffffff00ffccff00ffffff00ffccff00
  | 5, 14 => 0xffffff00ffffff00ffffff00ff00ff00ffffff00ffffff00ffffff00cccccc00ffffff00ffffff00ffffff0000000000ffffff00ffffff00ffffcc00ffffcc00ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00fff0ff00fff0ff00ffffff00ffffff00ffccff00ffccff00ffffff00ffffff00ffaaff00ffaaff00
  | 5, 15 => 0xffffffaaffffffaaaaaaaaaaaaaaaaaaffffffaaaaaaaaaaffffffaaaaaaaaaaffffffaa00000000ffffffaa00000000ffffff0fffffff0fffffff0fffffff0fffffff00ffffffffffffff00ffffffffffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffcc00ffffff00ffffff00ffffff00ffff0000
  | 6, 0 => 0xffffffccffffffccff00ff00ff00ff00ffffffccffffffccccccccccccccccccffffffccccccccccffffffccccccccccffffffcc00000000ffffffcc00000000ffffffaaffffffaaffffffaaffffffaaffffffaaffffffaaffffff00ffffff00ffffffaaffffffaaffff0000ffff0000ffffffaaffffffaaff00ff00ff00ff00
  | 6, 1 => 0xfffffff0fffffff0fffffff0fffffff0fffffff0fffffff0f0f0f0f0f0f0f0f0fffffff0f0f0f0f0fffffff0f0f0f0f0fffffff000000000fffffff000000000ffffffccffffffccffffffccffffffccffffffccffffffccffffffccccccccccffffffccffffffccffffff00ffffff00ffffffccffffffccffff0000ffff0000
  | 6, 2 => 0xffffffff00000000ffffff0000000000ffffffff00000000ffff000000000000ffffffff00000000ff00ff0000000000ffffffff00000000f0f0f0f000000000ffffffff00000000cccccccc00000000ffffffff00000000aaaaaaaa00000000ffffffff0000000000000000ffffffffffffffff000000000000000000000000
  | 6, 3 => 0xffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00000000ffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff00000000ffffffff000000ffffffffff000000ffffffffff00000000ffffffffffffffffffffffff00000000ffffffff00000000
  | 6, 4 => 0xffffffff88888888ffffffff00000000ffffffff80808080ffffffff80808080ffffffff55555555ffffffff55555555ffffffff55555555ffffffff00000000ffffffff33333333ffffffff33333333ffffffff33333333ffffffff00000000ffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff00000000
  | 6, 5 => 0xffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffff00000000ffffffffaa00aa00ffffffffaa00aa00ffffffffaa00aa00ffffffff00000000ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff00000000ffffffffa0a00000ffffffffa0a00000ffffffff88888888ffffffff88888888
  | 6, 6 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffff00000000ffffffffc0c00000ffffffffc0c00000ffffffffc000c000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaa0000000000000000
  | 6, 7 => 0xffffffffccccccccffffffffc0c0c0c0ffffffffccccccccffffffff00000000ffffffffccccccccccccccccccccccccffffffffcccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000ffffffffcccc0000ffffffff00000000ffffffffcc00cc00ffffffffcc00cc00ffffffffcc00cc00ffffffff00000000
  | 6, 8 => 0xfffffffff0f0f0f00000000000000000fffffffff0f00000fffffffff0f00000fffffffff0f00000ffffffff00000000fffffffff000f000fffffffff000f000fffffffff000f000ffffffff00000000ffffffffeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeeeffffffff00000000ffffffffccccccccffffffffcccccccc
  | 6, 9 => 0xfffffffffafafafaffffffff00000000fffffffffafafafaf0f0f0f0f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffffc0c0c0c0fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0fffff0f0f0f0f0f0fffffffff0f0f0f0fff0fff0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 6, 10 => 0xffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff000000000000000000ffffffffff000000ffffffffff000000ffffffffff000000ffffffff00000000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffcfcfcfcffffffff00000000fffffffffcfcfcfcf0f0f0f0f0f0f0f0fffffffffafafafafffffffffafafafa
  | 6, 11 => 0xfffffffffff0fff0ffffffff00000000fffffffffff0fff0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccffffffffffccffccffffffff00000000ffffffffffaaffaaffffffffffaaffaaffffffffffaaffaaffffffff00000000ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000
  | 6, 12 => 0xffffffffffffccccffffffff00000000ffffffffffffaaaaffffffffffffaaaaffffffffffffaaaaffffffff00000000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffffff0000ffff0000ffff0000ffffffffffff00000000000000000000fffffffffff0fff0fffffffffff0fff0
  | 6, 13 => 0xffffffffffffffff0000000000ff00ffffffffffffffffff0000000000000000ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffff00000000fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0ffffffff00000000fffffffffffff0f0f0f0f0f0f0f0f0f0ffffffffffffccccffffffffffffcccc
  | 6, 14 => 0xffffffffffffffff8888888888888888ffffffffffffffff8080808080808080ffffffffffffffff5555555555555555ffffffffffffffff3333333333333333ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff00ff00ff00ff00ffffffffffffffffff0000ffff0000ffffffffffffffffffff00000000ffffffff
  | 6, 15 => 0xffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaaaa000000000000ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffaa00aa0000000000ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffffa0a00000a0a00000
  | 7, 0 => 0xffffffffffffffffcccccc00cccccc00ffffffffffffffffcccc0000cccc0000ffffffffffffffffcccc000000000000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffcc00cc0000000000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffc0c00000c0c00000ffffffffffffffffc000c000c000c000
  | 7, 1 => 0xfffffffffffffffff0f00000f0f00000fffffffffffffffff0f0000000000000fffffffffffffffff000f000f000f000fffffffffffffffff000f00000000000ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffe0e0e0e0e0e0e0e0ffffffffffffffffccccccccccccccccffffffffffffffffcccccccc00000000
  | 7, 2 => 0xffffffffffffffffff00000000000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffffafafafafafafafafffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f000000000fffffffffffffffff0f0f0a0f0f0f0a0fffffffffffffffff0f0f000f0f0f000fffffffffffffffff0f0c0c0f0f0c0c0
  | 7, 3 => 0xffffffffffffffffffff000000000000fffffffffffffffffff0fff0fff0fff0fffffffffffffffffff0fff0f0f0f0f0ffffffffffffffffffccffccffccffccffffffffffffffffffaaffaaffaaffaaffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff0000000000ffffffffffffffffff000000ff000000
  | 7, 4 => 0xffffffffffffffffffffff00f0f00000ffffffffffffffffffffff00aaaa0000ffffffffffffffffffffff0000000000fffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff0f0f0f0f0f0ffffffffffffffffffffccccffffccccffffffffffffffffffffaaaaffffaaaaffffffffffffffffffff0000ffff0000
  | 7, 5 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffff00000000fffffffffffffffffffffff0f0f0f0f0ffffffffffffffffffffffccccccccccffffffffffffffffffffffcc00000000ffffffffffffffffffffffaaaaaaaaaaffffffffffffffffffffff00ffffff00ffffffffffffffffffffff00ffff0000
  | 7, 6 => 0xffffffffffffffffffffffffffff0000ffffffffffffffffffffffffff00ff00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffccccccccffffffffffffffffffffffffc0c0c0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe97036fd874
  | 5, 0, 0 => 0xe96faa75bf569146dbb18a461e5490a6e976ebe9bf61d146eb7a8e96fa569146e436ec62fa5690a6ec3a0be9bf569146e9fa5be9bf569146e97a0e52fa569146003a5be9a6569145e436ec62fa549146e9ba5be9bf569146ec36ebeacf6fd1460036ec0ee46fd8750036ec62fa619145e976ebe9a6569146ea3a5e52fa569146
  | 5, 0, 1 => 0xebb8fbe95a4b5146003a5be9bf61d145eb7a5e82fa569146ebb6ec0efa6fd876e978fbe9bf569146003a5c0dbf568f9500377c6291879915e436ebeae4569146
  | 6, 0, 0 => 0x3a0d8efa6fd5a451800e96faa455a4508d6003a5879bf56914139800e96916fd5a4507460036ec62918795242d800e7f64b121e6fd146dbb18bea9d6fd5a451c00dff18ae21e7a15a600394e2718a4661451ba5bea916fd5a4502870036ec62faae9bf61d800ebb9aa464e6fd5a6003a5bea916fd142c1baedbafa6fda656914700318a45bf569141d5800e96916fd5a4502d6
  | 6, 0, 1 => 0xebb91bea916fd5a451f6ec62faa51bf569147003aedbafa6fd87451800dba84879bf569146e436ec62faa455a451c00dbb18beacf6fd886e436ec62fa6995a451c00e5389c62918798f6ea76ebd6916fd5a451faee82fa6fd5a450cd7003a5e52faa455a451ba5dbb0dbea9156914700318a461e6fd5a421800e8363bbdbf569146dbb18c0efab3dbf655c00dbb18be9a2549146
  | 6, 0, 2 => 0x3a5c0e916fd5a451baedbafaa46636fd147ebba5bea916fd5a451c00dbb186fd5a3e82d60036ec629087952451800dbb18bb1bf56914600376c6291879bf655800ebba0be9bf568cd6e836ebeaf56fd5a451c00dbb18a9a1e6fd956003a5e82fa6fd5a451800e436ec62fa569146003a0db2fa6fd5a451800dbb18beaa96fd9560036ea460e6fd5a451800a461e6fd5a450026
  | 6, 0, 3 => 0xebb99bea916fd5a451faee82fa991bf569147003aee6a9198dbf451ba5dbafebea916fd5a7e976ebeacf6fd5a451c00dbb18a461e6fce26003a5beaeb6fd5a451baedbafaa45a95691470036ec62fab2d5a451800e0b18b321e6fd1460036ec62fa69995451800dba916fd5a450776003aedf6fa6fd5a451800dbb18b3e596fd836003aee6a91981bf451ba5dbafa6fd5a450f97
  | 6, 0, 4 => 0x36ec62916fd5a3d1800dbb18a459c569146003aee26cc879bf451800dbb18bea8d549146003a5a461e6fd5a451800c62918795242c1060036ec62fa6fd87451800dbb18beacf5bd14600318a2a1e6fd5a451800dbb18a461e42cb260036ec62ba909bf61d800dbb18beacf6fd8360036ea461e6fd142d5800dbb18be9a6568cd6ebba0beacf6fd5a451faeea794bea91569147
  | 6, 0, 5 => 0x318a461e6fd5a33dba0e536ebeae4569147003a0e5318b261e451800dbafab91a6569146e976ec16faa45bf451c00e2718b321e7f914600318879bf5691413dbaee82fa6fd5a4508d700389cfa91985bf451800dff32a464c6fd5a6e536ec62faa755a451fa5dba9193dbf569147003a0be9bf56914005800e6b58a464a6fd5a60036ec621e6fd5a3ed800c6291879b7569146
  | 6, 0, 6 => 0x3a0d8ec9879bf451800e96faa45bf568cd6003a9bd6916fd5a451800dbb18a461e644e16003a5b9a916fd5a451800e970dbea9156914600318a461e5691423dba0e0b18b3e1e6fd147003aedf6ba879bf569800dbb18a461e6fcda6ebb8fa461e5692d451c00ebb8fbe9bf569146003aee82b6879bf569bade976ebea9156914700399d66eb6fd5a451800dbb18beac56fd146
  | 6, 0, 7 => 0x3a5a461e6fd142c1800e6759a465c6fd146dbb18be9bf61d140a1c00dbb18bea4f6fd8760036ec61bf61d140b5800e66e6a45bf569146ebb6ec0efa6fd5a3e5c00e82fabd5bf569146e0b6ec62fab3dbf451c00e7f64ac61e6fd5a60036ec3705a461e451800dbb18a461e5490c6003a0c62dcb261e451800e6b58bcdbf569146ebb6ebeaeb6fd5a451c00dba91879bf569026
  | 6, 0, 8 => 0x394dbb18be987451800e96febea916fd5a6003a5beacf6fd5a451800e96918795a4508d6ebb6ebeaa96fd5a451c00dbb18be9874508d600379c62b8879bf569800e7f64b99bf569146003aedee9193dbf569800dbafa6995a45028600318a461e6fd142cd800dba91879af569146003a5be9bf569143e5800c62fa6fd87450106eaf6ebea916fd5a451c00ebafa6fd5a450036
  | 6, 0, 9 => 0xe96faa45bf56914235c00a461e6fd5a4502b60036ecfe918795a42d800dbb18a45bf4f51460036ec62fab29bf451baedbafaa45bf6215a7ea3a5dbafa6fd5a451c00ebb6ebe5bf5691460036ec629187986451ba5bea916fd955691470036ec62916fd142e5baedbaf9a45bf5691470036ec621e6915a451ba0dbb37be9bf569147003a5e52918795a451baedbafaa465c6fd147
  | 6, 0, 10 => 0x3a5a464f6fd5a451800dbb18a461e549136003aed8afa6fd5a451ba5dbafaa45bf569147003aedbafa6995a451800e5377c62918799560036e879bf56914145baae96faa45bf569147ebb6ebea916995a451c00ebb84a46646fd146e8382c62fa6fd5a451c00e537dc62fa5691460039ae5318a4660451800dba918795a4509360036ea461e6fd4a451baee82cf879bf4b5147
  | 6, 0, 11 => 0xebb6ec2afaa45bf451faee8389be9bf5691470037fc6291879e8641b94ddf18bea915691470039ad6291981bf451800ebba0be9bf569146ebba9beacf6fd5a451f90dbb18be9bf569147003a5bae1e6fd5a451800e537fc629187990600382c6291985bf451800e9705bea916fd1460036ec62918795342dbaedbafab3dbf4b51470036ec62918795a3b5800dbb18be9bd569146
  | 6, 0, 12 => 0x36ec62f96fd5a451800dba91879bf568d26ebb6fa461e6fd5a451c00dbb18bea915490b6e0b6ec62fa6895a451faee1efaa45bf56914700382c6291879bf63d800dbb18be9bf4509d6003a5d92fa6fd5a451800dbb18be9bf5d1146df76ebeae46fd5a451c00e5389c62cc879146003aee82ef6fd5a451800eb7a5bea9156914600378c62fa6fd5a451800dbb18a461e548ce6
  | 6, 0, 13 => 0xebb8dbea916fd5a451c00dbb18be9a6569146ec36eb3e91879bf451c00eba919a1bf5691460036ec621e56914259800dbb18be95a450956003aee2691985bf451800ebb98be9bf5691460036ec62ec6fd5a335baeea6f5a45bf569147dbafab929d6fd5a451c00dbb18a461e568d86003aee1acf879bf451800e96fa6fd5a4504e6003aedfeb8879bf569800dbb37beacf6fd146
  | 6, 0, 14 => 0x389c6291879fe63d800dbb18b06646fd7b60036ec0ee46fd5a3e5bace96faa45bf5691470036ecfe918795242dbaee6b94bea9156914700394df718aea1e569b90dbb18a461e5491470036ec62056fd5a451800dbb18879bf568d4600389c6291985fe451800e8394c62b68795a6002faa45bf56914009ba5dbafa6fda25691470036ec62918795942dbaee82fa6fd5a4b5147
  | 6, 0, 15 => 0xebba0be9bf569140a1fa5e536ebea91569147003aee82fa6fd142c1b7ddbb18c0efa6fd5a7003aee81bf569140b5800e8363ada1e6fd5a6ebb6ec16faa45bf451c00ebba0bddbf569146003a5a461e6fd5a335b92dbb18bea91569147ebba0d02fa6fd5a451c00dbb18be9bf61ccd60036ec62fa6fd94451baedbafaa45bf5ed5a7003a5c36918795a451800dbb18be9bf569106
  | 6, 1, 0 => 0x3aee8394be95a451800e96faa45bf569146e97a0dbafa6fd5a451f90dbb18a461e5690a7e536ec62faaa55a451c00ebb9aa464a6fd5a6e3f6ec62fa5692d451c00ebba0be95a4508d6003a0bd61e6fd5a451b8fdbafab91bf569147ec3a0a461e6fd5a451faedbafa6895a4b5147003aee82b9879bf569800e8318b72b68795a60036ea461e5490b0a1800ea3a5be9bf569146
  | 6, 1, 1 => 0x36ec61a6569140b5ba5dbb03a45bf569147ebb6ebeabe6fd5a451c00e273eb321e6fd14600318a461e6fd50451baedbafabe1bf5691470036ecde918795a42dbb0dbafaa45bf5691470036ebeae46fd87451800dbb18be9b55691460036ec629187934451800dbb18a45bf568d660036ec621e5490b139800c6291859bf5691460036ec62915490b1d1800dbb18a461e450bc6
  | 6, 1, 2 => 0x3aedba918795242dbaedbafaa75bf569147ebb6ebeac16fd5a451c00ebb9abe1bf5691460036ec621e6fd43451ba5dbafabadbf56914700394e1318a4664451baee830bbe9bf5691470039abd6916fd5a451800e7eeb879bf56914600318be9a656914041bb1ebba0be9bf5691470036ec62fa6fd7c451800e96fea461e6fd5a6dbb18be9a6569140a1c00dbb18be9a6450b06
  | 6, 1, 3 => 0x36ec621e6fd142dd800dbb18be96e5691460036ec62fa6fd5a3e9800c4691879bf569146eaba5a461e6fd5a451c00dbb18be9f44b5146003aee6af36fd5a451800ebba0b261e6fd146e836ec62fa6fd88569c00dbb18be9bf654fc6ebb6ebeaa56fd5a451c00e6b18a46769811460039fd92fa6fd5a451800ebad2879bf5691460036ec61bf569141ed800dff32ae21e6fd5a6
  | 6, 1, 4 => 0x394dff18ae21e569800de718a461e6fd9060036ec62fa61d6e451800ebb7fa464c6fd5a600399d6691915bf569800dbb18a455a4509860036ec3705bea91451800dbafa6fd87450286003a5c1691879bf451800e96fa6fda2569146ebb6ebea916a95a451fa0e5389c62fa569147ebb6ebda916fd5a451c00dbb29be9bf569146003a5bea046fd5a451800ebba0b3a1e6fd146
  | 6, 1, 5 => 0xdbb18c0efa6fd876003ade96918795a451800e5386c62cf879146
  | 7, 0, 0 => 0x318a461e7a15a4501070036ec62918795a450a670039fa461e829bf5691470036ec62916fd9b5691470036ec6307a45bf5691470036ed2b18a461e56914700394dbb33a461e56900700394dbb18a461e5491470036ec62cf879a65091470036ec62c9a461e6fccd70036ecdecfa461e6fd1470036ea461e82dbf5691470036ec62fabcdbf569147dbb18bea9193dbf6555a8dbb18c0e91879bf6555a80036ec6299a45bf569147
  | 7, 0, 1 => 0x36ec3291879bf5691470036ec62919561e6fd1470036ec62bf879bf5691470036ec62faa75bf569147003aee8318be9bf5691470036ec62916fd5a3344870036ec62fab05bf5691470036eb321e6fd5a450287003aedbafaa45bf5691470036ecca91931bf569147003a0e5318a261e5691470036ec62918795a334077003aec4291879bf5691470036ec629197245879bf70036ed9e91879bf5691470036ec62918d1bf568c47
  | 7, 0, 2 => 0x3aee6291879bf569147003aedb9bf569141d04e70036ec62fa6fd5a450aa70036ea461e6fccd2c02870036ea46796655a4502870036ed0291879bf450b670036ec6291879c95691470036eb1291879bf4502870036ed0291879bf5211470036ec62918795a48d14700000dbb18a461e5490b60036ec6291875bf5691470036ed2318bea9156914700394dbb18beacf569147ebb89dbafaa45bf5691480036ea461e6fd5a450ad7
  | 7, 0, 3 => 0xe676ec62faa45bf5691480036ec62918795a4509570036ec6291879654508d7003aedbaefa45bf56914700394dbb18a461e5691370036ec6291879bf6215a70036ec62fab66915691470036ec6291879ff4b5147003a3dbb18a461e5691470036ec6291879bf450c170036ec629187dbf569147e836ec62fa991bf5691480036ec62919cd5a4507470036ec62918ad5a4508670039fc62b1a461e6fd5a7003aedba91879bf60d5a7
  | 7, 0, 4 => 0x36ec6291879c45691470036ec62faa95bf5691470036ed92e6a05bf569147ea794dbb18bea915691480036ec6291879bf450af70036ec62fa879bf61d1470036ec62be879a25691470036ebea046fd5a4502870036ecfa91879bf5691470036ea461e6fd7b568287003aea461e6fd5a4504d700291879bf568cd0a010700394c6291879b6568cd70036ec62738795a4504e700399c629193dbf5691470036ea461e6fd5a42c287
  | 7, 0, 5 => 0x36ea461e568cd2342870036ea464a879bf568287003a0dbafab91bf5691470036ec62faa45e9568e770036ec6291879bf64d5a7e836ec62fab3dbf569148003aedba918796f5691470037fdbb18a461e6fd9070036ec62b8879bf6411470036ec62cf965bf5091470036ec62a2879bf568cd70036ec62b8879bf568cd70036ec62f39da1e5691470036ec62cf879bf508cd70036ec9a91879bf569147dbb18b061e6fd5a450748
  | 7, 0, 6 => 0x36ec6309b31bf5691470036ecde91879ff4b514700291a0a1e6fd5a450107003aedc291879bf5691470036ec6291879bf5683d7003aedba919da1e5691470036ed8e91879bf450b07003aedee91879bf569147003a0c62b5879bf5691470036ebe9bf6895a45028700318a461e6fd953841070039de6718a461e5691470036ec629187952450e77003aed1e91879bf5691470036ec6291879a65691470036e6fd5a4504e120287
  | 7, 0, 7 => 0x399c62eb879bf5691470036ec62dca461e450b07ebb6ebeae4a45bf5691480036ec6291879bf55d14700363a461e6fd5a4501070036ec6291931bf450b07ddf6ec62faa45bf5691480036ec6291879953848d70036ec62cc6fd5a4507470036ec62faa45fe5691470036ec62919121e6fd5a7003aed5a91879bf56914700374c6291879bf450ae7ebba0a461e6fd5a4b51480036ea461e6fd5a4501570036ed6291879bf450b07
  | 7, 0, 8 => 0x36ec62b6a461e6fcb07003aed8691879bf569147ebb94dbafaa461e569148dff6eb9291879bf5691480036ec62916fccd2c0747ebba9dba91879bf569148e536ec62faa455a4508d80036ec62919c1bf450b070036ec6291879bf6055a70036ec62c4a45bf45074700318a461e6fd5a4505270039fc62e6a45bf56914700358a461e6fd5a45010700370dbafaa45bf569147003aee6a91879bf450b070036ec6306a461e6fd147
  | 7, 0, 9 => 0x36ec61bf5691c4507470036ec6291879bf56866700389dbb18b321e6fd1470036ed8e918795a4508d70036ec6291879bf4504370036ec0ee4a45bf5691470036ec621e6fccd2c04e70036ec6291879bf5c95a70036ec62796655a4504e700318b72918795a45010700394dba918795a3342870036ec6291879cf568cd700318a464c6fd5a4501070036ec630da461e5691470036ec62fab26916fd1470036ec62c4879bf4504e7
  | 7, 0, 10 => 0x36ec6291879bf568cd700394dbb18a461e568ce70036ec621e6fd5a42c4e70036ec621e6fd5a3a84e700318ada91879bf5681070036ec62916fd7b56874700318a45bf568cd1d01070036ec62917295a4506b70036ec62faa455a4500770036ed62918795a4508d70036ec62918795a450477003aee3691879bf569147dff75c6291879bf56914800318a46706fd5a4501070036ec62916fd5a42c7470036ec6291879bf568a47
  | 7, 0, 11 => 0x3a0d8e89879bf5691470036ec62fa8f1bf5691470036ec62eb879bf450b070036ec62efb26916fd1470036ec621e6fd7b5684e7dbb64c6296879bf5691480036ec62919315a4508d70036ea461e6fd5a45001700318879bf568cd1381070036ec62fa6fd5a4507c700394dbb18a461e5691570039ac62916fd5a450767003afdba91879bf5691270036ec6291965bf5691470036ec6291879bf6411470037fc62b8879bf569077
  | 7, 0, 12 => 0x36ec62faa45aa5691470036ec6291879bf6151470036ec5efaa45bf5691470036ec6291879bf59d1470036ec6291568cd234747003aedba919ce1e5691470036ec6291929bf5687470036ed669186dbf5691470036ec62919c15a4508d70036ec62916fd625691470036ebea916fd142c028700394c62dba461e569147dbb18bae1e6fd5a45028800394dbb18a461e654e170036ea45bf569140b4287003aee6a918795a4508d7
  | 7, 0, 13 => 0x2faa45bf569140a010700394c62faa45b65691470036ec61bf569191384870036ec62fab3dbf5191470036ec6291879bf4506a70036ec62918795a4506c7003a0c62dca261e56914700318a461e568cd0400c70036ec621e568cd2344e70036ea46426fd5a4502870036ec624a879bf5684e700318bae1e6fd5a450107ebb6ea461e6fd5a4508e80036ed660a6fd5a4504e70036ec6291879d66fd5a70036ec62b6a461e5688d7
  | 7, 0, 14 => 0x394dbb18bea915690b70036ec62d1a461e6fd1470036ec62faae1bf5691470036ed9281879bf450b070036ea45bf569141d02870036ec62fab3dbf5091470036ebeaebb91bf569147dbb18a461e6fd5a450948ebb6ebea916fd5a4b5148003a0c62b6a261e6fd5a700394dbb58a461e5691470036ec62918a15a4508d70036ec62919e61256914700394c62918795a45090700394dbb63a461e5691470039ac62919da14569147
  | 7, 0, 15 => 0x36ec62916fd5a4505e700394dbb18a4670569147ebba0dbafa879bf5691480036ec62156fd5a4504e700397c6291879bf5691470036ec62fa9a9bf5691470036ec6291941bf569147e836ec62fa6fd5a4508d80036ec62916fd5a3e8747003aee6b94a461e5691470036ebea91569142342870036e879bf5691413828700394dbb18a464c5691470036ec62918795a4505570036ecde91879bf568cd70036ec62eb8795a4508d7
  | 7, 1, 0 => 0x36ea461e569140a00c7003aedbacc879bf5691470036ec62ba879bf6015a70036ec6291879bf5551470036ed93186fd5a4502d700394dbb188795a3344e70037fc6291879bf569077ebb6ea461e6fd5a450b180036ec7691879bf56914700394dbb18ada918795a7ebb6ebeaf5a45bf5691480036ec6291879bf56910700394dbb18a455a33474700394c6291879e656914700364a061e6fd5a4501070036ec62cf879bf60d427
  | 7, 1, 1 => 0x36ec6291935bf569147003aedba91879bf334b070036ec6291931e8569147003aedba919e5995691470036ec6291879ff450be7003aedbac4a461e6fd1470036ec62918795a4503470036ed92818795a4508d70036ec62918ce1e6fd5a70036ec62ba879bf3e4b07dbb64c62fa6fd5a450288ebba0d0291879bf5691480036ec6291879bf61ccd70036ed9318be9bf450b070036ec6291879bf6511470036ec62918ba1e6fd147
  | 7, 1, 2 => 0x2916fd5a450740400f70036ea5a1e6fd5a450257003aedba91879bf5690b70036ec62fa6fd142c04e7e7f18a461e6fd5a4502880038cc6291879bf56914700394dbafaa455a45028700318aea1e6fd5a3e41070036ec61bf569141382d70039fc6291879bf450b0700318a461e6b55a4501070036ec62fa6fda656914700364c62fa6fd5a45010700394dbb18bae1e5691470036ec6308879bf5691470036ec6291879bf5690e7
  | 7, 1, 3 => 0x318a461e450b02341070036ec62426fd5a4504e70036ec6303a45bf568fe7ebb6ebea9193dbf5691480036ea461e6fd5a4500f70036ec62c1879bf5ed5a7ebb6ec0e91879bf5691480036ec621e6fd42450367003aedbafa811bf5691470036ec62918c1bf450a77003aedba91879bf5ed5a70036ec62d9b1291879147003aea461e6fd5a3341070036ec62919b21e5691470036ec62df879a2568cd70036ec62f392a1e6fd5a7
  | 7, 1, 4 => 0xebb6ea461e6fd5a450008003aedba9192a1e6fd5a70036ec62916fd5a3ac7470036ec62919821e6fccd7ebba0a461e6fd5a450288e536ec62faa455a450e18e276ec62faa45bf5691480036ec62ba8795a3e48d70036ec6291879f656914700318be9bf56914138107003aee8291879bf450b070036ed9318be95a4508d70036ec62faa45bf5691470036ed0291879bf5311470021e6fd5a4504e0400f7dbb64c62fa6fd5a450128
  | 7, 1, 5 => 0x36ec6291991bf4e8cd70036ec62faa1dbf5691470036ec62916655a450547002918795a4501003c0c70039fc62918795a4508d70036ec629d8795a450887003aedbafa6fda256914700399c62919721e6fd147ebb6ea5a91879bf5691480036ebce1e6fd5a4502870036ec6291879bf60d5a70036ec61bf569141d04e70036ecfa91985bf56914700394dbb64a061e569147003aedb9bf56914138487003aedba918795a3348d7
  | 7, 1, 6 => 0x36ed36918795a450947003b3dba9186dbf5691470036ec62918b5bf569147003a0dbb18ada1e6fd5a70036ec630fa45a85691470036eb9291879bf5691470036ec621e6fd5a4644e70036ec629196e1e6fd1470036ed7b18a461e5691470036ec62916fd5a4751470036ec62cc879bf4b51470036ec62faa46456fd5a700318bea91569140400c70036ec62fa569142344e70036ec62efa45bf569147ebb6ea461e6895a4b5148
  | 7, 1, 7 => 0x36ecdefaa45bf56914700394dbb64c62fa5691470036ec6291879bf5e15a70036ec8e91879bf450ac70036ea5691879bf5691470036ec62918795a4848d7e3f6ec62918795a4b514800394c6291879142c01070036ec62276fd5a450487003aee82918795a4508d70036eb061e6fd5a4502870038fdbb18be9bf5691470036ec6291569141d00c70036ec62cc879fe5691470036ec6291879bf6111470036ec6291879bf3b0b07
  | 7, 1, 8 => 0xdbb18a465c879bf4502880036ecb291879bf569147003aee536ea461e568cd700291879bf56949450107003aedbaf7a45bf569147e536ec62a9a461e5691480036ec6291879bf5a95a700394dbb18a461e568cc7003aee1a91879bf56914700394dbb18aea1e568f97ebb6ed02faa45bf5691480037ddbb18aea1e6fd5a70036ec62918c5bf5691470036ec621e569141380c70036ed22918795a4502870036ec62918796f569147
  | 7, 1, 9 => 0x36ec61c76fd5a4507470036ec62e2a461e5691470036ec62919da1e5691470036ec6291879ee5691470036ec62996fd5a4506e70036ec62fea461e6fd5a70039fe5318a461e5691470036ec6291879f55691470036ed8edca461e5691470036ec62ba879bf5690f70036ec6299a45bf450b0700394dbb18a461e450b270036eb66918795a4502870036ebe9bf569140a0257003a0dbafa6fd5a4502870036ea461e6fd5a450267
  | 7, 1, 10 => 0x36ec62e6a45bf568cd70036ec62f2a45bf5691470036ec6e1e6fd5a4504e70036ed8eb6a461e6fd5a70036ec62918e5bf5691470036ec62c1991bf5691470036ec1291879bf5691470036ea464f6fd5a3c82870036ec62faa45bf61d1470036ec62918795a45035700318a465c879bf45010700389cfa91879bf53d1470036ec629199a1e6fd5a700394dbb18be95a4504e7003aee6a9193dbf569147ebb9adbafaa45bf569148
  | 7, 1, 11 => 0x36ec62b3879bf569147ebb6ebea916fd5a4502880039ac629192a146fd5a70036ea461e7a55a39c28700394c6291879524501070036ec621e6fd5a450707003aedbafaa45bf450b07003aee8394a461e569147dbb37a461e6fd5a450748003aedba916fd5a4502d70036ec6291879bf5b4bf70029187a0b6fd5a450107003aec4291879bf450b0700318a461e6d95a45007700318a66916fd5a4501070036ec9691879bf568c97
  | 7, 1, 12 => 0x3aec5a91879bf5691470036ec62fab7da25691470036ec62fa6fd142c0aa70036ec62a5879bf568c770036ec6299a455a4508d7dbb18a461e6fd5a450d18ebb6ea461e6fd5a450148003aedba91909bf5691470036ec62918795a5490b70036ecfa91879bf63d5a70036ec62918795a42c0770036ec62dcada918795a70036ec62916fd324507470036ec6291985bf568cd70036ec62f36fd5a4507470036ec62919721e4508d7
  | 7, 1, 13 => 0x36ea461e7f95a450287003aedba916fd5a4507470036ec629193e176fd5a7ebb6ebe291879bf56914800340a461e6fd484501070036ec6291879f36fd1470036ed3691879ac568cd700000dbb18be9bf61d1460036ea461e6fd5a4501770036ec62c0879bf569147e536ec62918795a450298003aedbab9a461e6fd5a70036ec62916fd5a4506470036ec62eb93dbf5691470036ec6291879b5569147003aebea916fd5a450107
  | 7, 1, 14 => 0x3aedbafaa455a4508d7003aedba1e6fd5a4504e70036ebd691879bf5691470036ec62916fd5a3c85f70036ed2318a455a4507470036ec62faac6916fd5a70036ec62faa46606fd1470036ec62919e6195691470036ecca91879bf6411470036ecfa91879bf450b07003aec42918795a4508d70036ecca91879bf568cd700000e9691879bf5691460039aa46146fd5a4502870036ec62c16fd5a4507470036ec62d5879bf569147
  | 7, 1, 15 => 0x33ea461e6fd5a45010700318a4683879bf569147dbb18a461e6fd5a4508e80036eb2691879bf45028700373dbb18a461e568cd70036ed0291879484508d70036ec6291879bf4d5147dbb18aee91879bf56914800394c6291879b65690b70036ec62916fd5a4505970036ed23188795a4504e7ebb6eafa91879bf5691480036ec62faa755a4508d70036ec62919ce1e56914700318a461e7fd2d45010700318a461f6fd5a450107
  | 7, 2, 0 => 0x3aedba90879bf5691470036ec62d98795a4504e70036ea461e569140a0077003aedba918795a4500c70036ec62916fd5a45049700394dbb18a6691569147dbb18a461e6995a450288003b0dba91879bf5691470036ec62916fd5a4505b70036ec6291879a6450b070036ec62fa6fd605691470036ec6291879eb6fd1470036ec62d9a455a4507470036ea461e6fd5a45d1470036ec629192e1e6fd5a700394dbb18a465c879147
  | 7, 2, 1 => 0x36ecfe91879bf5691470036ecfa918795a4508d70036ec630ea461e56914700318a461e6995a4501070036ec62918795a4b91470036ec62919ce458795a7ec7aee8291879bf5691480036ec62918795a450577dbb18a461e6fd5a4505680036ea45bf56914120287dff6ec62faa464f6fd5a8003aedbaf8879bf5691470036ec6291879bf5f1147dff6ec6303a461e6fd5a800389c6291879bf53ccd70036ec620d6fd5a4504e7
  | 7, 2, 2 => 0x394dbb40a461e5211470036ec6291879bf5b15a70036ec62fab3dbf655147ebb6ea4a91879bf56914800394dbb18a461d5691470036ec621e7a55a39c4e7e276ec630bbea916fd148003a5c62faa45bf569147003aee536ebea915691470036ec62917a55a39c747003aed5e91879bf569147003aee5310a461e5691470036ec62fa76dbf569147dbb18bea916fd6956914800399c6291879bf568cd70036ec624f6fd5a3c84e7
  | 7, 2, 3 => 0x36eb3e1e6fd424502870036ec62c4a461e6fd1470036ecd291879bf5691470036ed3718a461e5491470036ea461e5692f4502870036ec62917f95a450747ebb6ea7691879bf569148ebb6eb0691879bf5691480037fcca91879bf5690770036ec62919da608791470036ec62faa21bf5691470036ec62fa6fd5a4500370036ec62cc879bf56914700394a461e6d95a4502870036ecce91879bf5691270036ec62918799a569147
  | 7, 2, 4 => 0x394dbb3ea461e569147003aedbaf3879bf5691470036ec629187a005691470039ac62146fd5a4504e70036ec62cfa1a1e6fd14700370dba916fd5a4507470036ec6291965bf450b070036ec621e7f95a4504e70036ea461e6b15a450167003a5b9291879bf5691470036ec6291879bf334b070036ec62919e5995691470036ec6291879bf56922700394dba918795a42c2870036ec7f18a461e5691470036eae21e6fd5a450287
  | 7, 2, 5 => 0x318a461e6fd5a3341070036ea46216fd5a4502870036ec62fa6fd5a4504570036ec6291879bf5690b70036ec6291879bf568ea70036ec62919521e6fd1470036ec62fa6fd5a3e4cd70036ec62c9a45bf4507470036ec621e6fd5a47114700370dba1e6fd5a4504e70036ed2e91879bf568cd70036ed3b18a461e5691470036ec62fab3da65691470037bdbb18a464f6fd5a700394dbb18a461e450af70036ea461e6fd142c0017
  | 7, 2, 6 => 0x39fd9291879bf5691470036ed36faa45ac5691470036ec6291569141d00770036ec629183dbf5691470036ec621e6fd5a4502e700291879bf569140400170036ec7a916fd5a4507170036eb9ae4a45bf5691470036ec62c9879bf4504e70036ec62fa811bf56914700318a46596fd5a4501070036ec36fab92915691470036ec6291879bf5ed5a700318a461e6fd904501070036ece291879bf5691470036ed928f879bf569147
  | 7, 2, 7 => 0x36ec6291995bf5691470036ed6691829bf5691470036ebeae4a45bf568cd700394e1318a461e569147003aedba91879bf5651470036ec621e569141380770036ec6291879bf654fc7003aedbb48a461e5691470036eccafaa45bf569147dbb18a461e6fd5a4505880036ec62faa45a9569147003b2dbb18a461e5491470036ec6291975bf569147003aecc291879bf569147003aedbac1879bf569147ebb6ea9691879bf569148
  | 7, 2, 8 => 0x36ec6305a461e6fd1470036ec62fa6fda256914700399a4681879bf5691470036ea45bf450b01d02870036ec62916fd5a4644870036ea461e56914234017dbb18a5a91879bf5691480036ec62918795a4508970036ec62919655a4508d700380c6291879bf5691470036ec6291879904508d70036ea461e70d5a4502270036ec61bf569141384870036ec62918795a3348d7ec7aedbafaa45bf5691480036ec629192a1e6fd5a7
  | 7, 2, 9 => 0xebb6ec2efaa45bf5691480036ec6291879dd6fd5a70036ec6291879674508d70036e879bf450b01382870036ec62c3a461e6fd14700394dbb18a461e55d1470036ec6291879bf3849a70036ec62ed879bf569147003aedbad9a461e5691470036ec62ac879bf569147003aee836ebe9bf5691470036ec6291879bf548cd70036ec6291879f44b514700373dbb18bea915691470036ec6291879bf6095a70036ec6298a45bf569147
  | 7, 2, 10 => 0x36ec62fab3dbf568cd700318a46206fd5a4500d70036ea461e6fd5a4502870036ec6291879bf654dc7ebb6ebea9186dbf5691480036ed66919160a6fd5a700389c62faa45bf53d14700385c6291879bf569147003aedba9193dbf568f27002916fd5a450740a010700394c62916d95a4507470036ec6291879bf54d1470036ec62df8795a450977003a0c6289879bf568cd70036ec62faa2dbf5691470036ec6291879bf450397
  | 7, 2, 11 => 0x36ea455a4508d1d0287003a0c62ee879bf5691470036ec62f7a45bf569147003aedba91879e9568e770036ec6291879bf568fa7dbb37aea91879bf56914800394dbb18a455a42c74700370a461e6fd5a45027700399c62faa45bf5691470036ec62b86fd5a4507470036ec62cf6fd424507470036ec62916fd5a450a870037fc6291879bf41cb070036ec6291855bf5691470021e6fd5a4504e0a010700394c621e6d95a4504e7
  | 7, 2, 12 => 0x39ad6291879bf5691470036ea4645879bf568287002918795a450280400c70036e8795a4508d1382870036ec62b8879bf568e770036ec62faa45bf63d5a70036ec62918796e56914700394dba918795a4500170036ed3691879be56914700394dbb18a46595691470036ec629ca461e56914700394dbb18a461e64114700394dbb18a461e568cd700394dbb188795a42c4e70039fd9281879bf5691470039ac62f3851bf569147
  | 7, 2, 13 => 0xe8394e2718a461e5691480036ed7291879bf5691470036ec6291879ff549147dbb18bea916fd5a450288e6718a461e6fd5a4507480036ec62919f5bf5691470036ec62faa45bf450b070036eca691879bf5691470036ec62916fd5a450c670037fc62918795a41c8d70036ec62916fd5a4502d70036ea461e6fd142c00f70036ea461e6fd5a4001d7003aee6a91851bf569147003aedba91879fe5691470036ec62919fa1e569147
  | 7, 2, 14 => 0x318bea916fd5a4501070036ec61bf450b01d04e70036ec62916fd5a45060700394dba91569141d0287e536ec62918795a45094800291879bf569140400f7dbb18a461e6fd5a4501480036ec6291909bf5691470036ec630ba45bf519147003b2dba91879be5691470036ec6291879e86411470036ed2efaa45bf569147003aedbac9a461e6fd1470036ec6291879e8568cd70036ec62eb9721e6fd1470036ec62c4ac691879bf7
  | 7, 2, 15 => 0x36ec6291879d0569147003aeea691879bf569147003aedba916fd5a4504870036ec629a879bf569147e836ec62cf879bf4b5148e976ebea91879bf569148003aea45bf569141d0737003aee6a9186dbf5691470036ec62efa45bf450b0700394dba1e56914138287003aedba918795a4500770036ec6309a45bf569147dbb18b3e918792d450e780036ec62b9a461e6fd5a7ebb6ea461e6fd5a450b680036ec6291879bf60cb07
  | 7, 3, 0 => 0x36ec62918795a450187003aee828f879bf56914700318a461e6fd83568107dbae4a461e6fd5a4502880036ea461e569142340f7003186fd5a450741381070036ec62918795a4508570036ec6291879bf568eb700384dbb18a46646fd1470038adbb18a461e5691470036ec62918b5bf450b070036ea46226fd5a4502870036ec62916fd5a4507470036eb9291879bf450b070036ec62918d5bf5691470036ea461e6fd87450287
  | 7, 3, 1 => 0x36ec62918796f450b070036ec6291879e95690b70036ed1b18be9bf5691470036ec6291879bf5691970036ebeae46fd5a450f9700394dbb18a461e5551470036ec621e6fd5a4691470036ea061e6fd5a4501270036ec6291879e456914700318bbe916fd5a4501070036ec6291991bf5ed3a700394dff18a461e5690770036ec62faa455a4508d70036ec621e6fd5a4504e7dbb18bea916fd5a4501280036ebf6faa45bf569147
  | 7, 3, 2 => 0x318a455a450740400c70036ec615a4508d1d04e70036ec629195dbf5691470036ec62d0a461e6fd5a70036ec6291879bf6311470036ec6291879875b914700319a461e6fd5a4500f70036ec629193e1e5bd5a7003aedba9193a1e6fd5a700394c62918795a4500c70036ec62919824a879bf70036ec62916fd5a47c6570036eccefaa45bf569007e136ec62faa45bf5691480036ec62faa45bf549147002e4a461e6fd5a450107
  | 7, 3, 3 => 0x3188795a4504e0400c700318a461e5bd5a450107ebb6ebea916fd995691480036ec62916fd5a4791470036ec6291879bf5692070036ec62efa455a4508d70036ec6290879bf5691470036ec62918795a4500c700394dbb18a461e5690e70038ec6291879bf569147003a0c62faa25bf569147003aee5291879b65691470036ec6291915bf5687470036eb7e1e6895a4502870036ec6291879835688d70036ec6291879fe4b5147
  | 7, 3, 4 => 0x36eac691879bf5682870036ea4660879bf450287dbafab92916fd5a4507480036ecde916fd5a4507470036ec62e6b12916fd147003aedbacea461e6fd1470036ec62fa6fd5a450127003aee536ea461e5690b7003aedbab8879bf569147003aedbacf879bf5091470036eb92918795a4508d700318a46146fd5a4500570036ec62919da1e450b070036ec62f8879bf5691470036ec6245879bf5684e70036ec62fa6fd5a450fc7
  | 7, 3, 5 => 0x36ec62baa461e6fd8770039ac629197dbf56914700373c62918795a4500770036ec6291909bf61d1470036ecde1e6fd5a4504e700318a46768795a4501070036ec62918e9bf569147dbb18a461e6fd5a45091800394dbb18bea91569147003a0c62efa25bf569147ebb6ea461e6fda65691480036ec62cc985bf5691470036ed8b18be9bf5691470036ed3714a461e56914700394dba918795a4500f70037fc6291879e8569077
  | 7, 3, 6 => 0x36ebfafab92916fd5a700394dbb18a461e60d5a7003aea4620879bf56914700394dbb18569141d04e70036ebea916fd5a4503270036ebeae4b3dbf5691470036ed8e91879bf568cd70036ecbf18be9bf56914700399c62919ce1e5691470036ec6e91879bf5691470039ac62eea45bf569147e5389dbb18bea915691480036ec621e71dbf5691470036ec6291879bf4505d7dbb18bf291879bf5691480036ea46646fd3a450287
  | 7, 3, 7 => 0x36ec62fa6fd875691470036ec6291931bf6411470036ec621e6fd874504e70036ec6291931bf568cd700394dbae4a461e569147003aec5691879bf5691470036ea461e6fd5e4502170036ec62916fd3a4505a7003aee82fa879bf56914700394dbb18bbe91569147dbb18a7691879bf5691480036ec62916fd874507470036ec62fa6fd5a450e470036ec621e7195a4504570036ec62fa959bf5691470036ed6291879bf568cd7
  | 7, 3, 8 => 0x36ec62919c1bf568cd7dbb18a461e6fd5a4501980036ec62aa879bf5691470036ec62faa45e85691470036ec62fa84dbf5691470036ec62916fd634506870036ed029196a1e6fd147dbb18bea916fd635691480036ec6291879cd5691470036ec6291879bf4c91470036ec6291879d1568c27003aedba916fd142c0747003aee6a91879bf568cd70036ec62f3879bf569147003b2dbb14a461e5691470036ec62dca461e568cd7
  | 7, 3, 9 => 0x394d1f18a461e5691470036ec6afaa45bf569147003aedba91879bf5691470036ec6291945bf56914700389c62cc879bf53d1470036ec6291879bf654db7003aea45bf569141d01070036ec62df6895a450747dbb18beefaa45bf5691480036ec62fa6fd5a4503670036ecba91879bf5691470036ec6291879bf5689e70036ec62919ce1e450b07003aedba1e6fd142c04e70036ecce9190e1e6fd5a7003a0d8e91879bf569147
  | 7, 3, 10 => 0xdbafab92916fd955691480036ec6291879bf56514700318a46738795a4501070036ec62918795a4908370036ec6291879bf655097dbb18a462c879bf5691480036ed2318a461e5691470036ec6291879bf6295a70036eb9a916fd5a4502870036ed1691879bf5691470036ec6291879e9568d97003ae879bf56914138107dbb18a461e6fd5a4502a80036ec6291879a25491470036ea4623879bf5691470036ec62c1879bf569147
  | 7, 3, 11 => 0x36ea46616fd5a4502870036ebea916fd5a3342870036ec62919e5a8569147ea76ec62fab3dbf569148003aedba919e21e569147003aedba915691423474700318a461e831bf5691470037cc6291879bf569147003a0c62c8879bf5691470036ec62b1a45bf5687470036ec62eb879bf568cd70036ec6291981bf4507470036ec629187968569147ec76ec62faa45bf5691480036ec62919ee1e569147003a3e7f18a461e569147
  | 7, 3, 12 => 0xebba0a461e6fd5a450cd8e8389dbb18be9bf569148dbb18a461e6fd5a495148003aedba919161e6fd5a70036ec62faa39bf569147003aea461e569140400c70036ec6291835bf569147003aedba1e569142344e70036ec9291879bf5691470036ec62cc879bf63d5a700394dbb18bca915691470036ec62d9a461e5691470036ec62b1879bf5684e70036ec62fa6fd5a4502570036ec6260879bf4504e7003a0dbb18be9bf569147
  | 7, 3, 13 => 0x36ed9281879bf568cd70036ec6291879e9568e77e436ec6291879a65691480036ec62cc879bf450b070036ec62faa45bf654e17003a0dbb18bbdbf5691470036ed3691879b15691470036ec62fab1dbf5691470037fc6291931bf569077dbafab92916fd5a4508d800389c6291879bf6391470036ec629193dbf568f27ea794dbb18a461e56914800318a461e5692e4501070036ec62646fd3a4504e70036ec62faa65bf569147
  | 7, 3, 14 => 0xe1f6ec62faa45bf5691480036ec62918795b450077003aee536e8795a4504e70036ecfe91879bf5491470036ed8efaa45bf5691470036ed9318b99bf56914700318b321e6fd5a4501070036ec6291879954b4e770036ec621e6fd314504e7003aee536ea455a45074700373dba918795a4502870036ec62919e599450b0700318a461e6695a45010700399d6691829bf5691470036ec62fa81dbf5691470036ec62b0a461e6fd5a7
  | 7, 3, 15 => 0x36ec62fa811bf450b070036ec6291879bf5ecb07dbb18a5291879bf56914800318a461e6fccd2c010700318a46796655a4501070039ac6291851bf5691470036ec62046fd5a4502d70036ec6291879fe56914700389a461e6fd4f450287003aedba91879bf61d1470036ec6291879bf42cb070036ed62faa45bf569147003b4ebb6ebe9bf56914700318b1291879bf4501070036ed7e91879bf569147003a4dbb18a361e569147
  | 7, 4, 0 => 0x36ec6291879955bce1700386dbb18b3e1e6fd1470036ed8eefa45bf56914700318a461e6fd5a42c1070036ec62e66fd5a4504e7003aee6afaa45bf56914700399a461e6fd5a4502870036ec6291879bf6553e70037fdbb18ae21e6fd5a70036ec62fab72915691470036ec62bc879bf56914700370dba91879bf5691470036ec62cc8795a4508d70036ec6301879bf569147dbf6ec6291879bf5691480036ed9318be9bf568cd7
  | 7, 4, 1 => 0x36ec61bf6895a4502d70036ec62f39821e6fd1470036ec62faada916fd5a70036ec61bf450b01384870036ec6291878cd2c08d70036ec62918795a4888d70036ec629192a1e6fcb0700318bea046fd5a4501070036ed6691829bf450b070036ea461e7095a45028700318a461e6fd7b5681070036ec62c9a461e6fd1470036ec62c4a461e4508d70036ebae81879bf5691470036ec62a9a461e6fd95700395dbb18a461e5690b7
  | 7, 4, 2 => 0xdbb18be9bf6895a4502880036ec62918795a4500770036ec62616fd5a4504e70036ec62fa879a65691470036ec62ad879bf5691470036ec62fa7d1bf5691470036ec62dfa1e1e5691470036ec62fa6fd5a3344e70036ec62fa6fda2450b0700394dbb3fa461e56914700390dbb18a461e5691470036ec62faa35bf569147003aedbadf879a25691470036ea461e6fd8f5682870036eb929193dbf5691470039fc6291879bf568cd7
  | 7, 4, 3 => 0x36ec62918797b5688d70036ec62918795a450467003186fd5a4504e12010700318a461e568cd2341070036ec62918795a45023700318a464a879bf5681070036ed36916b15a450747e8394dbb18bea1e56914800359a460a6fd5a450107dd76ec62faa45bf5691480036ec62916fd5a4504870036ec62918795a42c8d70036ec6291901bf5691470036ec62efb7291569147ebb6ebea916fd5a450cd80039ac629186dbf569147
  | 7, 4, 4 => 0x36ec62efada916fd5a7003aea461e6fd8e5691470036ed361e6b15a4504e700394c6291879fc56914700389dbb18a46616fd147003aedbab1a461e6fd5a70036ecca916fd5a45074700398dbb18be9bf569147003aedba919821e6fd147003aee8291879bf568cd700318be9bf6895a4501070036ec6291879bf5490b7003a0c628f879bf569147dbb18a461e6fd5a4501f80036ec62919b9bf5691470036ec62fa8115a4508d7
  | 7, 4, 5 => 0x36ec629192a1e5688d70036ec62919a1bf5691470036ed66918295a4508d70036ec629193a1e6fd5a70036ec62c1991bf4e91470036ec6291879a7569147003aedba91991bf4e91470036ec6291879aa5691470036ec5e91879bf5691470036ec62baa2e1e6fd5a70036ecca1e6fd5a4504e700394dbb18b321e569147ebb9aa461e6fd5a45074800382c6291879bf53d1470036ea461e6fd142c02870036ec62fabadbf569147
  | 7, 4, 6 => 0x373dbb188795a4504e70036ec62d9ac6918795a7ebb6ebea91829bf56914800394dbb18a461e334b070036ec62a0a461e6fd14700291879bf569140a010700394c6291879b65691470036ec62fa6895a4508d70036ec62cf879bf5191470036ec16fab92916fd1470036ed62919da1e5691470036ed5718be9bf56914700394dbb18b12918791470036ebe9bf569143e42870036ec615a4508d13848700373dbb18a455a450747
  | 7, 4, 7 => 0xdbb18beacfae9bf5691480036ec6291879bf568a3700394dbb18a461e5690b70036ea461e6fd5a4508b70036ec62a2879bf5691470036ec62b8879bf5691470036ec621e6fd604504270036ec62cf879bf5091470036ebaee4879bf5691470036ec62918795a4bd14700389c62916fd4f4507470036ec62918795a450a070036ec6291879bf568417dbb18c0efab3dbf569148ebb6ebea916fd5a4e91480036ec61bf5693b4504e7
  | 7, 4, 8 => 0x36ec6291879a66551470036ec62916fd142c02d70037fc62919261e6fd5a70036ec62a1879bf450aa70036ec621e6fd5a45037700399c62916fd5a450747dbb18bae1e6fd5a4507480036ea461e5691423428700394dbb18bea0456914700394dbb18a461e5ed5a70036ed92faa05bf56914700394c62918795a33410700389c621e6fd4f4504e7003aedf691879bf5691470036ec62cea461e6fd1470036ec62d8a461e569147
  | 7, 4, 9 => 0x394dbb18a464a8795a70036ec62cba461e56914700394dbb59a460a5691470036ec62918795a450e870036ec62ffbea916fd5a70036ec62916fd8f5687470036ec6291879bf5686770036ec6291885bf569147e836ec62fa6fd5a4b5148e376ec62faa45bf5691480036ec62919721e6fccd70036ec6291992116fd14700399c621e6fd5a4504e70036ea461e6fd52450287dbb18bea915692d450e78ebb6ebea916fd5a519148
  | 7, 4, 10 => 0x3aedbae6a45bf56914700318bea916fd142c0107003a5dbafaa45bf5691470036ec6303be9bf568f9700394dbb18be9a25691470036ec621e6fd8f5684e70036ec6291879bf56d147e536ec6296a461e56914800318a45bf569140b410700291879bf450b00400f70036edb2faa45bf569147003a0a261e6fd5a4502870036ec6291909bf450b0700394dbb1856914138487003aedba9198e1e6fd1470036ec6299a45bf568cd7
  | 7, 4, 11 => 0x36ec62916fd142c074700318a46426fd5a450107003aec4291879bf568cd70039ac6291982146fd14700318a4e1e6fd5a4500e7dbb18a461e6fd5a4508280036ec62faae9bf568f970036ec6291991bf450bb70036ec6291879bf591147ebb6ebea916fda85691480036ec6291879e85690b7dbb18bea916fd5a4503380036ebeacf6fd5a4502870036ec62919ca1e56914700394dbb18a461e548cd70036ecce91879bf568d37
  | 7, 4, 12 => 0x39fc62faa45bf5691470036ed2e916fd5a4507470036ec62faa45142c08d70036ec621e6fd142c04e70036ec6291879bf568a270036ec621e6fd5a4503c700394dba918795a4502870036ec6291879cf5691470039aa461e6fd5a4500170036ec6291569142342d7003aedba91985bf569147003aedbafaa45bf568cd70036ec6291989bf56914700318a461e6fd5a45004700389dbb18a461e6fd8f700394dbb18a461e54d147
  | 7, 4, 13 => 0x318a461e6fd5a41c0970036ec6291905bf5691470036ec6291879bf569147002918795a4508d0400f70036ec6291879e05691470036ed92fab91bf5691470036ec62919095a4508d70036ec629193dbf568fe700394e1b18a461e5691470036ed2e1e6fd5a4504e700318a45bf569141d0107003aea461e6fd5a4507370036ec6291879bf5ad5a7003aecf291879bf5691470036ed0291879bf520cd70036ec62e6b6691569147
  | 7, 4, 14 => 0x36ec6291569142347470036ecfa91879bf568cd70036ec629a8795a4508d70036ec62faaa5bf569147e6b94dbb18bea915691480036ec6291879bf5f91470036ec6291879bf5683e7003aee82faa45bf5691470036ec6291879142c00c7ebba0a4664879bf569148e276ec62faa46646fd1480036ec621e6fd5a3e43b700318bea91569142341070036ec6291879ff4b4cd700318879bf569141381070036ec6297a45bf569147
  | 7, 4, 15 => 0x36ec62eb9ce1e56914700394dbb18a455a4502d70036ec62919161e6fd5a700318a461e569140400c70036ecce916fd5a4007470036ec62916fd524507470036ec62a6879bf5691470036ec621e569142344e70036ebeae46fd5a4504e7003aedcf6ea461e5691470036ea461e7a15a4502870036ea461e6fd5a4510170036ec62919e21e5691470036ec62faa95bf568cd70036ec621e6fd5a4f1147dbb18a46706fd5a4508d8
  | 7, 5, 0 => 0xe536ec62918795a45014800394dbb18a4642569147dbb18a5a1e6fd5a450258003aee2691879bf53d147003a0c62896fd5a450747e536ec62faa455a4502880036ec6291879a6568cd70036ea461e569143a4287ebba0b3e91879bf569148e276ec62fab3e916fd1480036ecce1e6fd5a4004e70036ec621e6fd524504e70036ec6291879b25691470036ea461e6fdae5691470036ec6291879bf56911700394dbb18bea91450b07
  | 7, 5, 1 => 0x37ac6291879bf56914700381c6291879bf5691470036ec6291879bf568637003aee6691879bf5691470036ec62918795a4808d700393dbb4da461e56914700394c62faa455a4501070036ec6291985bf4b51470036ec62cfa461e6fd8370036ecde91879bf56914700000ebba0be9bf569146e976ebeae4a45bf56914800394a461e569140400f700376c6291879bf5691470036ed6718badbf5691470036ea460a6fd5a450147
  | 7, 5, 2 => 0x3aee82cf879bf569147e836ed0318be9bf56914800389dbb18beacf6fd147dbb18c0efaa45bf6555a800394dbb188795a4504e70036ec6302ae1bf5691470036ec6291879cd450b070036ec62916fd5a4504a70036ec62f3879bf450b07003aedba91879bf63d5a70036ec62916fd5a450c570036ec62faa465c6fd14700394dbb18a455a4507470036ec62faa15bf5691470036ec6291985fe5691470037fc6291879bf6395a7
  | 7, 5, 3 => 0x36ec6291a361e5491470036ed629192a1e6fd5a7003aedba91879bf450b070036ea461e6fd9538428700318a261e6fd5a4500370036ea461e6fd5a4602070036ec6a916fd5a4502d700318bce1e6fd5a45010700318a461e7015a4500c700394dbb18bea915491470036ec6291889bf5691470036ec62fab69bf5691470036ec6291879bf61d1470036ec62cfa461e5bd1470036ec629199e1e6fd147003b4dbb18be9bf569147
  | 7, 5, 4 => 0x36ec629193dbf5690d7dbb18a465c879bf450748003aedbafa6fd5a450f970036ed0291879bf5611470036ea461e6fd5a3340170036ec621e6895a4503370036ec62917a15a4507470036ec32faa45bf5691470036ec6291965bf568cd70036ec6291879bf640cd70036ec62fa6fd5a450d570036ed2318a461e450b0700394dbb18a421e569147ebb6ebea91991bf5691480036ec62c1879bf450b07003aec42faa45bf569147
  | 7, 5, 5 => 0xe836ec62fa6fd5a4502880036ed3291879bf5691470036ec62996fd5a4502d700348c62918795a4501070036ec629191a1e6fd5a70036ec62d9a461e450b070036ec6291879bf5d5147003a0dbb18be9bf450b070036ec6291879bf4991470036ec621e7a15a4504e700318b061e6fd5a450107003a0dbb186fd5a4502d7003aea461e6fd5a4501070036ec62f38795a4508d70036ec62df879a25691470036ed02faa45bf521147
  | 7, 5, 6 => 0x3aedba918795a4508d70036ec62b1a461e6fd5a70036ec629193dbf3c8b070036ec62919821e6fd1470036ec6291879a35691470036ec6300a45bf5691470036ea461e6fd5a4504c7ebb6ebeacfa45bf5691480036ec62918f61e6fd5a70036ec62faa45bf6215a70036ec62faa45ff4b514700394c62919d61e56914700389c6291879fe53d1470036ec6291879e8568e77dbb18b66918795a450288dbb18be9bf569140a0258
  | 7, 5, 7 => 0x36ec62918795a39c807003aedba91879bf5491470036ec6291991bf4e91470036ed92c4a061e6fd1470036ec62918aa1e5691470036ec6291879bf5690c70036ec6291879bf5c55a7ebb6eb5a91879bf5691480036ec6291879bf63d2d70036eb72918795a45028700318b66918795a450107003a0a461e6fd5a4500170036ecfafaa45bf5691470036ec62c18795a4508d7003a0c62fa6fd5a4501070036ea464c6fd5a450287
  | 7, 5, 8 => 0x3a0dbb18be95a4508d70036ec62faa45a65691470036e879bf568cd138287003aee8289879bf5691470036ec62918799f5691470036eada91879bf5682870036ec6291879fe63d5a700318a464f6fd5a3c81070036ec629193dbf568d77e536ec629da461e5691480036ec6291879e939cb070036ea45bf568cd1d02870036ed66eb829bf569147003a5bea91879bf5691470036ea46706fd5a4502870036ec6302a45bf569147
  | 7, 5, 9 => 0x36eccab8879bf5691470036ec6291879bf450c070036ed02c2a461e6fd1470036ec6291879bf5684070036ec629193d5a3c88d7dbb18a461e6fd5a45062800373c62918795a4508c70036eda318be9bf5691470036ec62f4879bf5691470036ec6291991bf5191470039adbb18a464a6fd5a7ebba0a461e6fd5a4508d800318a461e7a55a39c107003aedbafab3dbf5691470036ed5291879bf56914700394dbb18bce1e569147
  | 7, 5, 10 => 0x36ec621e6fd953844e7003aedba91879bf56913700394dbb18b061e569147003a5c6291879bf569147003aee536ea461e5691470036ec62916fd5a4503170036ec6291879bf6555170036ec629fa461e6fd1470036ec61bf569143cc4e70036ebae1e6fd5a4502870037fc6291879bf641077003aee6a91991bf5691470039ac6291851bf450b070036ec6291879fe450b070036ec6291879bf4c51470036ec62916fd95384747
  | 7, 5, 11 => 0x36ec630dbea915691470036ec6291879bf49d147dbb18a461e6995a4507480036ed8e916fd5a450747dff6ebeae4a45bf5691480036ed4a91879bf569147ebba9dbafaa45bf56914800000dbb18be9a65691460039fc62c4a461e6fd1470036ec629198e1e6fd14700318a461e7f95a4501070036ec62918fa1e6fd5a700394dbb18a461e5651470036ec629193dbf5dd5a70036ec6306bea916fd14700370dba91879bf450b07
  | 7, 5, 12 => 0x39ac62918515a4508d70036ea461e6fd5a3340f70036ec62c5a461e6fd1470036ec62916fd142c04870036ed621e6fd5a4504e7ea76ec630ba45bf56914800318b2691879bf4501070036ec62bd879bf5691470036ec6291879142c00770036ed8e1e6fd5a4504e70036ec62fa7c5bf569147003a0e536ec62fa5691470036ed62916fd5a4507470036ec62e6a45bf5691470036ec62919ce5c87914700370a461e6fd5a450107
  | 7, 5, 13 => 0x370dba918795a4508d70036ec624c6fd5a4504e70036ec6291879fe5491470036ebea916fd5a450017003aea461e6fd5a4502c70036ec62c6879bf5691470036ec62faa45bf6411470036ec6291985bf569147003aedba91879e8569147003aee6a916fd5a4507470036edaa91879bf5691470036ec62faa45bf568cd700310a461e6fd5a45001700394dbb18a464f568f270036ec6291879bf6554470036ec62dca455a450747
  | 7, 5, 14 => 0x36ec61bf568cd1d04e70036ec62c9a461e4508d70036eda718a461e5691470036ec6291879cc5691470036ec62706fd5a4504e70036ec62fab3dbf4b51470036ec36e4a461e5691470036ec6291931bf568e770036ec62a7879bf56914700318a45bf569141201070036ec62b6a45bf5687470036ec62e7a45bf569147003aee6a1e6fd5a4504e70036ec62dc8795a4504e70036ec621e6fd5f56914700318a461e56914040077
  | 7, 5, 15 => 0x36ec6291879bf5689f70036eb9291879bf568cd700394dcf18a461e5691470036ed92fa6fd5a450287003aedba91871bf5691470036ecca91879bf56914700291879bf450b00a010700394c6291879b6450b070036ec62efa45bf568cd70036ec6291879a95691470036ec62b7a461e6fd5a70036ec62b6879bf5684e70036ec6291965bf60d5a70036ed3691879ac5691470036ed3e91879bf5691470036edb6e4a45bf569147
  | 7, 6, 0 => 0x373dbb18a461e5691470036ec6291879f26fd1470036ec6291879915691470036ec6291879dc6fd5a700394dbb18a461e42cb070036ec62b8879bf450b07dbb18bea9d6fd5a4508d80036ec62eb6fd5a4507470036ec9e91879bf5691470036ec629187952450077003a0c62c9a261e6fd14700394d2e91879b6569147ebb6ebea916fd5a4508d800394dbb3fa461e5491470036ec6291569142344870036eaea1e6fd5a3e4287
  | 7, 6, 1 => 0x3b2dba91879ac56914700318b3e1e6fd424501070036ebe9bf5691413828700394dc36ea461e5691470036ec62e9a45bf5691470036ec62918c5bf568cd70039fa461e6fd5a4502870036ec62918796f568cd70036ea461e450b0234287003aee3e91879bf5691470036ec62cfa321e6fd1470036ec8291879bf5691470036ec629187973568e770039ae5318a4614569147dbb18bea916fd5a4509480036ec62916fd5a4ed147
  | 7, 6, 2 => 0x3aee82ba879bf56914700399c6291879bf56914700394dbb18bea8d5691470036ec6226879bf5691470036ec62919da1e568cd7003aedba91879bf654e1700318a461e6fd5a4580a7dbb18aea918795a4b4e780036ec62cf965bf569147002918795a4508d0a01070036ec62918796945084700394dbb18b26918791470036ec62a3a461e6fd5a700389c6291879bf53d14700394c62918795a42c10700318ae21e6fd5a450107
  | 7, 6, 3 => 0x318a461e569143a010700394dbb18a455a4504870036ec6291879c25691470036ec6291879bf4505c70036ec62b88795a4508d70036ec62cf879424508d70036ec6291879764b51470037fc6291879bf568d07e836ec630bbe9bf5691480036ed92816fd5a4507470036ec62918795a450c3700370a461e6fd5a4500170036ed62f3879bf56914700394c6291879b65491470036ea461e6fd5a4507270037fc62faa45bf569077
  | 7, 6, 4 => 0x318a45bf450b01d01070036ec62fa6fd5a450ef700399c62919161e6fd5a70036ed66919720a6fd14700394dba91879142c02870036ec62ba909bf568f970036ed921e6fd5a450537003aea461e6fd5a4500f70036ec621e7155a4504e700394dbb18a461e5490b7003b1dba91879bf5611470036ec86918795a4508a70036ec6291879bf63d5a70036ecaa91879bf5691470037fc62b5a461e6fd5a70036eb9a91829bf569147
  | 7, 6, 5 => 0x3aedba919c1bf56914700318879bf450b0138107ebb6ebae91879bf5691480036ec62ba6fd5a3e47470036ec62e6ac6916fd5a700394a461e569140a0107003aedbadca461e5691470036ebea916fd5a4500f70036ecfacc879bf569147ebb6ec0efaa45bf5691480036ec6291879bf450b070036ec629191dbf569147003aedba91931bf5691470036ecceafa461e6fd5a700318a461e6fd5c4500b7003aedbadea461e569147
  | 7, 6, 6 => 0x3aedba1e6fd5a3344e700372c62916fd5a4507370039fc62916fd5a45074700318a461e6fd5a4501070036ec6291450b02347470036ea465c879bf45028700394dbb18ae21e569147003aedbab6a461e6fd5a700394dbb18b3e1e50914700389c6291879bf450b4700396dbb18a461e5491470036ec62d2879bf5691470036ec62fa6fd5a450f97003aedba916fd5a3347470036ed2e91879bf5691470036ec6291879644508d7
  | 7, 6, 7 => 0x36ec6299a45bf568fa70036ec62918792d4507d70036ec62918a61e56914700394dba9187952450287003a0dbb18b261e6fd1470036ec62cf879bf6011470036ec6291879bf4d4cd70036ed0318beacf6fd1470036ec62919161e6fcb070039fc621e6fd5a4504e700318a461e450b00400c70036ec621e450b02344e70036ec62919ce1e568cd70036ec62faa45bf60d5a70036ea66916fd5a4502870036ec62f0a45bf569147
  | 7, 6, 8 => 0x318a4645879bf568107dbb18a46596fd5a4508d8003188795a4508d138107e276ebeae4a45bf569148e0b6ec62cfa461e6fd148003aedbaeb879bf569147003aea4e91879bf569147003aee82916fd5a4507470036ec62918795a4508d700291879bf569144041070036ebeae4a45bf5691470036ea461e6fd5a4c11470036ec6291879bf4506970036ebf691879bf5691470039adbb18bcdbf56914700318a455a4508d1d0107
  | 7, 6, 9 => 0x3a0c6289879bf5691470036ec6291721bf5691470036ed3718a461e5690b70036ec62faa456f5691470036ec62b8879e8569147dbb18a461e6fd5a4507f8dbb18a461e6fd5a4cd14800291879bf6b95a450107dcf6ec62faa45bf5691480036ecce91879bf569007003aee821e6fd5a4504e70036ec6291879bf5491470036ec721e6fd5a4504b70036ecde91879bf450b0700394dbb18a461e56d1470036ec62918be1e6fd147
  | 7, 6, 10 => 0x36ec62baa161e6fd5a70036ec62febea916fd5a70036ec62fa6fd5a45106700399d6691879bf56914700394dbb18879142c04e70036ec8a91879bf5691470036ea461e7fd2d450287ebb6ebea916fd5a450e180036ec62fab3dbf5691470036ebea916fd5a4502670039ad6291851bf5691470036ec62919161e5688d700337a461e6fd5a4501070036ec62fa869bf56914700394dbb18a45142c07470036ec62918795a454077
  | 7, 6, 11 => 0x36ecde918795a4508d700394dbb18a461e5691470036ec12faa45bf56914700379c6291879bf5690770036ec62fab75bf5691470036ec62cc879bf568cd7dbb18a461e6fd874502880036ec62fa6fd5a4500e70036ec629193e1e6fd8770036ec6291879bf5c15a700394c6291569141d01070036ed8ec9a461e6fd147003aea461e6fd5a4500570036ec62916fd5a4502f7dbae4a461e6fd5a4507480036ec62faa4676569147
  | 7, 6, 12 => 0x36ec625c879bf4504e70036ed92d9a061e5691470036ea461e6fd5a4503270036ec62dcb26918791470036ec62919e599568cd700318a461e6fd874501070036ec6291971bf450747003b2dbb18a461e5690b70036ea461e6fd5a450ca70036ec62c4a461e6fccd7dbb18bea916fd5a4501180036ec62fa6fd87450f97003aea461e6fd5a45003700394c621e569141381070036ec6291879bf5691370036ec6291879d2569147
  | 7, 6, 13 => 0x36ec6291961bf5691470036ec62c9ada91879bf700394dbb18a46458795a700394dbb18a455245074700318a461e6fd5a4500670036ec6291879d56fd5a70036ec62996fd5a4504e70036ec62ba879bf568d57003aedbb64be9bf569147003aea461e6fd142c01070036ec62df879a2450b070036ec62e0a461e5691470036ec62dfa361e5691470036ebfae4a461e6fd5a70036ec62916fd5a4508770036ea461e6995a450287
  | 7, 6, 14 => 0x36ec629193e106fd5a700318b7e1e6895a4501070036ec621e6fd5a46c3f70036ec6291879e85691470036ec62a8879bf5691470036ec6291879d95691470036ec629183dbf568cd70036ec61bf66d5a4504e7003aec42916fd5a45074700394dbb18879524504e7ebb6eaa691879bf56914800394dbb18a461e5691170036ec62fa811bf568cd70036ec6291879874508d70036ec62f1a45bf569147003aedbaba879bf568f97
  | 7, 6, 15 => 0xdbb18bee91879bf5691480036ecd691879bf569147003aedbafa6fd5a4504e70036ebeaf5a45bf5691470036ec6291879bf5951470036ed6691829bf568cd700394dbb37a461e569147dbb18ac691879bf568288003aee7e91879bf569147003aec421e6fd5a4504e700000e96faa45bf569146003aedba91879142c08d70036ec62b1a461e6fcb070036ea461e6fd5d56914700383c6291879bf5691470036ec62918ddbf569147
  | 7, 7, 0 => 0x36ec62917fd2d4507470036ec6291871bf569147003aea461e569142341070036ed021e6fd484504e700318ac691879bf56810700318a4660879bf45010700318a461e68d5a4501070036ec6a91879bf5691470036ec62fa6fda2568cd70036ec6291991bf5511470036ec62917255a4507470036ec62faa46735691470036ec62918795a450e970036ec61bf568cd1384870036ed02916fd484507470036ec6291879ec6fd147
  | 7, 7, 1 => 0x36ed0e91879bf56914700389c6291985bf53d147dff6ec6303bea916fd5a80036ecfa916fd5a4507470037fdbb18a464c6fd5a70036ec62b8931bf5691470036ed36919c61e569147ebb6ebea91879bf5691480036ed66916fd5a4507970036ec62fa6fdb45691470036ec621e7fd2d4504e70036ea461e6fd5a450137dbb18bea916fd5a4508d800318a46646fd3a4501070039fc62d9a461e5691470036ec6291879bf450387
  | 7, 7, 2 => 0x36ecfa1e6fd5a4504e70036ec630ebea91569147003ae879bf569141384d70036ec62cf879bf5591470036ec62b1a461e5688d70036ea46596fd5a4502870036ec62919821e4508d7dbb18bea918adbf5691480036ec6291879ba5691470036ea461e6fd904502870036ea461e6fd5a450bd70036ec62faad1bf5691470036ea461e6fd5a334287dbb18bea9d879bf56914800394dbb18a461e61d1470036ec621e6fd5a450c87
  | 7, 7, 3 => 0x36ec62916fd5a450f370036ed66e4a45bf5691470036ec62fa6fdbc5691470036ec6291879bf569157dbb18bea916fd5a46114800389c629197e1e6fd1470036ec62916995a4507470036ec6291879bf568ce7dbb18a461e6fd665691480036ec62919913a4508d70036ec62918795a4507e70036ec6291879bf568617003aee536ea461e450b07e836ecde91879bf569148dbb18a461e6fd835688d80036ec6291879bf4509b7
  | 7, 7, 4 => 0x3aedba919721e6fd14700371dbb18be9bf569147dbb18b9a916fd5a4502880036ea4682879bf5691470036ec62919e55a4509970036ec62fab31bf5691470036ec62e6a45bf450b070036ec62cf879bf450b870036ecea91879bf5691470036ec62d4879bf569147003aee52918795a4501070036ec6291879d85691470036ec6291879bf654e170036ec621e6995a4504e70036ec6291985bf63d5a70036ec6291879ef569147
  | 7, 7, 5 => 0x36ec62918ca1e6fd5a7dbb18bea916fd905691480036ec62fa6fd5a4503f700318b9a916fd5a450107003a9c62eea45bf569147003aedba99a45bf5691470036ed8e91879bf5691470036ec6291985bf450b070036ec62e5a45bf569147003a5beae4a45bf5691470036ec62faa45bf334b0700394dbb18ac6918795a700394dbb18a46608791470036ec62916fd5a3342d70036ec62fab12916fd1470036ecde918795a450e77
  | 7, 7, 6 => 0x36ed3691879ac450b070036ec6291931bf56914700318a46616fd5a45010700318bea916fd5a3341070036ec62dea461e5691470036ec6291879cc450b070036ec62caa461e6fd1470036ec62faa45bf5690b700291879bf568cd0400f70036ea461e6fd484501a70036ec6291909bf568cd7003aee536ea461e54914700394dbb18a46644e91470036ec62fa6fd9656914700394dbb18a461e5690c70036ed6291879bf569147
  | 7, 7, 7 => 0x36ec6291879bf5f51470036ec62916fd5a3347470036ec621e6fd5a4506f70036ec6291879d0568cd70036ec62919c1bf5691470036ed0691879bf569147003aed2310a461e5691470036ecca91879bf450b0700371c621e6fd5a4504d70036ec62e6a455a4508d70037fa461e6fd5a41c287003aee6a91879bf5691470036ec62dca461e5691470036ec6291879bf6495a70036ec62fa94dbf5691470036ec62faa45bf5ed5a7
  | 7, 7, 8 => 0x36ec62596fd5a4504e70036ec621e6fd904504e70036ec62919855a4508d7e8382c6291879bf5691480036ec62faa455a3348d70036ec621e6fd5a3344e700394df718a461e5691470036ea46246fd5a4502470036ec62faa464a6fd5a70034da461e6b15a4501070036ea45bf569141d00170039ddbb18a461e5691470036ec62b6a461e6fd5a700389c6291879bf63d4f7003aedba91875bf5691470036ec62916fd90450747
  | 7, 7, 9 => 0x36ec62918795a4b50b70039edbb18a46195691470036ec7318be9bf5691470036ea461e6fd5a4501e70036ec62918a1bf569147003a0c621e6fd5a4505070036ebeae4811bf569147dbb18bea916fd5a450808003aedba91879ff4b51470036ec6291879bf640e770036ec6305bea916fd14700332a461e6fd5a4501070036e879bf56914138017dbb18bea96a45bf5691480036ec62919bdbf56914700373dbb18a461e450b07
  | 7, 7, 10 => 0x36ebeae46fda2569147e6718a461e6fd5a4502880036ec6291879bf5689c700399c6291879bf450b0700394dbb18b9a91569147e836ec62fa6fd5a450cd80036ebea916fd5a4502870036ecca918795a4508d7dbb18a461e6fd5a4507a80036ec62b2a461e6fd5a70036ec62918795a3340c700318a461e6fd4f450087dbb18a461e6fd7b5687480036ec62eb879bf56914700373c62918795a450107e6b72c6291879bf569148
  | 7, 7, 11 => 0x36ec6291879bd5691470039ac6291925bf569147003aed8a91879bf569147dbb18bea916fd5e5691480036ec62fa6895a4b51470036ec62eb9161e6fd5a700394dbb18a466156914700394dbb18bea91568cd70036ec82918795a4508d70036ea461e6fd835682870036ec6291879bf63cb070036e6fd5a45074138287003a0c62fabb9bf569147003aedba91879a65691470036ed6a91879bf5691470036ec16e4a461e6fd147
  | 7, 7, 12 => 0x37fc62916fd5a41c7470036ec6291879df5691470036ec62918795a4506d700318a461e6fd8f5681070036ec62fa6fd5a450487dbb18bea91891bf5691480036ec6291879bf5e95a70036ec6291992186fd1470036ec76916fd5a4507470036ed9281879bf56914700389c62918794f4508d70036ec62916fd615691470036ec62a4a461e6fd5a7003aee1291879bf5691470036ebbe916fd5a4502870036ec6291879ce450a57
  | 7, 7, 13 => 0x36ec62e8a45bf569147ebb6eb3e91879bf4b51480036ed2e91879bf450b070036ec61bf569143e42d70036ec62fa6fd805691470036ec62ffa461e6fd5a70036ea461e5bd5a4502870036ec629ba461e56914700394dbb32a461e5691470037fc621e6fd5a41c4e700399c62918795a4508d7003a2dbb18be9bf5691470036ec62919da4a8795a70036ec62919e9bf5691470036ec6291879c5569147dbb18bea916fd5a4507d8
  | 7, 7, 14 => 0x3b4dba8f879bf569147002faa45bf569140400f70036ed36d7a461e569147e476ec62faa45bf569148dbb18bea916fd5a45014800318a461e6fd142c0107dbb18be9bf569143e4288e0b6ec62faa45bf5691480036ec62fa93dbf568f97003a5dba91879bf5691470036ec6303879bf568f970036ec62918798f5688d70036ec62fa6fd143e4b070036edb291879bf5691470036ecda91879bf5691470036ec62f3879bf568cd7
  | 7, 7, 15 => 0x36eb92916fd5a4502d70036ea45bf569141d00f70036ecfa91879fe56914700318be9bf569143e410700318a461e6fd5a4507870036ec6291879bf568cc70034ba461e6fd5a4501070036ea46768795a4502870036ec62df9c1a25691470036ec62ba879bf568f970036ed62919821e6fd1470036ec6291879ad5691470036ed9318be9bf569147e836ec62fa6fd5a5191480036ec6291879fa5691470036ea461e6fd5a4501c7
  | 7, 8, 0 => 0x36ed4718a461e5691470036ea461e6fd5a4501b7dbafab92916fd5a4502880036ecca91879e85691470036e879bf569141380f70036ed2318a461e568cd70039fc6291879bf5691470036ec6291879142c08d70036ec6291879bf450b270036ebeae4a45bf450b07003aedba91965bf569147003aedba91879bf6411470036ec62c1879bf568cd7003aeea6faa45bf56914700394e2718a461e53d147003aedba91879bf568cd7
  | 7, 8, 1 => 0x36ec9291879bf568cd70036ec62d9a461e568cd700318a461e56914234107003a0dbb18be9bf568cd700389c62c8a461e6fd1470036ec62916fd83568747002fab92916fd5a4501070036ec62fa569143e48d70036ec621e6fd5a4503a70036ed92e4879bf5691470036ed2e918795a4508d70036ecce91879bf400b0700399e5318a461e569147e436ec6291879bf5691480036ec62918d9bf5691470036ec62fa6fd5a4504e7
  | 7, 8, 2 => 0x36eb92916fd5a45074700333a461e6fd5a40010700318a461e6fd524501070036ec62baa461e5bd5a70036ec6291879bf5692170036ec62cf6fd5a4502d70036ec621e6fd835684e70036ea461e5691403c0c7003aee8291879bf569147dbb18a7a91879bf5691480036ed66919ce0a56914700375c6291879bf568cb700394dbb18a461e63d5a7003a0c6289879bf450b070036ec6291879524510b7ebb9aa461e6fd5a450058
  | 7, 8, 3 => 0xdbb18a461e6fd5a4509280036ec62ea879bf56914700378c6291879bf569147ebb6ea461e6fd5a4509480036ebeae4a455a4508d70036eb921e6fd5a4504e70036ec6291879bf4a0a170036ec62918795a450817dbb18beacf6fd5a4502880036ec62916fd5a450a970036ec8a91879bf450b070036ec62ef6fd5a4504e70036ec62fab3dbf450b07e976ec62faa45bf569148ebba0e2691879bf5691480036ec62faa455a4500c7
  | 7, 8, 4 => 0xebb6ebea916fd5a4500180036ea46738795a4502870036ec6291879cb569147ebb6ebea1e6fda25691480036ec62faaf9bf569147ea76ec6291991bf5691480036ecce918795a4008d70036ec6291879524508d700318beacf6fd5a450107dbb18be9bf6895a4508d80036ec62919ae1e5691470036ec62cd879bf56914700394dbb18a461e450b070036ec62915bd5a4507470036ec621e6fd5a450ba7dbb18a461e6fd5a450298
  | 7, 8, 5 => 0x394ddf18a461e5691470036ecde919921e6fd1470036ea461e6fd5a525147003a0c62898795a4508d700318be9bf569140400e700394dbb18be95a450f97dbb18bf2faa45bf5691480036ec62fa6fd5a4509770037ddbb18be9bf5691470036ec6291879bf568ec70039adbb18a46606fd14700394dbb4ba461e5691470036ec6225879bf5691470036ec6291879bf4504470036ec621e5bd5a4504e70036ec6291879bf5d1147
  | 7, 8, 6 => 0x36ed9691879bf5691470039ac6291851bf568cd70036ec62768795a4504e7e0b6ec6291879a25691480036ec6291879fe568cd70036ec62fa6fd5a4510f70036ec6291879bf4509d7e3f6ec62fa879bf5691480036ec62fab3d5a4508d70036ed2718a461e5691470036ea461e705bf5691470036ec621e6fd5a450ab7003aedfe91879bf5690770036ec62919d95a45074700394c62918795a4501070036ec62ba879bf61cf97
  | 7, 8, 7 => 0x36ec6291879e8450b0700370dba91879bf568cd700394dbafab929156914700377dbb18a461e6fd9570036ec6291879bf5e55a70036ec62919721e6fd1470036ec621e6fd5a450307dbb18bea9da45bf5691480036ed92b1a061e6fd5a7
  | 8, 0, 0 => 0x36ec6291879bf56914312000dbb18a46896fd5a4507480036ec6291879bf56948336000dbb18a461e751bf5691480036ec6279879bf5691413a000e5b6ec6291879bf5691480036ea461e6fd5a461140a2000dbb18aea91879bf6555a800000e536ec629187952451f6ec6291879bf569140a02590036ec62919c1bf6895a4523a0dbb18a461e6fd5a450289003a0dbb18a461e6fd142c2000dbb18a46796fd5a45074800000dbb18a66916fd5a451c00dbb18a461e7c1bf569148
  | 8, 0, 1 => 0x36ec6227879bf5691413a000c629187a146fd5a4501080036ec621e6fd955691413a0000036ed0291879bf5211470036ec62a1a461e6fd142c2000dbb32a461e6fd5a45107800394dba91879bf569140a2000dbb18a45bf6555a4507480036ecdf18a461e6fd5a452000003aedbafaa45bf5691470036ea461e6fd5a45028086000dbb18a261e6fd5a4504e8003aedba919921e6fd5a452000dbb18a461e851bf450b08003a0c6291879bf56914042000003aec4291879bf569147
  | 8, 0, 2 => 0x36ec6291879bf5691b452000ebb6ea461e6fd5a4507480036ec62916fd5a4508d1d2000dbb5dc6291879bf5691480036ec629187a14569142360000036ecfa91879bf56914700389dbb18a461e6fd95452000dbb68c6291879bf56914800386dbb18a461e6fd5a452000ebb6eb3e91879bf56914800000dbb18a461e7fd2d451c00dbb18a461e6fd5a450fd80036ec62916fd5a45074196000dbb18a461e6fd95568e780036ec6291879bf56914336000e836ec62918795a4508d8
  | 8, 0, 3 => 0x36ec6291879bf569143ba000dbb18a461e6fd5a4e91480036ec6291879bf569142ba000dbb18a4674879bf56914800371dbb18879bf5691413a0000036ec6291879a6569147003afebb6ea461e6fd5a452000dbb18a461e829bf569148ebb6ec6291879bf569140a2400c6291879bf569140400c80036ec621e6fd5a4508d13a000e6b6ec629193dbf569148003aedbb18a461e6fd142c2000dbb18a461e6fd95568e180036eaea91879bf569140a2000dba91879bf569140a0208
  | 8, 0, 4 => 0x36ec6291879bf56946452000dba91879bf5691439c2880036ea461e6fd5a4501003e000c6310a461e6fd5a4501080036ec6291879bf56929452000dbb18879bf569141383f80036ed6718a461e6fd5a452000dbb66c6291879bf5691480036ec62919921e6fd2d452000dbb18a461e7c5bf5691480036ed3718a461e6fd5a336000e8394dbb18a461e569148003aec6291879bf56914042000dff6ec62faa45bf5691480036ec6310a461e6fd142c2000dba96a461e6fd5a450288
  | 8, 0, 5 => 0x36ec6291879bf569143ca000dbb18a461e6fd28450b080036ec6291879bf56942452000e536ec621e6fd5a4504e80036ec62cfa461e6fd2d452000dbb18a461e6fd1441cb080037fc6291879bf5691441e000ebb6ea4679879bf5691480036ec6291879fb6fd5a452000ebb6ec62918795a4508d800394dbb18a45bf569141d2000e536ec629187a145691480036ec62faa45bf56914042000dbb18c5a91879bf5691480036ec62919161e829bf56a000dbb18a461e6fd5a450f18
  | 8, 0, 6 => 0xdbb18a46596fd5a451c000036ec6291879bf641147dbb18a7691879bf569142364000036ec6291879bf568cd7003aedba91879bf6555a452000dba918921e6fd5a45028800318a461e6fd5a45107042000dbb23c6291879bf450b080036ed9291879bf569140a2000dbb18a461e6fda85691480036ec62faa45bf56948452000dba91879bf569143842880036ea461e6fd5e569140a2000ebb6ea4689879bf5691480036ec6291879bf56958452000dbb18c42918795a4508d8
  | 8, 0, 7 => 0x36ec62baa461e6fd5a39e000dbb18a461e6fd5a4505480036ec6291a061e6fd5a336000dbb3ea461e6fd5a53d1480036ec6291879d76fd5a452000dbb18aea1e6fd5a4504e8003aee536ec62918795a452000dba91879bf569141382880036ec62918795a45107236000dbb18b7e1e6fda25691480036ec62919e61e6655a452000dbb18aea916fd5a45074800389dbb18a461e6fd5a3360000036ea461e6fd5a4500170036ece718a461e6fd5a452000dbb1cc621e6fd5a4504e8
  | 8, 0, 8 => 0x36ecce91879bf569140a2000dbb59a461e829bf56914800000dba916fd5a450740a1c00dbb18a461e6fd5a4509480036ec62916fd5a450e71d2000dbb18a461e6fd5a45016800394dbb18a461e8655a452000dbb18a461e6fd835691480036ec62919d61e6fd5a452000ebb6ea461e6fd5a4508d800394dbb18a468d8795a452000dbb57c6291879bf5691480036ec6291879bf665142c2000dbb18bea1e811bf5691480036ea461e6fd5a451000a2000e536ec6310a461e569148
  | 8, 0, 9 => 0x36ec62916fd5a450e11d2000dbb18a461e6fd5a450ef8dbb18a461e6fd5a450b00a2400dbb4dc62faa45bf5691480036ea461e70dbf569140a2000e536ec62918795a4510780036ec62fa879bf6895a452000dbb18a461e6fd5a45027800000dba1e6fd5a4504e0a1c00dbb18a461e7a5bf5691480039ee536ec62918795a452000dbb18879bf5691439c4e80036ec62c2a461e6fd5a452000dbb18879bf569141384880036ec6291879bf5691434e000c6291879bf6655a450108
  | 8, 0, 10 => 0x36eccb18a461e6fd5a452000dbb64c621e6fd5a4504e800318a461e6fd5a4501002e000c6291879bf569142c01080036ec621e6fd5a450e113a000dbb18a461e7fdbf568cd8003aedba91879bf6f95a452000dbb4dc6291879ac56914800000dff18a461e6fd5a41dc00dbb18a461e6fd5a5451480036ed0318a4664879bf452000dbb18a461e6655a4508d80036ed9318a45bf569141d2000de76ec6291879bf5691480036ea461e6fd5a45028092000dbb18a461e6fd954b5148
  | 8, 0, 11 => 0x36ea461e6fd5a4502808a000dbb33c62baa461e6fd5a80036ed3718a461e5692d452000dbb58a461e851bf5691480036ec6291879bf5694f336000dbb18a461e7a15a45107800318b7e91879bf56914042000dbb40c62cfa461e6fd1480036ec62918795a450b0236000dbb18a45bf569141d04e80036ecc318a461e6fd5a452000dbb18b2691a261e6fd1480036ec6291879bf569143e6000ecf6ec6291879bf5691480036ec62dfa461e6fd142c2000ebb94dba91879bf569148
  | 8, 0, 12 => 0x36ec62faa461e6fd142c2000dbb18a461e6fdbb5691480036ec6291879bf569140b6000e276ec62faa45bf5691480036ec62dfa461e56914236000dbb18a4648879bf569148003aedbabaa461e6fd5a452000dbb18879bf569144004e80036ec6291879bf56914036000e536ec62918799956914800000dbb18bea916fd5a451c00dbb18a4664879bf56914800000dba91879bf5691403dc00dbb18a45bf569144007480036ec6291879bf6355a452000dbb18a461e6fd5a511148
  | 8, 0, 13 => 0x36ec62cfa461e6fd5a4520000036ec62efa45bf5691470036ec629190a1e6fd5a452000dbb4da461e6fdac5691480036ec629187a1a6fd5a452000dbb18bea91a05bf5691480036ec8718a461e56914236000dbb33c621e6fd5a4504e80036edaf18a461e6fd5a4520000036ec6291879bf60d5a700000dbb186fd5a45074139f6ec62faa461e6fd5a4502890036ec6291879bf569141a2000dbb33c62916fd5a4507480036ec6291879bf6b15a336000dbb42c6291879bf569148
  | 8, 0, 14 => 0xe276ec6291879bf569141d2400dbb18a461e6fd87450f980037fdbb18a461e6fd9556a000dbb18a461e6fd5a4b4cd800373dbb18a461e6fd5a452000dbb18a461e6fd5a4507480036ec62dda461e6fd5a452000ebb6ea461e6fd5a450e780036ec6291879bf6d9142c2000dbb18a461e6fd5a4500e80036ec62918795a4508d20e000dbb18a461e6fdb956914800000dbae4a461e6fd5a451c00dbb18a461e6fd5a45106800394dbb18a461e569142c2000c62faa461e6fd5a450108
  | 8, 0, 15 => 0xdbb18a46768795a451c00ebb6ed9291879bf569148003aedba91879bf56914386000dbb18a465c879bf5691480036ec6291879bf56914396000e6b6ec6291851bf5691480036ec6291879bf569143fa000c6291879bf6d95a4501080036ed2f18a461e6fd5a452000ebf6ec6291879bf569148dbb18a461e6fdac56914252400dbb25c6291879bf56914800394dbb18b7e918795a452000dbb18bea918795a4508d80036ed2e91879bf6d95a4520000036ec62918796f569147
  | 8, 1, 0 => 0x36ed0291879bf56948452000dbb18bea916fd5a53d1480036ec6291879bf6895a336000e536ec62faa461e5691480036eccf18a461e6fd5a402000ea76ec6291879bf5691480036ec6291931bf5691441e000ebb6ea461e6fd5a4504e80036ec62919e61e6fd5a452000dbb18a45bf569141d07380036ec62fab92916fd5a452000dbb18a461e6d95a4508d800394dbb18a461e56952452000e536ec62918795a4500780036ec629187a046fd5a336000dbb18bea917fdbf569148
  | 8, 1, 1 => 0x36ec62b4a461e6fd5a452000003aedba916fd5a4507470036ec629189e1e6fd5a452000dbb18a461e6fd5a4508c80036ec6291879bf6555a452000e736ec6291879bf5691480036ec6291879ff5692d452000dbb18a461e6fdb4569148dbb18a461e6fd5a450cd0a2400dbb18a464f879bf568cd80036ec6291879bf56941452000dbb18a461e6fd14334b08003aedba91879bf56914402000dff6ea461e6fd5a45028800399c629187a0a6fd5a452000dbb18a4689879bf569148
  | 8, 1, 2 => 0x36ec629187a0a6fd142c2000dbb18a461e6fdbc5691480036ec62aea461e6fd5a452000dbb18a461e6fd5a45065800000dbb18a46738795a451c00e576ec6291879bf56914800000ebb6e879bf56914139c00dbb18a461e6fd7b56914800318a461e6fd5a450cd042000dbb18bea916fdac5691480036ea461e6fd5a45028042000e536ec6291879b65691480036ec6291879bf5691402a000ebb6ecce91879bf5691480036ec6291879bf5691442e000dbb18a461e779bf569148
  | 8, 1, 3 => 0x36ec62918ae1e6fd5a452000dbb18bea916fd5a4b514800371dbb18a461e6fd5a452000dbb59c6291879bf450b0800372dbb18a45bf569141d2000dbb18b3291879bf5691480036ec6291879bf5691422a000dbb18a4677879bf5691480036ec6291879bf56914236000dbb18a461e6fd5a5511480036ec62918795a450cd23636ec629187a0a6fd5a4502890036ec629192a1e6fd5a452000dbb18a461e6fd3a450b080036ec6291879bf450b02ba000dba91879bf56948450288
  | 8, 1, 4 => 0x36ed3740a461e6fd5a452000e836ec62fa879bf5691480037edbb18a461e6fd5a452000d6718a461e6fd5a4501080036ec6291879bf569143da000dbb18a461e6fd5a4503f80036ecb718a461e6fd5a452000dbb18a461e6fd5a450ff80036ec62918821e6fd5a452000dbb18a461e6fd5a450e380036ed0318a461e6fd5a336000dff6ec62baa461e6fd5a80036ec6291879bf56914436000c6291879bf5693a45010800396e536ec62918795a452000c629187a0a6fd5a450108
  | 8, 1, 5 => 0x36ec6291879bf56914086000dbb18a464f879bf568f280036ec6291879bf6f95a452000dbb18bea91811bf5691480036ec629194e1e6fd5a452000dbb18a461e6fd143c8b080036ec62918795a4e914236000e6b6ec6291879bf568cd80036ec6291879d36fd5a452000dff6ec62916fd5a4507480036ec6291879bf509142c2000dbb18a461e8295a4508d80036ec6315a461e6fd5a452000dbb18a45bf5691f4507480036ec6291879bf6595a452000dbb18a461e6fd5a461148
  | 8, 1, 6 => 0x36ec6291879bf5715a4520000036ec62919e59956914700318a461e6fd5a450f2042000dbb18a461e6fd5a450d780036ec62916fd5a450740420000036ec62c4a461e6fd14700318a461e6fd5a50914042000dbb18a461e6fd5a450c78dbb18a461e6fd5a4b5141d2400dbb59c62918795a4508d800394dbb18a461e6fd5a452000dbb18879bf569141384b800394dbb18a461e56914336000dff6ec621e6fd5a4504e800000dbb18b321e6fd5a451c00dbb18a468c879bf569148
  | 8, 1, 7 => 0x36ec7318a461e6fd5a452000dbb18a461e569424508d80036ec62c4a4681879bf452000dbb4da461e6fd5a4502880036ec62919261e6fd5a4520000036ec6291879bf5690b70036ec6291879bf56914212000dbb18bea916fda25691480036ec62e1a461e6fd5a452000dbb18879bf569141381080036ec6291879bf569143c2000dbb18a461e6fd5a3342880036ec6291879bf6415a452000dbb18a45bf5691413848800000dbb18a461e6fccd2c1faedbb18bea91879bf569149
  | 8, 1, 8 => 0x36ec6291879e86fd5a452000dbb18a461e569140400c80036ec621e6fd5a5211413a000dbb18a461e6fd5a4502080039ac629187a146fd5a452000dbb18a461e6fd5a450cb800394dbb18a461e5693a452000e536ec629187a0a5691480036ec62faa464f6fd5a452000dbb18c0e91879bf56914800000dbb18bea046fd5a451c00dbb18a461e569143c88d800000dbb18a461e6fd7b569c00dbb18a45bf5694845074800000c6291879bf568cd041c00dbb18a461e6fd5a450d98
  | 8, 1, 9 => 0x36ed8f18a461e6fd5a452000dbb18a461e7a5bf450b080036ec6291879bf56914202000dbb18a461e6895a4b514800000dbb18be9bf6895a451c00dbb18a5a91879bf56914800000dbb186fd5a4504e121c000036ec62918795a3348d700000dbb18a464a879bf569c00dbb18a461e6fd7756914800000dbb59a460a6fd5a451c00dbb18a461e6fd7656914800394dbb59c62918795a452389dbb18aea91879bf569149e836ec6291879bf56914336400dbb18aea91879bf569148
  | 8, 1, 10 => 0x36ec62918fe1e6fd5a452000ebb9ac6291879bf5691480036ed0318bea916fd5a452000e276ea461e6fd5a450288003a2dbb18a461e6fd5a452000c6291879e96fd5a45010800000dba91879bf569140a1c00e536ec62918795a450f280036ec6291879bf5691439e000dbb18a461e6fd5a45048800394dbb18a461e5694245236ec629193e1e6fd5a4507490036ec7b18a45bf569141d2000dbb18a4630879bf5691480036ed6318a461e6fd5a452000dbb18a4669879bf569148
  | 8, 1, 11 => 0x36ed9318a461e6fd5a452000dbb18c5291879bf569148003aedff6ea461e6fd5a452000dbb18a461e6fd5a451038dbb18a461e6fd5a450f90a2400dbb18a461e6fd5a450e180036ec6291879bf5795a452000dbb18a464f879bf568f980036ea4681879bf569140a2000dbb18b321e6fd5a53d14800000e536ec62918795a335c00dbb18a461e6fd143e4b080036ec62afa461e6fd5a452000dbb18a4634879bf5691480036ec6291879f96fd5a452000dbb18a461e6fd80569148
  | 8, 1, 12 => 0x36ec6291879bf5691413a36ed0318a461e6fd5a45074900000dbb18bea916fd142c1c00dbb18a4664879bf450b080036ec629187a186fd5a4520000036ec62916fd5a4502d7003aedba91879bf56914042000dbb18a463b879bf5691480036ec6291879bf569141f6000dbb4dc621e6fd5a4504e800318a461e6fd5a450f9042000dbb18a461e6fd5a4505080036ec62918921e6fd5a452000e6b6ec62faa45bf5691480036ed3718a45bf569141d2000dbb18a461e7a55a4508d8
  | 8, 1, 13 => 0xe6b6ec6291879bf569141d2400c6291879bf569140400d800000c62faa45bf56914041c00dbb18beaeea45bf5691480036ec6291879bf56914402000c62919921e6fd5a450108003aedba91879bf56948452000dbb18a461e6fd8e569148003a0dbb18a461e6fd5a33600000291879bf569140400f70036ec6291879bf569140520000036ec6291909bf56914700382dbb18a461e6fd5a452000dbb18a461e569143e48d80036ec62faa45bf569140a2000dbb50c6291879bf569148
  | 8, 1, 14 => 0xdbb18a461e6fda256914236400dbb18a461e6fd142c074800000dbb18bea9156914235c000036ec621e6fd5a4504e70036ec629193e0a6fd5a452000dbb18a46648795a4508d800389dbb18a45bf569141d2000dbb64c6281879bf5691480036eccf18a461e6fd5a452000dbb18a461e851bf568cd800000dbb18a45bf569141d1f6ec62cfa461e6fd5a4502890036ec62cfa461e6fd142c2000dba91879ff6fd5a4502880036ec62dca461e6fd5a452000e536ec6291879e9569148
  | 8, 1, 15 => 0x318a461e6fd5a45074042000c6291879bf569140400e80036ec6291879bf56914092000e536ec62918795a450f980036ec6291879bf5691425e000df76ec6291879bf5691480036ec6291879bf5cd5a452000dba91879bf5694f4502880036ec6291a05bf569141d2000dbb3bc6291879bf5691480036ec6313a461e6fd5a452000dbb18a461e70dbf569148dbb18a461e6fd5a450740a2400e276ec621e6fd5a4504e80036ec62bea461e6fd5a452000c62cfa461e6fd5a450108
  | 8, 2, 0 => 0x3aedba91879bf56914006000e536ec62919921e5691480036ec6291879bf6c55a452000dcf6ec62918795a4508d80036ec62f3a461e6fd5a452000dbb18a464f6fd5a450f28003aedbb18a461e6fd5a336000dbb18a461e569142347480036ea461e6fdac569140a236ec62baa461e6fd5a4b51490036ec6291879ea6fd5a452000dbb18a461e6fd5a4510f80036ec6291879bf5691414e000dbb18b3e918795a4508d800000dbb18a461e56914031c00dbb18a061e6fd5a4504e8
  | 8, 2, 1 => 0x3aee8318a461e6fd5a452000c62919e61e6fd5a4501080036ec62c1a461e6fd5a452000dbb18a45ff6fd5a4507480036ec6291a261e6fd142c2000dbb18a461e6fd5a5591480036ec6291879bf56939452000dbb18a466d879bf5691480036ec6291879e95691439e000dbb18a461e6fd5a4502280036ec6310a461e6fd5a336000dbb18bae1e829bf569148003aedbb4da461e6fd5a452000dbb18a4679879bf450b0800000e536ec62faa455a451c00dbb18a45bf569141d0718
  | 8, 2, 2 => 0xe836ec62919921e6fd5a452400dbb18a461e6fd5a41ccd80036ec6291879bf569142aa000dbb53c6291879bf56914800318a4689879bf569140420000036ec62f3879bf5691470036ec629193e1e6fd9556a000dbb18a461e6fd95450b080036ec6291879bf5691429e000dbb18a461e6fd5a4507380036ec621e7fdbf5691413a000e536ec62cfa461e5691480036ea461e6fd5a4b5140a2000e876ec6291879bf5691480036ec629da461e6fd5a452000dbb3cc6291879bf569148
  | 8, 2, 3 => 0x36ec6291879f76fd5a452000dbb18a461e6fd6d568cd800318a461e6fd5a4501002a000dba9187a046fd5a4502880036ec621e6fd5a53d1413a000dbb18a461e6fd5a5011480036ec6291879bf569143de000c6291879bf6555a4501080036ec62916fd5a53d141d2000dbb18a461e6fd5a450de80036ec62919e61e56914236000dbb18a461e6fd5a450b88003a0dbb18bea916fd5a452000ecbaedba91879bf5691480036ec6291879bf6411441e000e536ec62918795a450748
  | 8, 2, 4 => 0x36ec6291879955691423636ec6291879bf56914234289e836ec62cfa461e6fd5a452400dbb18a461e6fd142c08d80036ec6291879bf6955a4520000036ed2318a461e569147003aee276ea461e6fd5a452000dbb18bea91851bf5691480036ec621e6fd605691413a000dbb18879bf5691413842800375dbb18a461e6fd5a336000dbb18a461e769bf56914800000dbb18b061e6fd5a451c00dbb18a9691879bf56914800000ebb6ea461e6fd5a451c00dbb18a46898795a4508d8
  | 8, 2, 5 => 0x36ec630bbea916fd5a452000e676ec6291879bf5691480036ec6291879bf56924452000c6291879bf5691423410800000dbb18b66918795a451c00003a0dbb18be9bf5691470036ec621e6fdac5691413a000dba91879bf6895a450288003aedba91a061e6fd5a45236ec6291879bf58d5a4507490036ec6291879bf5691430a000dbb18a461e569142348c80036ec6291879f86fd5a452000e276ec6291879bf53d1480036ec62916fdac569141d2000dbb18c4a91879bf569148
  | 8, 2, 6 => 0x3aec6310a461e6fd5a452000dbb18a45bf5692d45074800394dbb18a46898795a452000dbb18b6691a061e5691480036ec6291879bf569141da000dbb18a461e7f5bf5691480036ec6291879bf56938452000c62918821e6fd5a4501080036ec629187a106fd5a452000dbb18a461e6fd5a51d1480036ec6291879bf6655a3360000036ec629193dbf568f270036ea464f879bf569140a2000dcb6ec6291879bf5691480036ed3718b7e918795a452000e536ec62919e61e569148
  | 8, 2, 7 => 0x394dbb18a461e5691442e000dff6ec6291879bf5691480036ed0318a461e6fd48452000dbb18b1291879bf5691480036ec6291879bf5691f452000e536ec6291879955691480036ec62919921e6fd3a452000dbb18a462b8795a4508d80036ec621e6fd5a4b51413a000e536ec6291879bf450b08dbb40c62baa461e6fd5a452400ebb6ec62faa45bf56914800000dbb18a461e7a55a39dc00dbb18a461e7b5bf5691480036ec62918795a4508d22a000e836ec62cf879bf569148
  | 8, 2, 8 => 0x377dbb18a461e6fd5a452000c6291879bf5715a45010800000e6b18a46146fd5a451c00dbb18879bf5691413845800000dbb18a461e7f95a451c00dbb18a46046fd5a4507480036ec6291879bf569142b2000dbb18a461e6fdb056914800395e536ec62918795a452000ebb6ea461e7fdbf5691480036ec62919da1e8515a452000e5318a461e6fd5a4501080036ec6310bea916fd5a452000dbb18a461e6fd5a334b080036ec6291879bf5691412e000dbb18a461e79dbf569148
  | 8, 2, 9 => 0x36ec62faa45bf5691441e0000036ec62c9a461e6fd147dbb18aea91879bf569140a2400dbb18a461e745bf568cd800394dbb18a461e56914236000dbb18aea91879bf450b080036ed0291879bf569140a2000dbb18b7e91879bf568cd800000dc36ea461e6fd5a451c00dbb3ec6291879bf5691480036ec62918f21e6fd5a452000dd36ec6291879bf5691480036ec6291879bf5691417e000dbb1887a046fd5a4504e80036ec6291879bf56914042000dbb18a461e6fd5a4507c8
  | 8, 2, 10 => 0x36ec62918795a4508d212000dbb18a464f6fd5a4507480036ec6291879bf5691441636ec6296a461e6fd5a45028900318aea91879bf569140420000036ec62918795a4500770036ec621e6fda25691413a000e6b6ea461e6fd5a4502880036ec62b5a461e6fd5a452000dbb18a461e6fd5a450b680036ec6291879bf56948452000dbb18a461e6fd5a450d0800394dbb18a461e6fd52452000dbb18a461e6fd5a334c980036ec62916fda2569141d2000ebb6ea461e6fd5a53d148
  | 8, 2, 11 => 0x36ec62baa461e56914236000dbb18a464f879bf568e7800000dba91879bf450b00a1c00dbb18a461e6fdb85691480036ec6291879bf450e72c2000ebb6ea461e6fdac569148003a0dbb18a261e6fd5a452000dbb18a4630879bf450b080036ec624f879bf5691413a000dbb18ae291879bf5691480036ec62cfa461e6fd42452000dbb19c6291879bf5691480036edb718bea916fd5a452000dbb18b9a91879bf5691480036ec62919721e829bf4520000036ec62916fd5a450487
  | 8, 2, 12 => 0x36ec6291879bf450e12c200000291879bf569140a010700000e5318a461e6d95a451c00dbb1ec6291879bf5691480039adbb18a46646fd5a452000c6291879bf5691439c1080036ec6291879bf56945452000dbb18a461e6fd5a4fd1480036ec6291879bf56914266000dbb18a461e7fdbf4b51480036ec6291879c06fd5a452000dbb18a466a879bf5691480036ec629194a1e6fd5a4523a0dbb18a461e6fd5a4508d90036ec62919861e6fd5a452000dbb18bea91879bf568cd8
  | 8, 2, 13 => 0x364c6291879bf56914042000c6291879bf569143841080036ed0318a45bf569141d20000036ea461e569142342870036ec6291879bf53d2d452000dbb18a461e5691439c8d800000e536ec62918795a42dc00dbb18a461e6fdb6568cd800000dbb18ae21e6fd5a451c00dbb18a4645879bf56914800000dbb18b3e1e6fd42451f6ed9318a461e6fd5a450289003aedba91879bf5692d45236ec62919921e6fd5a4505a90036ed9318a461e6fd142c2000dbb18bea916fd99569148
  | 8, 2, 14 => 0x36ec6291879bf569140b2000ebb6ea461e811bf5691480036ec6291879bf62d5a452000e6b6ec62916fd5a4507480036ec62faa45bf569142c2000dbb18a461e6fd142c04e80036ec6291879fe5694f452000dbb4dc6291879bf56914800394dbb18aea918795a452000dbb40c621e6fd5a4504e80036ec6291879bf568cd2fe000e4f6ec6291879bf5691480036ec62916fd5a450741ba000dbb63a4689879bf5691480036ec6291879bf56914006000dbb18a461e6fda6569148
  | 8, 2, 15 => 0x318a461e6fd5a45100042000dbb33c6291879bf450b0800000dbb18a45bf450b01d1c00dbb18a461e6fd5a334c480036ec62b6a4689879bf56a000dbb18beadfa45bf5691480038bdbb18a461e6fd5a452000c6291879bf569141381080039adbb18879bf5691413a000dbb18a461e6fd14400b080036ec630fbea916fd5a452000dbb64c62918795a4508d8dbb18a461e6fd99569141d2400dbb18b7291a261e569148dbb64c6291879bf5691404a400dbb18a461e569143848d8
  | 8, 3, 0 => 0x3aedba9193e1e6fd5a45200000318a45bf569141d01070036ec621e6fd5a4504e0a2000dbb18879c66fd5a4504e80036ec62919f21e6fd5a452000dbb18a461e569142344e800000dbb18879bf450b0139c00dbb18a4687879bf5691480036ec62aba461e6fd5a452000dbb18a461e795bf5691480036eccf18a464f879bf56a000ecb6ec6291879bf56914800000e536ea461e569140a1c00e536ec62918795a450e780036ec62916fd5a450740a2000ebb6ea461e6fda2569148
  | 8, 3, 1 => 0x36ec62dba461e6fd5a452000dbb18bea1e6fd5a450f980036ec6291a061e6fd5a452000dbb33c62918795a4508d80036ec629192a1e851bf56a0000036ec62915691423474700394dbb64c62918795a452000e536ec6314a461e56914800394dbb18a461e56914386000e276ec6291879bf56914800000c621e6fd5a4504e041c00e3f6ec6291879bf5691480036ec62918795a451002360000036ec6291879bf5691470036ec6291879ce6fd5a452000ccf18a461e6fd5a450108
  | 8, 3, 2 => 0xdbb37a461e6fd5a451c00dba9187a146fd5a4502880036ec62faa45bf6d95a452000dbb18a461e6fd5a450a580036ec6291879bf5693a336000e536ec62918795a4504e80036ec629187a0a6fd5a336000dbb18ac691879bf5691480036ec6291879bf56914412000dba91879bf569140a0258003a0dbb18aea1e6fd5a4520000036ec62919161e6fd5a7003a0dba91879bf569140a200000318a461e569140400c70036ec6291879bf5691406a0000036ec621e569142344e7
  | 8, 3, 3 => 0x394dbb33c62918795a452000dbb18a461e6fdab5691480036ec629187a066fd5a45200000394dbb18a455a4507470036ec6291879bf450b029e000dbb2bc6291879bf5691480036ec6291879bf569141e636ec62faa461e6fd5a4507490036ec6291879bf569141c6000dbb18a461e6fd9e569148003aedbb40a461e6fd5a452000dbb18a461e6fd5a45090800394dbb18a461e56914402000dbb59c6291879bf568cd80036ec6291879bf5691403e000dbafab9291879bf569148
  | 8, 3, 4 => 0xebb6ea461e6fd142c1c00e936ec6291879bf5691480036ec62e4a461e6fd5a452000dbb31c6291879bf5691480036ec62fab3e1e6fd5a452000dbb18a461e6fd5a3c8cd800000dbb18a461e6fd87451c00dbb18a46596fd5a5091480036ec6291879e66fd5a452000dbb18a461e805bf5691480036ec6291879bf56942336000dbb18a461e7fdbf56914800000e536ec621e56914139c00ebb9adba91879bf5691480036ec62dfa461e6895a452000dbb18a461e6fd142c0aa8
  | 8, 3, 5 => 0x36ec62faa45bf56914336000e836ec621e6fd5a4504e80036ec6299a45bf569141d2000dbb18a461e6fd605691480036ec4291879bf569140a2000dbb18a461e6fd5a45042800000eba91879bf56914041c000036ec62df879a25691470036ec6293a461e6fd5a452000e836ec62916fd5a4507480036ec6291879bf5694f452000dbb18a45bf58d5a4507480036ec629da461e56914236000dbb18a461e6fd5a5311480036ec6291879bf5694d452000ebb6ea461e6fd5a450288
  | 8, 3, 6 => 0x36ec6291879bf5fd5a452000dbb18a461e6fd5a450f580036ea461e6fd5a451070a20000036ec6291991bf4e91470036ec621e851bf5691413a36ec62faa461e6fd955691490036ec6291879db6fd5a452000dbb18a461e6fd5a45086800000ebb6ea461e56914235c000036ec62b1a461e6fd5a700000dbb18a4660879bf451c00dbb18a461e6fdac5691480036ec6291851bf569141d2000dbb28c6291879bf5691480036ed6f18a461e6fd5a452000dba91a061e829bf569148
  | 8, 3, 7 => 0x36ec6291879bf5bd5a452000dbb59c62faa45bf5691480036ec6291879bf56937452000dbb18a461e6fd5a4b51480037fdbb18a464f879bf56a000dbb18a4688879bf569148dbb18a461e6fd5a450cd1d2400dbb18a461e6fd5a4500380036ec62918795a49114236000dff6ec6291879bf450b080036ec62faa45bf5693a452000dbb18a461e7a5bf568cd80036ec62faa460a6fd5a452000dbb18ac691a061e6fd5a80036ec62cfa461e6fd95452000dbb18a461e6fd5a450058
  | 8, 3, 8 => 0x36ec62919da1e6fd5a452000dbb18a461e6fd5a45045800370dba91879bf569140a2000ebb6ec621e6fd5a4504e80036ec6291879bf568f9336000dbb18b3e91879a656914800374dbb18a461e6fd142c2000dbb18bea916fd5a51914800000ebb94dba918795a451c00ebb6ec62916fd5a4507480036ec6291879bf450b0042000dff18a461e6fd5a4501080036ec6291879bf5a55a45236ec62faa461e6fd5a4508d90036ec6291879bf569142d2000dbb18a461e6fd142c0ac8
  | 8, 3, 9 => 0x36ec6291879bf5692b4520000036ec62e6a45bf5691470039fdbb18a461e6fd5a452000dbb18c421e6fd5a4504e80036ea461e6fd99569140a2000dbb18a461e6fd48450b08dbb18a461e6fd5a4e9141d2400dff6ec62918795a4508d80036ec62faa45bf569143ca000dbb18b4e91879bf5691480036ec62c9a461e6fd5a45236ec629187a0a6fd5a4507490036ec62faa45bf56942452000dbb18a461e6fd5a4509a80036ec629187a046fd5a452000dbb18c42916fd5a450748
  | 8, 3, 10 => 0x36ec62916fd5a451071d2000dbb18a461e6fd5a4a91480036ec62e6a46816fd5a452000ebba0dba91879bf5691480036ec62f387a146fd5a4520000036ec6291985bf5691470036ec6291879bf6895a452000dbb60c6291879bf56914800000dbb18bea916fd5a335c00c6291879bf569484501080036ec62918795a4508d042000dbb18a4664879bf568cd80036ec6291879bf60d5a50a000dbb37a461e6fd5a4b51480036ec62faa45bf6a15a452000dbb18a461e6fd8f569148
  | 8, 3, 11 => 0x36eb7e91879bf569140a2000dbb18a464c879bf56914800394dff6ec62918795a4520000036ecca91879bf5691470036ec62cfa461e6fd5a336000ebb6ea461e851bf5691480036ec6291879bf5690739e000dbb18879bf569141384d80036ec62918795a521142360000036ed3691879ac56914700319c6291879bf56914042000dbb18a468b879bf5691480036ec629193e1e6fd5a452000dbb18879bf5691441c4e80036ea461e6fd5a450b00a2000dbb44c6291879bf569148
  | 8, 3, 12 => 0x36ec9718a461e6fd5a336000dbb18bea917a5bf56914800394dbb18a461e56914042000dbb18a461e6fd5a4b114800000dcf6ec62918795a451c00dbb18a461e6fd5a3347480036ec62cf879bf56942452000ebb6ea461e6fd5a4511280036ec62919c21e6fd5a452000dbb18a461e6fd5a450f880036ec62919ce1e6fd5a452000dbb18a461e789bf5691480036ec6291879bf6cd5a452000dbb4dc62919e61e56914800318a461e701bf56914042000ec7aedba91879bf569148
  | 8, 3, 13 => 0x36ebea91879bf569140a2000d3718a461e6fd5a4501080036ec6291879bf569141ba00000399c6291879bf5691470036ec621e6fd995691413a000dbb18a467387a0a5691480036ed0318a461e6fd5a452000e536ec62918795a5211480036ec62916fd99569141d236ed3718a461e6fd5a4502890036ecce91879bf56914402000ebb6ea461e86dbf56914800000e2718a461e6fd4f451c00dbb4dc6291879bf450b080036ecf718a461e6fd5a452000dbb18a461e6fd5a459148
  | 8, 3, 14 => 0x36ec6291879ce6fd142c2000dba91879bf6d95a4502880036ec6291a261e6fd5a336000dbb18a46616fd5a53d1480036ec621e6fd5a450b013a000dbb4dc62918795a4508d80036ec6291879bf6755a452000dbb48c6310a461e5691480036ec62919e61e6fd5a336000dbb18a45bf569142c07480036ec629187a036fd5a452000e6b6ec6291879bf569148003aedbb10a461e6fd5a4520000036ec6291879bf63d5a70036ec62faa45bf569143e6000dbb59c6291829bf569148
  | 8, 3, 15 => 0xdbb18be9bf569143e5c00dbb18bea916fd5a4502d80036ec62df879bf5691413a000dbb18a461e825bf569148003aedba91879bf5691441e000dbb18a461e6fd5a45008800000dbb4ba461e6fd5a451c00dbb46c6291879bf5691480036ec6291879bf6555a336000e276ec6291879bf450b080036ec62faa46646fd5a452000dbb18a461e6fd5a4502880036ec62dfa45bf569141d2000dbb18a461e719bf5691480036ec62919e5bf6655a4520000036ec6291879bf450b07
  | 8, 4, 0 => 0x394dbb4dc62918795a452000dbb18beacfa45bf5691480036ed9318bea1e6fd5a452000dbb18a461e6fd5a450fc80036ec62916fd5a450741ae000dbb18a461e6fd5a450df8dbb18a4681879bf569140a2400e2718a461e6fd5a450108003a0c6291a261e6fd5a452000dbb18a4681879bf450b08dbb18a461e6fd5a50914236400dbb18a461e6fd5a450be800000c6291879bf56914041c00dbb18bba91879bf5691480036ec629187a126fd5a452000dbb18a465f879bf569148
  | 8, 4, 1 => 0xdbb33a461e6fd5a401c00e136ec6291879bf56914800000dbb18a461e6fd52451c00dbb18bea916fd5a4507480036ec6291729bf569141d236ec62919921e6fd5a4507490036ed8b18a461e6fd5a452000e276ec62918795a4508d80036ec62d6a461e6fd5a452000dbb18a461e6fd142c0a580036ec6291879bf56914222000dbb18a461e6fd5a3348d800000dbb18a461e56914235c00c6291a061e6fd5a4501080036ec6291879bf5691404a0000036ebeae4a45bf569147
  | 8, 4, 2 => 0x36ec629195a1e6fd5a452000dba91879bf5691433428800318a461e6fd5a4501003e000ebb6ea461e6fd995691480036ec62faa45bf569143fa36ec6291879bf569141d06890036ec6291879bf56914372000dbb18a46818795a4508d800000e8318a261e6fd5a451c00dbb2fc6291879bf5691480036ec6291879bf56914286000dbb18a461e6fd7b5693a80036ec62fa879bf5691413a000dbb18a4671879bf5691480036ec629187a086fd5a452000e236ec6291879bf569148
  | 8, 4, 3 => 0x36ec6291879bf6815a452000e536ec6291879bf568cd800000e536ec62918795a451c00dbb18a461e84dbf569148003aedba91a3e1e6fd5a45237fdbb18a461e6fd5a4500990036ec621e6fdb65691413a000dbb18a461e6fd875691480036ec6291879e36fd5a452000dbb18a461e6fd8f5694f80036ec62916fdb6569141d2000dbb18a461e7fdbf450b08dbb18b3e91879bf569141d2400ecb94dbb18a461e56914800000dbb18beacf6fd5a451c00dbb18a461e6fd5a450e48
  | 8, 4, 4 => 0x3aedbadfa461e6fd5a452000dbb18a461e7fd5a4508d80036ec62faa46896fd5a452000dbb4dc62918795a450e7800394dbb18a46818795a452000dba91879bf5693a4502880036ea461e829bf569140a2000dbb18a461e6fd4f450b08003a9dbb18bea916fd5a452000dbb18a461e6fd5a4503680036ec62faa46796fd5a452000dbb18a461e6fd95450e18003aedba91879bf569142c2000dbb18a461e6fd5a334c7800394e276ec62918795a452000c6291879ff6fd5a450108
  | 8, 4, 5 => 0x36ec6291a3a1e6fd5a452000dbb18a4660879bf5691480036ec6291879bf56914096000e836ec6291879bf5691480036ec62baa461e6fd5a336000dbb18a461e6fdac450b08e6b6ec6291879bf56914016400dbb18a461e6fd5a334cb800318a4e91879bf569140420000036ec6291879e85691470036ec62faa45bf6555a452000dbb18a461e6fd635691480036ec6291879bf6255a452000dbb18a461e6fd5a450dd800318a461e6fd5a53d14042000dbb59a461e6fd5a450288
  | 8, 4, 6 => 0x36ec621e6fd5a450cd13a000dbb18b1e91879bf5691480036ec62b6a461e6fd5a452000dbb18a4686879bf5691480036ec629187a146fd5a452000dbb18a45bf569143347480036ea461e6fd5a450f20a2000c6291879bf6b15a4501080036ea461e6fd5a509140a2000dbb18a46646fd5a4e91480036ec62918795a53d14236000dbb18a465e879bf569148ebb6ec6291879bf56914006400dbb18a6691879bf5691480036ec62efa46896fd5a4523a0e276ec6291879bf569149
  | 8, 4, 7 => 0x3a4e536ec62918795a452000dbb18b8e91879bf5691480036ec6291879bf5691439a000dbb18a461e6b15a4508d80036ec629187a076fd5a452000dbb18a4638879bf56914800000dba91879bf568cd0a1c00dbb18a461e6fd5a39ccd80036ec6291879bf5691444a000dbb18a461e6fd2d450b08003aedbafaa461e6fd5a452000e536ec6291879ff5691480036ec62a1a461e6fd5a452000dbb18bea916fd5a4508d80036ec6291879bf5694e452000ec76ec6291879bf569148
  | 8, 4, 8 => 0x394dbb18a461e5694f452000dbb18a45bf5693a450748003b4ebb6ea461e6fd5a452000dbb18a461e86dbf5691480036ec6291829bf569141d2000dbb18a461e6fd5a4500c80036ec62918d21e6fd5a336000c6291879bf5692d4501080036ec621e6fd5a46d1413a000dbb18c2e91879bf569148dbb59c6291879bf56914052400dbb18a461e6fd5a450e080037fdbb18a461e6fd5a41e000dbb18ae21e6fd5a4510780036ec6291879955bd5a452000dbb18a461e56914234868
  | 8, 4, 9 => 0x36ed6718879bf5691413a000dbb18a461e6fd9756914800394dbb18bea916fd5a452000dbb18a461e5692d4508d8dbb18a461e6fd5a4508d1d2400ebb6ec6291879bf5691480036ed6718a45bf569141d2000dbb18879bf5693a4504e800000dbb18a461e6fd95385c00dbb64c6291879bf568cd80036ec629187a046fd142c2000dbb1887a0a6fd5a4504e8003aedba91879bf6d95a452000dbb18a461e809bf5691480036ec629187a176fd5a452000dbb18a461e6fd5a384cd8
  | 8, 4, 10 => 0xdbb58a461e6fd5a451f6ec6291879bf6895a4502890036ea461e6fd5a4502809e000dbb18a465a879bf5691480036ea461e7a5bf569140a2000dbb18a461e865bf5691480036ec6291879f46fd5a452000dbb18a461e6fd5a3344e800000dbb63a461e6fd5a451c00dbb18a461e6fda2450b080036ec6291a361e6fd5a452000e536ec6291879ac5691480036ec6310a461e6fd5a452000dbb18a461e5a55a4508d80036ec62c8a461e6fd5a452000c629187a046fd5a450108
  | 8, 4, 11 => 0x36ec62eba461e6fd5a452000dbb18b5e91879bf56914800000dbb18b72918795a451c00dbb18c0efaa45bf56914800398dbb18a461e6fd5a452000dbb18879bf569143c84e80039edbb18a461e6fd5a4520000036ec6291931bf56914700318a461e6fda256914042000dbb18a461e6fd5a400cd80036ec621e6fd5a5091413a000dbb18a461e8115a4508d80036ec629193e1e6fd142c237fdbb18bea91879bf5691490036ec62916fd5a450f21d2000dbb18a45bf56942450748
  | 8, 4, 12 => 0x36ec62ba879bf569143e6000dba91879bf569143e42880036ec6291879bf5691436e000dbb18a461e6fd5a4504d80036eccf18a461e6fd5a3360000036ec62b6a461e6fd5a700318a464f879bf56914042000e536ec62918795a4b51480036ec6291879bf569284520000036ec62916fd5a3347470036ec62faaea916fd5a452000dbb18a461e6fd5a451078dbb18aea919921e6fd5a4524000036ec62919c1bf569147dbb18aea91879bf56944452400003aee6a91879bf569147
  | 8, 4, 13 => 0xdbb18bae1e6fd5a451c00dbb18a461e6fd98569148dbb18b3ebaa461e6fd5a452400dbb48c6291879bf5691480036ec629193e1e56914236000dbb6dc6291879bf5691480036ec6291879bf56914426000dd76ec6291879bf569148003aedba91879bf56914336000dbb18a461e6fd6d5691480036ec8f18a461e6fd5a452000dbb18a461e6895a4508d80036ec6291879bf569140260000036ec621e6fd5a3344e70036ec62919fe1e6fd5a452000dbb55c6291879bf569148
  | 8, 4, 14 => 0x370dbb18a461e6fd5a452000c6291879bf569164501080036ec62d9a461e6fd5a452000dbb40c6291879bf450b0800000dbafaa45bf569140a1c00dbb18a4659879bf5691480036ea4664879bf569140a2000def6ec6291879bf5691480036ec62faa45bf5691439e000dbb18a461e6fd5a4503b80036ec6291879bf5694b452000e536ec629187a045691480036ec62919821e851bf452000dbb47c6291879bf56914800389c6291879bf5694f452000dbb64a4681879bf569148
  | 8, 4, 15 => 0xdbb18b3e91879bf5691439e400dbb18a461e6fd5a4505a80039bdbb18a461e6fd5a452000dbb18bea916fd5a450e180039adbb18a461e6fd142c2000d0318a461e6fd5a4501080036ec6291879bf56936452000e536ec6291879a25691480036ec62c1879bf5693a452000dbb18a461e6fd995691480036ec62917a5bf569141d2000ebb6ea461e6fd5a4e9148003aedba9187a0a6fd5a452000dbb56c6291879bf569148e836ec6291879bf5692d45276ed0318a461e6fd5a450289
  | 8, 5, 0 => 0x36ea461e6fd5a450740a2000dbb18a461e5692d450e780039ac6291879bf56914042000dbb18a468f879bf56914800394dbb18a464f8795a452000dbb18a461e7a5bf568e780036ed8718a461e6fd5a4520000036ed9281879bf5691470036ec62baa461e6fd5a3e6000dbb18a46426fd5a450f980036ec6291879bf56914076000ebb6ed6691879bf5691480036eb3e91879bf569140a2000dbb18879e96fd5a4504e80036ed9318bea916fd5a452000dbb18a4680879bf569148
  | 8, 5, 1 => 0x36ec6291879fe6fd5a45200000318a461e6fd142c01070036ec630fa461e6fd5a452000dbb18a461e845bf5691480036ec621e6fd5a450f913a000ebb6ea461e6fd5a450f280036ec6291879bf6855a452000ebb6ea461e6fd5a5091480036ec62faa45bf5691413a000dbb18a45bf569143e47480036ec6291879bf450b00a2000dbb18a461e6fd5a4500b80038ddbb18a461e6fd5a452000dbb18a461e6fd5a450b08dff6ec6291879bf56914336400dbb40c62918795a4508d8
  | 8, 5, 2 => 0x36ec6291879bf56914326000dbb18a46646fd5a4507480036ec62a5a461e6fd5a336000003aedba91879bf568cd70036ec6291879d16fd5a452000dbb18aa691879bf5691480036ec62dfa461e6fd5a4520000036ec62ba879bf568f970036ec6291879bf5693e452000dbb18bea916fd5a45100800318a461e6fd5a45028042000dbb18a461e6fd5a450338dbb18a461e6fd5a450e11d24000036ed9318be9bf569147003aedba91879bf56958452000e6b6ec62918795a4508d8
  | 8, 5, 3 => 0x36ec6291879bf5691420e000dbb18a461e6fd5a334c280036ec6291879bf56952452000dbb18a45bf569141d06880036ec6291879bf569141ae000dbb18a461e6fd5a4500780036ea4679879bf569140a2000e536ed0318a461e56914800000dbb18be9bf56914139c00dbb189921e6fd5a4504e80036ec62918795a4508d0a20000039fc6291879bf5691470036ec8718a461e6fd5a452000dbb33c62faa45bf5691480036ec6291879bf569142ee0000036ec6291879142c08d7
  | 8, 5, 4 => 0x36ec6291879fc6fd5a452000dbb18a4685879bf569148e276ec62faa461e6fd5a452400dba91879bf6555a450288dbb18aea91879bf56914236400dbb18b3e1e6fd5a4504e80036ec62faa461e6fd5a452000dbb18a461e729bf5691480039ae536ec62918795a452000dbb18b3e916fd5a45074800000ebba0a461e6fd5a451c00e7f18a4681879bf56914800389dbb18a4664879bf452000dba91a261e6fd5a45028800000c62918795a4508d041c00dbb18a461e6fd142c0a18
  | 8, 5, 5 => 0xe5318a461e56914041c00dbb18a4643879bf56914800394dbb18a461e6fd5a42e000dbb18a461e6fdb65691480037fdbb18a461e6fd5a336000dbb18b6a91879bf5691480036ec62efa461e6fd5a452000ed36ec6291879bf56914800394dbb18a461e569140a23a0dbb40c6291879bf56914900389dbb18b3e91879bf452000dbb18879bf569141d04e800394c6291879bf6d95a452000ebb6ea461e7a5bf56914800000e536ec6291879142c1c00dbb18a461e56914234888
  | 8, 5, 6 => 0xebb6ea461e6fd5a450f98003b3ebb6ea461e6fd5a452000dbb18a461e785bf5691480036ec6291879bf568cd0420000036ec62919721e6fd1470036ec6291879bf569142fe000dbb18a461e6fd5a450d580036ea461e6fd5a4508d0a236ec6291879bf5691439c8d9
  | 9, 0, 0 => 0xdbb18a461e6fd95569148dbb18a4689879bf569148dbb18a4679879bf569148dbb18a461e6fd5a450748dbb18b3e91879bf5691480036ec62faa45bf569147dbb18a4664879bf569148dbb18a461e6fd5a450f98dbb18a461e7a5bf5691480036ec6291879bf568cd7dbb18a461e6fd5a450f28dbb18a461e6fd5a509148dbb59c6291879bf569148dbb18a461e6fd5a4e9148dbb18a461e829bf569148dbb18a461e6fd5a450cd8
  | 9, 0, 1 => 0xdbb18a461e6fd5a521148dbb18a461e6fd5a450108dff6ec6291879bf569148003aedba91879bf5691470036ec621e6fd5a4504e7dbb33c6291879bf5691480036ec62916fd5a450747dbb18a461e6fd5a451008dbb18a461e6fd5a4504e8dbb64c6291879bf569148dbb18a461e6fd5a450e180036ea461e6fd5a450287dbb18a461e6fd5a450e78dbb18aea91879bf569148e536ec6291879bf569148dbb18a461e6fd5a4508d8
  | 9, 0, 2 => 0x318a461e6fd5a450107dbb18a461e6fd5a4502880036ec6291879bf450b07e6b6ec6291879bf569148dbb40c6291879bf569148dbb18a464f879bf569148dbb18a461e6fda2569148dbb18a461e811bf569148dbb18a461e6fd5a4b5148dbb18a461e6fdac569148dbb18a461e6fd5a53d148dbb18a461e7fdbf569148dbb18a4681879bf569148e276ec6291879bf5691480036ec6291879bf569147dbb4dc6291879bf569148
  | 9, 0, 3 => 0xdbb18a461e6fdb6569148dbb18bea91879bf569148dbb18b7e91879bf569148dbb18a461e6fd5a450b08dbb18a461e6fd99569148dbb18a461e6fd5a451078dbb18c4291879bf569148ebb6ec6291879bf569148dbb18a461e851bf569148e836ec6291879bf56914800394dbb18a461e5691470036ec62918795a4508d7
  | 10, 0, 0 => 0x36ec6291879bf569147
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 64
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
  | 0, 0 => 0x3ffc3ff87ff01ff80f0000ffffffffffffffffffff0000fffffc0007fff00007ff0000ffffffffffffffffffff0000fffffc0000000fffffff0000ffffffffffffffffffff0000000003ffffffffffffff00000000000007fff00007ff
  | 0, 1 => 0xfffffc000000000000000000000003fffffff00000000000000003fff8000ffff8000000ffc003c007800fe007f00000f03f803f007e001f878e00000f3c7038e071cf1c607d0000f0c38fc71f8e30e39f8200000fc07fc0ff81ffe07871
  | 0, 2 => 0xf000003ffffffffffffff000f0000003ff87ff01ff80f00ff000003ffffffffffffff00ff0000000007fff00007ff00ff000003ffffffffffffff00ff0000000000000fffffff00ff000000000000000007ff0000ffffffffffffffffffff
  | 0, 3 => 0xff000003c71ffff0e39fff00ff000003ffffffffffffff00ff000003c71f8e30e39f8200ff000003fffffffffff87f00ff000003ffffffffffffff00ff000003c0ff81ffe0787100ff0000003ffffff01fffff000f003ffc3ff87ff01ff80f
  | 0, 4 => 0xff000000000000000000000000000003fffffffffff8000000000003fffffff00000000000000003fff8000ffff80000f0ffc003c007800fe007f000f0000003c007800fe007f000000000003f007e001f878e000000000038e071cf1c607d
  | 0, 5 => 0xfffffffffc0007fff00007fffffffffffc0000000ffffffffffffffffc000000000007ff00ffffffffffffffffffffff00fffffffc0000000000000000ff0fc07fffffffffffffff00ff003fffffffffffffffff00ff000003ffffffffffffff
  | 0, 6 => 0xfffffffffc0000000fffffffffff0fc07c0000000fe078710f0f003ffc3ff87ff01ff80f0f0f003ffc3ff87ff01ff80f0f0f003ffc000000001ff80ffffffffffffffffffffffffffffffffffc0007fff00007fffffffffffc0000000fffffff
  | 0, 7 => 0xf3c700000000f1c607dfffff0c38fc71f8e30e39f82fffff0c38fc71f8e30e39f82fffffffffc0000000ffffffffffff0c38c00000000e39f82fffffffffc0000000fe07fffffff0fc07fc0ff81ffe07871ffff0fc07fc0ff81ffe07871
  | 0, 8 => 0xf0f0ffc003c007800fe007f0f0f0ffc003c007800fe007f0f0f0ffc0000000000fe007f00000f03f803f007e001f878e0000f03f803f007e001f878e0000f03f80000000001f878e00000f3c7038e071cf1c607d00000f3c7038e071cf1c607d
  | 0, 9 => 0xffff000003fffffff0000000fffffffffc0000000fffffffffff00000000000000000000ff00fffffc00000000000000ff00fffffc000000000000000000000003fff8000ffff8000000000003fff8000ffff80000000000000000000ffff800
  | 0, 10 => 0xf0f003ffc3ff87ff01ff80f0fff003ffc0007fff00007ff0f0f003ffc3ff87ff01ff80f0f0f003ffc00007ff000000fffffffffffffffffffffffffffff00000000000000000000ff00fffffffffffff0000000ffffffffffffffffffffffff
  | 0, 11 => 0xfffff0c38c00078e30000782fffffffffc000781f00007ffffff0fc07fc0ff81ffe07871ffff0fc07fc0ff81ffe07871fffffffffc0007fff00007ffffff0fc07c000781f0000071fffffffffc00007ff00007ff0fff003fffffffffffffffff
  | 0, 12 => 0xf3c7038e071cf1c607d00000f3c7038e071cf1c607d00000f3c70000071c000007dfffffffffc00078e300007fffffff0c38fc71f8e30e39f82fffff0c38c0007fff00007fffffff0c38fc71f8e30e39f82fffffffffc0007fff00007ff
  | 0, 13 => 0x3fffffff000000000000000000007fff0000000f0f0ffc003c007800fe007f0f0f0ffc003c007800fe007f0f0f0ffc000000780000007f00000f03f803f007e001f878e0000f03f803f007e001f878e0000f03f8000007e0000078e
  | 0, 14 => 0xff00fffffffff8000ffff800ffffffffffffffffffffffffffff000003fff8000ffff800fffffffffc0007fff00007ffffff00000000000000000000ff00fffffc00000000000000ff00fffffc000000000000000000000003fffffff0000000
  | 0, 15 => 0xfff00007fffffffffffffff0f0f003ffc3ff87ff01ff80f0f0f00007c00f801f0007801fffffffffc0007ffffffffff00000000000007fffffff800fffffffffc0007fff0e39fffffffffffffffffffffffffffffff00000000000000000000
  | 1, 0 => 0x3ff8000ffff80000000000003ff800001ff8000000003ff03fe07fc01fe00f0000003f803f007e001f800e0000003c7038e071c01c600d0fff00038fffffffffffffff0f0f003ffc3ff87ff01ff80f0f0f00038c07180e30039802
  | 1, 1 => 0xf0fffc003c007800fe007f00f0f003fffffffffffffffff0f0f003ffc3ff87ff01ff80f0f0f000000000000000000000f00fffffc000000000000000f00003ffc000000000000000000003f803ff87ff01f800e00000000003ff87ff0000000
  | 1, 2 => 0xfffffffffc3ff87ffffffffff0f0ffc0003ff87fffe007f0ffff0ffffc3ff87ffffff87f0fff003fffffffffffffffff0ff0003fffc007800fe007f00fff003ffffffffff0ffff8f0fff003ffc3ffffff01fffff0f0fffffffffffffffffffff
  | 1, 3 => 0xfffff0c38fc01f8e30e01f82fffff0c38fc01f8030e39f82ffff0fc07fc01f803fe07871fffff0c38fc71f8e30e39f82ffff0fc07fc0ff81ffe07871ffff00c00fc01f8030e01800fffffffffc3ffffff01ffffff0f0ffc0003fff80001ffff0
  | 1, 4 => 0x3c0f8000fe07800f0f0ffc003c007800fe007f0f0f00fc003c007800fe0007000000f3c7000e071cf00607d00000f3c7000e001cf1c607d00000f3c7038e071cf1c607d00000f007000e001cf006071ffff00fffffffffff0fff80f
  | 1, 5 => 0xffff0fc003c007800fe00070ffff00000000000000000000ff00fffffc00000000000000ff000fc07c000000000000000000000003fffffff00000000000000003c0ff81f00000000000000003c0f8000ffff8000000000003fff8000ffff800
  | 1, 6 => 0xf03f83c0ff81f01f878effff0fc07fffffffffffffffff000fc07c3f007e001f878efffffffffffffffffffffffffffff03f803f007e001f878effff0ffffffffffffffff87fffff0fc07fffffffffffffffffff0fc07fc0ff81ffe07871
  | 1, 7 => 0xf0038007000e00038782ffff0ffffffffffffffff87fff000ffffc00000000000000f0f00fff83ff07fe0fff807effffffffffc0ffffffe07fff0000000003c0fffff00000000000f03f83c0f87e0fe07f8effffffffffc0ff81ffffffff
  | 1, 8 => 0x3c71f8e300000000000000003c718000ffff8000000000003fff8000ffff8000000000003c7180000e39800f0f0ffc003c007800fe007f0f0f0f0c003c0078000e007800000f03f8007000e001f878e0000f03f803f007e001f878e
  | 1, 9 => 0xffff0f3c7038e071cf1c607dfffff0fffffffffff0ffff8ffffff0c38fc71f8e30e39f82fffff0c003c0078000e00780ffff00000000000000000000ff00fffffc00000000000000ff00f0c38c000000000000000000000003fffffff0000000
  | 1, 10 => 0xffffffffffc71ffff0e39fff00000f3c73c71871c0e3987dffffffffffc71f8e3fffffff00000f3c73c71f8e3f1c607dfffff0c38fffffffffffffffff00f0c38c38e071cf1c607dfffff0c38fc71ffff0e39fffffffffffffffffffffffffff
  | 1, 11 => 0x3c00000000000000000000000000380070000000000000000000380000001c0000000000000000000000000000ffffffc3ffc7ff8fffe3fff30000ff03f007e00fcf03e7f3fffff0fffffffffff0ffff8ff0f0f0fc73f8e7f1c0fc678d
  | 1, 12 => 0xf00000000000f00007000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000f000000ffff00fc0ff81ff030fc180c0000003c00380070001c000c000000000000000000000000
  | 1, 13 => 0x38e0000000000000000f3c003800700f1c007c0f0f0f038c07180e3f03987200000f007000e001cf00607100000f3c70000071cf00007d00000f3c700000000f1c607d00f00f0003c007800fe007f00000ffc003c007800fe007f0
  | 1, 14 => 0xf000038e0000f1c60700000003c0038e0700f1c600cfffff0c38c38e78e3f1c6782000000000038e0000ffff800000000000038e0000f1c6000000000000000000000000000000000000000000000000000
  | 1, 15 => 0x38e071cf1c600000000f000038e071cf0000700000003c0038e071c01c000cfffff0c38c38e071c0e39f8200000f3c7038e071c000007d000000000038e071c0000000000000000000000000000000
  | 2, 0 => 0xf3c7038e071c000000000000f3c7038e0000f1c600000000f3c700000000f00007000000f3c70380070001c000c00ff0f3c73c71f8e30e39f820000fffffc0000000000000000000f3c7000000000000000
  | 2, 1 => 0x38e071c000000000000f000038e0000f1c6070000000000038e0000f1c600000000f3c003800700f1c007c00000f00000000000f0000700000000000000000000000000000003c00380070001c000c0000f0c38fc71f8e30e39f82
  | 2, 2 => 0xff000003ffffffffffffff0000ffffffffffffffffffff00000f3ffc3ff87fff1ff87f00000f3c7038e071cf1c607d00000f3c700000000f00007000000f3c700000000000000000000f000038e071cf0000700000003c0038e071c01c000c
  | 2, 3 => 0xfffffffffc38e7ffff1c67fffffffffffc0007fff00007fffffffffffc38e7fff00007ff000000000038e7fff0000000fffffffffc38e071cffffffffffffffffc0000000fffffff00000f3c7038e071cffff87d00ff0f3c73ffffffffffffff
  | 2, 4 => 0xffff0fc07fc0ff81ffe07871ffff0fc07ff8fff1ffe078710fff0f3fffffffffffffffff0f0f0f3ffc3ff87fff1ff87f0f0f003ffc3ff87ff01ff80f00000f3c703ff87fff1c607d00000f3c703ff871cf1ff87d00000f3ff03fe07fcf1fe07f
  | 2, 5 => 0xf0f00003c007800fe007f00000ffc003c007800fe007f00000f00000000000000007800000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000ffff0ffc7ff8fff1fffc787d
  | 2, 6 => 0x3f0000000000000000f03c00380070001c078c0000f0038007000e000387820f0ff0007c00f801f0007f81fffffffffc0007fff00007ff0000f03f8000007e0000078e0000f03f80000000001f878e00fff00003ffffffffffffff
  | 2, 7 => 0xf000003f0000001f87800000003c003f0070001f800cffff0fc07c3f0781f01f8071fffffffffc3f00000fffffff00000000003f00000ffff80000000000003f0000001f8000000000000000000000000000000000000000000000000000
  | 2, 8 => 0x3f007e001f80000000f000003f007e000007800000003c003f007e001c000cffff0fc07c3f007e0fe0787100000000003f007e00000000000000000000000000000000000000000000000000000000
  | 2, 9 => 0xf03f803f007e000000000000f03f803f0000001f80000000f03f80000000000007800000f03f80380070001c000c00fff03f83c0ff81ffe078710000fffffc000000000000000000f03f8000000000000000
  | 2, 10 => 0xf000003f007e0000078000000000003f007e000000000000f000003f0000001f878000000000003f0000001f80000000f03c00380070001c078c0000f00000000000000007800000003c00380070001c000c00000fc07fc0ff81ffe07871
  | 2, 11 => 0xfffffffffc0000000fffffff00fff03f83ffffffffffffff00ff000003ffffffffffffff0000ffffffffffffffffffff0000f03ffc3ff87ff01fff8f0000f03f803f007e001f878e0000f03f80000000000007800000f03f8000000000000000
  | 2, 12 => 0xf03f803ff87ff01f878e0f0f003ffc3ff87ff01ff80f0000f03f803ff87e001fff8e0000f03ff03fe07fc01fe78ffffffffffc3f07fff01f87fffffffffffc0007fff00007fffffffffffc3f07fff00007fffffffffffc3f007e0fffffff
  | 2, 13 => 0xff00000000000f0007f00000f0000000000000000780fffff0ff8fff1ffe30ff9f8efffff0c38fc71f8e30e39f82fffff0c38fff1ffe30e39f82fffff0c38fff1f8e30ff9f820f0ff03ffc3ff87ff01fff8f0f0f003ffc3ff87ff01ff80f
  | 2, 14 => 0x3fe0000f1fe0000000ff3f803f007e0f1f87fe0000f03f803f007e001f878e0000f03f803f007e001f878e0000ff3c7038e071cf1c67fd00000f3c7038e071cf1c607d00000f3c7038e071cf1c607d00000f3c7038e071cf1c607d
  | 2, 15 => 0xf03f803fe07e0f1fe78e0000f03f803f007e001f878e0000f03f803f007e001f878e0000f03f803fe07e001f878e00000f3c703fe071cf1fe07d00000f3c7038e071cf1c607d00000f3c7038e071cf1c607d00000f3c703fe071cf1c607d
  | 3, 0 => 0xf03f803fe07fc01f878e0000f00000000000000007800000f03f803f007e001f878e0000f03f803f007e001f878e00000f3c703fe07fcf1c607d00000f3c7038e071cf1c607d00000f3c7038e071cf1c607d00000000003fe07fc0000000
  | 3, 1 => 0xf3c7038e071cf1c607d0000000000000000000000000000ff3ff03f007e001f878e0000f03f803f007e001f878e0000ff3ff038e071cf1c607d00000f3c7038e071cf1c607d0000ff3ff00000000000000000000f3c703fe07fcf1fe07d
  | 3, 2 => 0x3c00000000000000000ff3ff03fe07fcf1fe7ff0000f03f803fe07fc01f878e00000f3c703fe07fcf1c607d00000f3c703fe071cf1fe07d0000ff00000000000f0007f00000f03f803f007e001f878e
  | 3, 3 => 0xff0003c000000fe007f00000f00003c000000fe0078000000f0003c000000fe000700f0f003fffc0007fffe0000f0000000003c000000ffff8000000ffc003c007800fe007f00000000003c000000fe00000000000000000000000000000
  | 3, 4 => 0xff0003c007800f0007f00000f00003c007800000078000000f0003c007800f0000700f0f003fffc00780001ff80f0000ffc003c007800fe007f00000000003c0078000000000000000000000000000000000000000000000000000000000
  | 3, 5 => 0xf00fffc0003ff87ff01ff80ff000fffffc00000000000000f000ffc003c007800fe007f0f000ffc00000000000000000f000000000000000000000000000f00003c007800fe0078000000f0003c007800fe000700000000003c007800fe00000
  | 3, 6 => 0xf0f0003ffc3ff87ff01ff80ff0f000000000000000000000f000ffc003c0078000000780f000ffc003c0078000000000f000ffc003c000000fe00000f000ffc0000000000f0007f0f000ffc00000000000000780f000ffc0000000000f000070
  | 3, 7 => 0xf0f0ffc003c007800fe007f0f0f0ffc00000000000000000f0f0f00003c0078000000780f0f0000003c0078000000000f0f0000003c000000fe00000f0f0ff00000000000f0007f0f0f0f0000000000000000780f0f00f00000000000f000070
  | 3, 8 => 0x3c007fff0000000ffffffffffc007800fffffffffffffc003c007800fe007f0ffffffc07fc007800fe07ff1f0ffffc003fffffffffffffff0ffffc003c007800fe007f0f0ff000003fffffffffffffff0f0ffffffffffffffffffff
  | 3, 9 => 0xfff0ffc38fc007800fe007f0ffffffc07fc0ff81ffe07ff1ffffffc003c007800fe007f0fff0ffc07fc007800fe007f0ffffffc00fc01f803fe01ff0ffffffffffc007ffffe007ffffffffc003c007800fe007f0ffffffffffc007fff00007ff
  | 3, 10 => 0xf3c73f8e071cffc607d00000f3c7038e071cf1c607d00000f3c7038e071cf1c607d0000000003f8e0000ffc6000f0f0fffc03f807f00ffc07fcf0f0ffc003c007800fe007f0ffffffc38fc71f8e3fe39ff2ffffffc003c007800fe007f0
  | 3, 11 => 0xf0f0ffc003c007800fe007f000000f3c73f8e7f1cf1c607d00000f3c7038e071cf1c607d00000f3c7038e071cf1c607d0000000003f8e7f1c0000000f0f0ffc003f8e7800ffc67f0f0f0ffc003c007800fe007f0f0f0ffc003c007800fe007f0
  | 3, 12 => 0xf0f00f3c7038e071cf1c607df0f000000000000000000000f0f0fffc73c007800fe007f0f0f0ffc003c007800fe007f0f000fffc7038e071cf1c607df000fffc7000000000000000f0f0ffc003f8e7f1cfe007f0f0f0ffc003c007800fe007f0
  | 3, 13 => 0xf0f0ffc003c007800fe007f0f0f0ffc003c007800fe007f00000f03f83ff007e0fff878e0000f03f803f007e001f878e0000f03f803f007e001f878e0000000003ff00000fff8000f0f0fffc73f8e7f1cffc67fdf0f0ffc003c007800fe007f0
  | 3, 14 => 0xf0f0ffc003ff07fe0fe007f0f0f0ffc003c007800fe007f0f0f0ffc003c007800fe007f00000f03f83ff07fe001f878e0000f03f803f007e001f878e0000f03f803f007e001f878e0000000003ff07fe00000000f0f0ffc003ff07800fff87f0
  | 3, 15 => 0xf0f0ffff83ff07fe0fff87fef0f0ffc003c007800fe007f0f0f0f03f803f007e001f878ef0f000000000000000000000f0f0ffff83c007800fe007f0f0f0ffc003c007800fe007f0f000ffff803f007e001f878ef000ffff8000000000000000
  | 4, 0 => 0x3fff800001f80000000000003fff8000f1c6000fffffffffffff800000007ff0000000003fff80000000000000000000000000000000000000000000000000000000000f0f0fffff3ffe7ffcfffe7fff0f0ffc003c007800fe007f0
  | 4, 1 => 0x3c7180000e3980000ff0000000007fff00007ff00000000000000000ffff8000000ffffffffffffffffffff0000fffffc000000000000000000000000000000000000000000000000000000000000000000000003fff8000fe00000
  | 4, 2 => 0x38e0000f1c60000000fffffc0007fff00007ff00000000000000000ffff8000000000000000000000000000000000003fff800000000000000000003c000000fe0000000000000003f0000001f8000000000000038e0000f1c6000
  | 4, 3 => 0x3fffffffffff8000000000003fff8000ffff8000000000003c000000fe0000000000000003f0000001f80000000000000000000000000000000000003fff800000000000000000003c000000fe0000000000000003f0000001f8000
  | 4, 4 => 0xfffffffffffff8000ffffffffffffffffc0000000ffffffffffffffffc0000000fffffff00ff000003ffffffffffffff00ff000003ffffffffffffff0000000003fffffffffff8000000000003fff871cffff87d0000ffffffffffffffffffff
  | 4, 5 => 0xffff0fc07fc0ff81ffe07871ffff0fc07fc0ff81ffe078710000000003ffff81fffff8000fff003fffffffffffffffff0f0f003ffffff87ffffff80f0f0f003ffc3ff87ff01ff80f0f0f003ffc3ff87ff01ff80f0000000003fff87ffffff800
  | 4, 6 => 0x3fff8000ffff8000000000003fff8700ffff8000000000003fff8000ffff800fffff0c38fffff8e3fffff82fffff0c38fc71f8e30e39f82fffff0c38fc71f8e30e39f820000000003ffff8e3ffff800ffff0fc07fffff81fffff871
  | 4, 7 => 0xf3c73fff871cf1c607d00000f3c7038e071cf1c607d00000f3c7038e071cf1c607d0000000003fff871c000000000000f0003fff8000ffff8700000000003fff8000ffff8000000000003fff8000ffff8000000003c03fff8700ffff80c
  | 4, 8 => 0x3fff8000ffff80000000f3c703fe071cf1fe07d00000f3c7038e071cf1c607d00000f3c7038e071cf1c607d00000f3c70000000000000000000000003fff871cffff8000000000003fff8000ffff8000000000003fff8000ffff800
  | 4, 9 => 0xf3c73fff871cffff87d00000f3c7038e071cf1c607d0000000003fff871cffff8000000000003fff8000ffff80000000f3c703fe071cf1fe07d00000f3c7038e071cf1c607d00000000000000000000000000000f3c73fff8000ffff800
  | 4, 10 => 0x3fff8000ffff8000000f03f83fff87e001f878e0000f03f803f007e001f878e0000f03f803f007e001f878e0000000003fff87e000000000000f00003fff8000fffff800000000003fff8000ffff8000000000003fff8000ffff800
  | 4, 11 => 0xf03f83fff8000ffff8000000000003fff8000ffff8000000f03f803f007e001f878e0000f03f803f007e001f878e0000f03f80000000000000000000000003fff87e0ffff8000000000003fff8000ffff800
  | 4, 12 => 0xf03f803f007e001f878e00000f3c7038e071cf1c607d0000000003fff87fcffff8000000f03f83fff87e0fffff8e0000f03f803f007e001f878e0000000003fff87e0ffff8000000000003fff8000ffff8000000f03f803f007e001f878e
  | 4, 13 => 0x3fff8000ffff8000000000003fff8000ffff800f0f0ffc003ffff800fe007f0f0f0ffc003c007800fe007f0f0f0ffc003c007800fe007f00000000003ffff80000000000000ff3ff3fff87fcfffffff0000000003fff8000ffff800
  | 4, 14 => 0xf0f0000003fff8000ffff800f0f0ffc003c007800fe007f0f0f000000000000000000000f000ffc003fff8000ffff800f0f0ffc003c007800fe007f0f0f0ffc003c007800fe007f0f000ffc000000000000000000000000003ffff800ffff800
  | 4, 15 => 0xf0f0ffff83fffffe0ffffffef0f0ffc003c007800fe007f00000000003fffffe0ffff800f0f0fffc73fffff1cffffffdf0f0ffc003c007800fe007f00000000003fffff1cffff800f0f0ffc003ffff800ffffff0f0f0ffc003c007800fe007f0
  | 5, 0 => 0x3c007800000000000000000003f007e00000000000000000038e071c000000000ff0000000000000fffffff0000ffffffffffffffffffff0000fffffc00000000000000000000000000000000000000000000000000000000000000
  | 5, 1 => 0x3fff800000000000000000003c007800000000000000000003f007e00000000000000000038e071c00000000000fffffc0000000fffffff0000000000000000000000000000000003fff80000000000
  | 5, 2 => 0xfffffffffc0007fff00007ff00ff000003ffffffffffffff00ff000003ffffffffffffff00ff000003fffffff00007ff0000ffffffffffffffffffff0000000003ffffffffffffff0000000003fffffff00000000000000003c0078000000000
  | 5, 3 => 0xffff0fc07fc0ff81ffe078710fff003fffffffffffffffff0f0f003ffffffffff01ff80f0f0f003ffc3ff87ff01ff80f0f0f003ffc3ff87ff01ff80f0000000003fffffff01ff800fffffffffffffffff00007fffffffffffc0007fff00007ff
  | 5, 4 => 0x3fffffff01c00000000000003fffffff0000000fffff0c38ffffffff0e39f82fffff0c38fc71f8e30e39f82fffff0c38fc71f8e30e39f820000000003fffffff0e39800ffff0fc07fffffffffe07871ffff0fc07fc0ff81ffe07871
  | 5, 5 => 0xf3c70000000000000000000000003ffffffff1c60000000000003fffffff00000000000000003fffffff000000000000f0003ffffffff0000700000000003fffffff00000000000003c03fffffff01c000c0000000003fffffff0000000
  | 5, 6 => 0xf3c703fe07fcf1c607d00000f3c7038e071cf1c607d00000000000000000000000000000f3c73fffffff00000000000000003fffffff000000000000f3c703fe07fcf1c607d00000f3c7038e071cf1c607d00000f3c7038e071cf1c607d
  | 5, 7 => 0x3fffffff00000000000f00003fffffff00007800000000003fffffff00000000000000003fffffff000000000ff0f3c73ffffffffffffff00000f3c73ffffffff1c607d00000f3c7038e071cf1c607d0000000003fffffff0000000
  | 5, 8 => 0xf03f83fffffff00000000000000003fffffff00000000000f03f803fe07fc01f878e0000f03f803f007e001f878e0000f03f803f007e001f878e0000f03f80000000000000000000000003fffffff01f80000000000003fffffff0000000
  | 5, 9 => 0xf03f83fffffff01f878e0000f03f803f007e001f878e0000000003fffffff01f80000000000003fffffff00000000000f00003c00780000007800000f03f803fe07fc01f878e0000f03f803f007e001f878e000000000000000000000000
  | 5, 10 => 0xf000ffc000000000000000000000000003ffffffffe000000000000003fffffff00000000000000003fffffff00000000000ff3ff3ffffffff1fe7ff0000000003fffffff00000000000f03f803f007e001f878e00000f3c7038e071cf1c607d
  | 5, 11 => 0xf0f0ffc003ffffffffe007f0f0f0ffc003c007800fe007f0f0f0000003fffffff0000000f0f0ffc003c007800fe007f0f0f000000000000000000000f000ffc003fffffff0000000f0f0ffc003c007800fe007f0f0f0ffc003c007800fe007f0
  | 5, 12 => 0x3fff871cffff8000000000003fff8000ffff8000000000003fff8000ffff800000000000000000000000000f0f0ffff83ffffffffff87fef0f0ffc003c007800fe007f0f0f0fffc73fffffffffc67fdf0f0ffc003c007800fe007f0
  | 5, 13 => 0x3fff8000ffff8000000000000000000000000000000000003fffffff01f80000000000003fffffff0e398000000000003fffffff00000000000000003fffffff00000000000000003ffff800ffff8000000000003fff87e0ffff800
  | 5, 14 => 0x3fff8000ffff80000000000003f007e001f80000000000000000000000000000000000003fffffff01f80000000000003fffffff00000000000000003ffff800ffff8000000000003fff87e0ffff8000000000003fff871cffff800
  | 5, 15 => 0xf3c7038e071cf1c607d00000f3c7038e071cf1c607d00000f3c70000000000000000f0f003ffffffffffffff80f00ff000003ffffffffffffff0000000003fffffffffff8000000000003fffffff01f80000000000003fffffff0000000
  | 6, 0 => 0x3fff8000ffff8000000f03f803f007e001f878e0000f03f803f007e001f878e0000f03f800000000000000000000f3c73fffffffffff87d0000000003fffffffffff8000000000003fffffff00000000000000003fff8000ffff800
  | 6, 1 => 0xf0f0ffc003fffffffffffff0f0f0ffc003c007800fe007f0f0f0ffc003c007800fe007f0f000ffc000000000000000000000f03f83ffffffffffff8e0000f03f803f007e001f878e0000000003fffffffffff8000000000003fffffff0000000
  | 6, 2 => 0xff0000000000000000000000ff0000000000000000000000ff0000000000000000000000ff00ffc00000000000000000ff00f03f8000000000000000ff000f3c7000000000000000ff00000003ffffffffffffffff0000000000000000000000
  | 6, 3 => 0xff0f003ffc3ff87ff01ff80ffffffffffc0007fff00007fffffffffffc00000000000000fffffffffc0000000ffffffffffffffffc00000000000000fffffffffc000000000007ffff00ffffffffffffffffffffff00fffffc00000000000000
  | 6, 4 => 0xff00fffffc00000000000000ff00fffffc00000000000000ffffffffffc71f8e30e39f82fffffffffc00000000000000ffffffffffc0ff81ffe07871fffffffffc00000000000000ff0ffffffc3ff87ff01ff80fff0ffffffc00000000000000
  | 6, 5 => 0xff00fffffc38e071c0000000ff00fffffc00000000000000ff00fffffc38e0000f1c6000ff00fffffc00000000000000ff00fffffc0000000f000070ff00fffffc00000000000000ff00fffffc00000000000000ff00fffffc380070001c000c
  | 6, 6 => 0xff00fffffc00000000000780ff00fffffc00000000000000ff00fffffc00000000000000ff00fffffc00000000000000ff00fffffc38e071cf1c607dff00fffffc00000000000000ff000f3c7038e071cf1c607dff0000000000000000000000
  | 6, 7 => 0xff00fffffc00000000000780ff00fffffc00000000000000ff00f03f803f007e001f878eff0000000000000000000000ff00fffffc3f007e00000000ff00fffffc00000000000000ff00fffffc3f0000001f8000ff00fffffc00000000000000
  | 6, 8 => 0xfff000000000000000000000ff00ffffffc0078000000000ff00fffffc00000000000000ff00ffffffc000000fe00000ff00fffffc00000000000000ff00fffffc3fe07fcf1fe7ffff00fffffc00000000000000ff00fffffc3f007e001f878e
  | 6, 9 => 0xfff0fffffc00000000000000fff0ffc003c007800fe007f0fff0ffffffc007800fe007f0fff0fffffc00000000000780fff0fffffc00000000000000fff0ffc003c007800fe007f0fff0ffc003c007800fe007f0fff0ffc003c007800fe007f0
  | 6, 10 => 0xff00000003fff8000ffff800ff0000000000000000000000ff00fffffffff80000000000ff00fffffc00000000000000fff0ffffffff07fe0fff87fefff0fffffc00000000000000fff0ffc003c007800fe007f0fff0fffffff8e7f1cffc67fd
  | 6, 11 => 0xfff0fffffc00000000000000fff0ffc003c007800fe007f0ff00fffffffff87e0fffff8eff00fffffc00000000000000ff00fffffffff871cffff87dff00fffffc00000000000000ff00fffffffff8000ffff800ff00fffffc00000000000000
  | 6, 12 => 0xff00fffffc00000000000000ff00ffffffffffffff1c607dff00fffffc00000000000000ff00fffffffffffff0000000ff00fffffc00000000000000ff00000003fffffff0000000ff0000000000000000000000fff0ffffffffff800ffffff0
  | 6, 13 => 0xffff0000000007fff00007ffffff00000000000000000000ff00fffffffffffffffff800ff00fffffc00000000000000fff0ffffffffffffffe007f0fff0fffffc00000000000000fff0ffc003c007800fe007f0ff00fffffffffffff01f878e
  | 6, 14 => 0xffff003c00380070001c000cffff00000000000000000000fffff0c38fc71f8e30e39f82ffff0fc07fc0ff81ffe07871ffff003ffc3ff87ff01ff80ffffffffffc0007fff00007fffffffffffc0000000fffffffffff000003ffffffffffffff
  | 6, 15 => 0xffff0f3c7038e071cf1c607dffff0f3c7000000000000000ffff00000038e071c0000000ffff00000000000000000000ffff00000038e0000f1c6000ffff00000000000000000000ffff0f00000000000f000070ffff00000000000000000000
  | 7, 0 => 0xffff0000003f007e001f8000ffff0000003f007e00000000ffff00000000000000000000ffff0000003f0000001f8000ffff00000000000000000000fffff0000000000000000780ffff00000000000000000000ffff00000000000000000000
  | 7, 1 => 0xffff000003c0078000000000ffff00000000000000000000ffff000003c000000fe00000ffff00000000000000000000ffffff3ff03fe07fcf1fe7ffffffff00000000000f0007f0fffff03f803f007e001f878efffff03f8000000000000000
  | 7, 2 => 0xffff00000000000000000000ffffffff83ff07fe0fff87fefffffffc73f8e7f1cffc67fdffffffc003c007800fe007f0ffffffc00000000000000000ffff0f0003c007800fe00070ffff000003c007800fe00000fffff00003c0078000000780
  | 7, 3 => 0xffff00000000000000000000ffffffc003ffff800ffffff0ffffffc003c007800fe007f0fffff03f83fff87e0fffff8effff0f3c73fff871cffff87dffff000003fff8000ffff800ffff00000000000000000000ffff000003fff80000000000
  | 7, 4 => 0xffff000003c0078000000000ffff00000038e071c0000000ffff00000000000000000000ffffffc003ffffffffe007f0ffffffc003c007800fe007f0fffff03f83fffffff01f878effff0f3c73ffffffff1c607dffff000003fffffff0000000
  | 7, 5 => 0xfffffffffc38e071cf1c607dfffffffffc00000000000000ffffffc003c007800fe007f0fffff03f803f007e001f878efffff03f8000000000000000ffff0f3c7038e071cf1c607dffff000003fffffffffff800ffff000003fffffff0000000
  | 7, 6 => 0xfffffffffffffffff0000000fffffffffffff8000ffff800ffffffffffc007800fe007f0fffffffffc3f007e001f878efffffffffc00000000000780
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x19bc124824900928000000559528c923b6d32483b400005595280003b6d00002b40000334c94c92192476dabb40000334c94000000056da9940000110400c92192432483b40000000000c92192432483b40000000000000192400002b4
  | 0, 1 => 0x77ddbd124a24944928000000449129db6bb6d20002200000224895db6800076da900000077c401c92392476483b40000711d809b0136012d83940000171c305860b0c70c20b4000060c18d830b0610618b00000006c03d406a80d6402820
  | 0, 2 => 0xf000000edb1db6336d3bf000f0000002490492012500b00bb000000c925db632487ff00bb0000000005db600006ff0077000000c921924bb6d7ff007700000000000009b6d5df0033000000000000000004df000077ddbddb6bb6d76dabb4
  | 0, 3 => 0xff0000028515db60a297ff00ee000002cd359a63a697b600ee00000285150a20a2970200df00000264b4c96a92506b00dd000002c9b5936ba4d3f500dd00000240b4816a80506100bf0000002495db601256ff000f0019bc36d86db01b780b
  | 0, 4 => 0xff0000022494492892544b00cc000002edb5db6bb6d3200088000002edb5db620002200044000002edb0000bb6d10000f077c403c927924fe487f400f0000002c925924ba487f40022000000ad015a0136879e001100000068a0d14b1440fd
  | 0, 5 => 0x3333ddb7680003b6d00006ff3333bb6ed4000000056daddf3333992640000000000004df00ff77ddbfffffffffffffff00ff77ddbf36de6dbcdb7c4b00ff06c03fedffdbfff6ffff00ff0019befffdfffbbfffff00ff000002edb5db6bb6d7ff
  | 0, 6 => 0x55553b4cd40000000dedf9d555550a40540000000cc07841070f002ad4249049201b780b0707003bfc124824901b780b0707002ad4000000001b780b33ff992642edb5db6bb6d7ff33bb9926400005db600006ff337799264000000009b6d5df
  | 0, 7 => 0x11111b2c500000000d1c60dd66eea0428685150a20e39f026666e0c38d830b0610e39f026666b34e9400000005efbd966666a0428400000000e39d0277779b66540000000cc07cdf55dd0a405640b4816ec0786155550ec07d406a80dec07861
  | 0, 8 => 0x70f0bb4402c925924fe487f47070ffc401c923924fe487f47070bb44000000000de485d42222b12e80ad015a013f879e2222f13f809b0136013f879e2222b12e80000000013f859e11111b2c5068a0d14f1c60fd11111f3c705860b0cf1c60fd
  | 0, 9 => 0x7777ccb369db6bb6da92566b7777bb6ed40000000dfffddf77778822400000000892544b7700fffffd124a24944928007700bb6ed4000000044928004444224896edb0000ffff9004444224895db68000ffff90044442248940000000dfff900
  | 0, 10 => 0xb0f00336824906db012500b0bbb0033680005fff00006ff0b0b003bfc12486db009280b0b0b00336800006db000000b77ffbb6ed6edb5db6fffffff77ff8822422494492892544b7788bb6ed6edb5db66492a207777fffffddb6bb6dfffffff
  | 0, 11 => 0xaaaac0830800070e30000602bbbb9da668000681f00004ff99dd0c806a40b681fa80506199990ec07d406e81f640286199995d95680007b7f00002f599990c8068000681f00000613b3b99376800006db00004df0bff00336aedb5fffbb6d7ff
  | 0, 12 => 0x11111d346068a0f1cb1440fd11111f3c705860f1c70c20fd11111d34600000f1c00000fdbbbbd9a74800070e300006dfaaeec0830a85170e30a29702aabbc083080007df700006ffaaaae0c38d830f0e30618f02aaaad597280007bef00006b6
  | 0, 13 => 0x8888449129db6ffff200022088884491280007fff0000220b0f0dd8402c927924ba487f4b0b0ffc401c92792476487f4b0b0dd8400000792400006f42222d13700ad017e0136879e2222f13f809b017e012d879e2222d1370000017e0000069e
  | 0, 14 => 0xbb44ddb76aedb2249bb6d100bbbbfffffddb6ffff76dafffbbbbaa6ad5db6c49276dad4bbbbbddb7680007fff00006ffbbbb8822400004492000044bbb00fffffd124a2494492800bb00ddb76800022490000000888844912aedb7fff2000220
  | 0, 15 => 0xdff00007eedfddbfbb6ffff0d0d0019fc12d825b00978010d0d00007c00d801b0007801fffffffffc0007fffdffffffcccc66d9bc0007fffdfffb20fffffdf7ec0007fff0e39fffbbffddb76aedb7fffbb6d7ffbbff8822422494492892544b
  | 1, 0 => 0x444422489436d8000dfff900040400089436d800001b78000303003bf036c06d801b600b0202003b8036006c001b000a010100387030c061801860090eff00038eefbddf7bb7dfff0e0e001bbc16582cb00b38020e0e00038c06180c30031802
  | 1, 1 => 0xf0f77e641edb3db6776d3bf0f0f003bfcfff9fff33ffbbf0f0f003bfc36d86db01b780b0f0f0022402490492012500b0f0077fffd124a24944928000f00003bfc124824900928000a0a003ba836d86db01b000a080800112836d86db0000000
  | 1, 2 => 0x7f7fbb7ffc36d86dbdfffddf7878bb552836d86dbde485d45f5f0a7bfc36d86dbcdb784b0fff003bfefffdfffbbfffff0ff0003bfedb6db6dbadaff40fef003bfeb7dd6fb0bbff0b0fbf003bfc36ddfff01b7eff0f0f77fffdfffbfff77ffbbf
  | 1, 3 => 0xeeeec0c30f001f0e30c01e02eeeea0c28f001e0030e39d02dddd0ac05f001e003cc07841cccc60c18f831f0630e19b00cccc06c03f407e80f6c03820cccc00c00f001e0030c01800bfbfddbffc36dffff01b7effb4b4dd8c9436df92401b7ef4
  | 1, 4 => 0x444402401740f8000ec07800d0d07fc403c927924fe483f4d0d00ec0034026804ec0006011111f347040e0f1ce0060fd11111f2c7040e081cf1c60fd11111f1c7058e0b1cf0c60f511110e007040e081ce006061cfcf00fbff36de6db0db780b
  | 1, 5 => 0xdddd0ec04340b6816ec05061dddd08004200940128805041dd007fddfd124a2494492800dd000ec07d004a0094402800888844912bdbffb7f2000220888804802b40fe81f2000020444422489740f8000ffff9004444224897dbf8000fedf900
  | 1, 6 => 0xaaaab5aeab40fe81f33f85beddff0ec07fedffdbfff6ffffdd220ec07dad4b5a9576af9edddd7fddffdbffb7ffedfbf5dddd791dc29b953729add3d5dddd0ed9ff52fea5fec97861dddd0ec07fc9ff93ffe4fbf5dddd0ec07f40fe81fec07861
  | 1, 7 => 0x2222e0038087010e00238702dfdf0efbff76feedfedb786bdf000efbfd124a2494492800d2d20efb837626ec4edb006affffdff77f40fffffec07eff888844912b40fffff20002206666d3771740f97e0ec07e9effffbfeeff40fe81fffffdff
  | 1, 8 => 0x888840810b871f0e3000020044442248978718000dfff9004444224897df780007efb900444420408787180000e39900e0e0f7c403c9279247e487b4e0e0e0c00381070200e087002222f12f8087010e013f879e2222f11f809f013e012f8796
  | 1, 9 => 0xeeee971e325c74b8e78e34b6eeeee0dbbf975f2eb0ebbf02eeeee0c38f871f0e30e39f02eeeee0c20385170a20e29702eeee80020204140820821402ee00f7dfbd124a2494492800ee00e0c38d020a0410410800888844912bdf7fbef2000220
  | 1, 10 => 0xfffffdf7ef871ffff0e39fff55553d74e78718f1c0e399fdfffffbefdf871f0e3dffffdf99995bad5b871f0e3d1c62ddeeffe0c38fefbfdf7bf7dfffee11e0c38d6aaad55b5548fdeeffe0c38f871fdf70e39fffeeeef7dfbfdf7fbef7efbfb6
  | 1, 11 => 0x113c00100020000800000000001000380070000000000000000800380000011c0000000011040008001001040094ffffeec3ffc7ff8ffee3ff633333ee03f0c7e18fce23e763efefe0fbffb7df6fb0fbff0be1e1e0f873b1c76380f8e709
  | 1, 12 => 0x10101f04004820904f0400f410100800000000000800004010001f04000000000400000000000400004820904200002000000200004820000f040000cccc11fc0f381e7031dc189c0000113c00380070011c009c000000200020004000100008
  | 1, 13 => 0x78e0000200000010101f3c007820f04f1c00fc1e1e1f078c4e389c7f0718f611111f047048e091cf0460f511111f34604820f1cf0400fd11111f2c504820904f1c60fd10f01f0402c925924fa487f410107fc401c923924f6483f4
  | 1, 14 => 0x410201040208000000010101f0c1078e0904f1c60f40000133c1078e0700f1c609caaaac28b1878e70e3f1c6602444422489478e0000ffff900000002081078e0000f1c6000000000000020800008104000000002081010400004082000
  | 1, 15 => 0x110008204000000000000000000006183078e0f1cf1c602010101f142078e0f1cf0400f40000153c2078e0f1c31c00bc6666a452a478e0f1c2e39d2211111d346078e0f1c20000fd000004102078e0f1c2000020000000000020804100000000
  | 2, 0 => 0x11110820402080410810404911001f3c7078e0f1c608202011001f3c7078e0208f1c600011101f3c705860b0cf0c20f411001f3c70384070851c209c11ee1f3c7295552aa4aab70211007ffdfd124a249449280011001f3c7010402084082000
  | 2, 1 => 0x11110c306078e0f1ca10406911111f2c5078e0d14f1c60fd11110a285078e0410f1c604911111f3c4078a0f14f1c40fd11111f244068a0d14f1440fd11111d244068a0d14b1440fd1111193c40388071091c40dd111168e1cda38b471871cb49
  | 2, 2 => 0x11ff082042edb5db6bb6d7ff11117ffdfdfbebf7df7debfd11111f3dfc7ae8f5df1d68fd11111f3c7078e0f1cf1c60fd11111f3c7078e0f1cf1c60fd11111f3c7030c0618c18604911111f346078e0f1cf1440fd11111d3c6078e0f1cb1c40fd
  | 2, 3 => 0xbbbbdfbf7878e7ffff1c66ffbbbbddb7682087fff81046ffbbbbddb76878e7fff20006ff888844912878e7fff20002207777bf7ef478e0f1cffffdff7777bb6ed42080410dfffddf55553f7cf478e0f1cffff9fd11ff1f3c72fdf5fbefbef7ff
  | 2, 4 => 0xdddd0ee07f60fec1fed07869dddd0ed07f78fef1fec078611fff1f3ffefffdffffbfffff1f1f1f3ffc7ef8fdff1f78ff1f1f083bfc36d86db81b784b19191f3d787ef8fdff1c60fd15151f3cf47ef8f1cf1f78fd13131f3ff07ee0fdcf1f60ff
  | 2, 5 => 0x20f0f10402c925924ba487f42020f7c401c92392476487b42020f10400890112012487942020800000000000000004002000f1040000000000000000000040000089011200000200000020000089000001248100dddd1ffc7f78fef1ffdc78fd
  | 2, 6 => 0xbf0000000000002020f13c00b90172013c879c2222f107808f011e012787962d2df1047c89d913b124ff95bbbbfdb7688907fff12487ff2222f1370089017e0124879e2222f12e80890112013f879e20fff10402edb5db6bb6d7ff
  | 2, 7 => 0x2020f10c80bf0112013f87940000313c80bf0070013f819c99992c88e8bf0681f13f81617777bb6ed4bf00000dfffddf4444224894bf00000dfff9000000200880bf0000013f8100000000000024000000120000000020088012000000090000
  | 2, 8 => 0x2200802200000000000000000000601980bf017e013f83002020f11500bf017e012487940000513d00bf017e011c029c55554a5154bf017e0cc07a410000401100bf017e00000200000000000024004800000000000040110012002400000000
  | 2, 9 => 0x22228022002400480012040a2200f13f80bf017e000902002200f13f80bf0024013f81002220f13f809b0136012d87942200f13f803a0074011d009c22ddf13f8252b4a56a8950612200f7ffbd124a24944928002200f13f8012002400090000
  | 2, 10 => 0x2222f13700bf017e0136879e2222c03300bf017e0012060a2222f12e80bf015a013f879e2222a02a80bf0048013f850a2222f13e00bd017a013e879e2222f12600ad015a0136879e2222913e003c0078011e049e222286e23d646ac8d6522c2a
  | 2, 11 => 0x7777bb6ed42400480dfffddf22fff13f82ffb5ff6bbfd7ff22ff802202edb5db6bb6d7ff2222f7ffbdff6bfed77fafbe2222f13fbcbf497e913faf9e2222f13f80bf017e013f879e2222f13f80bf017e013f879e2222f13f8036006c001b040a
  | 2, 12 => 0x2a2af13fa8bfd97fb13f879e0f0f403bfcbfd97fb01b7a0b2626f13f94bfd97e013fff9e2323f13ff0bfc17f813fe79fbbbbfdbfe8bf07fff13f87ffbbbbddb7682407fff01206ffbbbbddb768bf07fff00006ff7777fb7fd4bf017e0dffffdf
  | 2, 13 => 0x3030ff0400c921924f2487f42020f50400c92192432487b4eeeef1ff8fbf1f7e31ff9f9eeeeee0e38fa71f4e30f39f0aeeeee0d38fbf1f7e30e39f02eeeee0cb8fbf1f0e31ff9f022f2ff13ffcbfd97fb13fff9f2f2f803bfc36d86db01b7c0b
  | 2, 14 => 0x220890ffe0000f3fe1003232ff3f80ff21fe4f3f87fe3232f93f80bf017e093f87de2222f53f80ff21fe433f87be3131ff3c70f9e1f3cf3ce7fd31319f3c7078e0f1cf1c64fd11115f3c70f9e1f3cf1c62fd11113f3c70f9e0f1cf3ce1fd
  | 2, 15 => 0x2222f33f90ffe17e0f3fe79e2222f13f80bf817e093fc79e2222f33f90bf417e053fa79e2222f13f80ffe17e033f879e11113f3cf0ffe0f1cf3fe1fd11111f3c707ce0f1cf1e60fd11113f3cf07ae0f1cf1d60fd11111f3c70ffe0f1cf1c60fd
  | 3, 0 => 0x2222f53fa0ffe1ffc33f87be2222f52600eda1db433687be2222f13f80bf817f013f879e2222f53fa0bf417e813f879e11115f3d70ffe1ffcf1c62fd11111f3c707ce0f9cf1c60fd11115f3d707ae0f5cf1c60fd0000441120ffe1ffc2000220
  | 3, 1 => 0x33339f3e707ce0f9cf1e64ff33338822402480490812444b3322ff3ff0bf417e853fa79e3322f93fc0bf017e013f879e3311ff3ff07ae0f5cf1d60fd33119f3e7078e0f1cf1c60fd3300ff3ff01240248409200011117f3df0ffe1ffcf3fe3fd
  | 3, 2 => 0x4000224001000000044000000000000003c92000020000003333ff3ff0ffe1ffcf3fe7ff3333fd3fe0ffe1ffcb3fc7ff3333df3f70ffe1ffcf1e66ff3333bf3ef0ffe0f9cf3fe5ff3333ff2640eda1db4f36c7ff3333f93fc0bf817f093fc7df
  | 3, 3 => 0x7070ff4403c921924fe487f46060f34403c921120fe4879450503f4403c920904fe481f44b4b22736bc9206dbfe4810b4444224897c920000ffff900404077c403c923924fe483b44040224003c920000fe48100404000000200000008800000
  | 3, 4 => 0xb0b0ff8403c927924f2487f4a0a0f58403c92792432487b490905f8403c927924f0402f4878744aad7c92792421b7a2b808077c403c92792476483b48080448003c9279242000220808000000200040000000000800044800100020000000000
  | 3, 5 => 0xf00fffc4012492492452500bf000ffddbd124a2494492800f000ffc401c92392476483b4f000ffc40100020004400000f00088000000000000000000e0e0f7c403c927924fe487b4d0d07fc403c927924fe483f4c0c066c003c927924fe48320
  | 3, 6 => 0xf0f08819be124c2498892c40f0f088000200040008800440f0a0ffc403c92792476487b4f080ffc403c9279246400220f040ffc403c922000fe48100f030ffc401c923924f6487f4f020ffc40189031205648794f010ffc4014822904f4400f4
  | 3, 7 => 0xf0f0ffc403c927924fe487f4f0f0ffc4030006000cc00440f0f0fd8403c927924ba487f4f0f0cc8003c927924a800660f0f0aa4003c924000fe48540f0f0ff0402c925924fa487f4f0f0f9040289051209a487d4f0f09f04024824904f8404f4
  | 3, 8 => 0x888844912bc927fff2000220f7f7ffeed7c927924ffffffff7f7ffe643c927924ff6d7fff5f5ffc457c927924fe4fff5f0ffffc403edb7db6ff6d7fff0ffffc403edb7db6ff6d7fff0ff880002edb5db6bb6d7fff0f0ffddbfdb6fb6dfedaff4
  | 3, 9 => 0xfef0ffc78fcb2f965fe58ff4fdfdffc47fc9ff93ffe4fff5fdfdffc443c9b7936fe4d7f5fdf0ffc47fc96f92dfe4aff4fcfcffc40fc93f927fe49ff4fbfbfff76bc927ffffe487fffbfbffe643c927db6fe487ffbbbbddb76bc927fff20006ff
  | 3, 10 => 0x51513f7c73f9e0f1cffce1fd51511f3c7278e0f1cf9c60fd51113f7c7178e0f1cf5c60fd4040224813f9e0000ffce100f0f0fffc03f927f24ffc87fcf0f0ffe403e927d24ff487fcfefeffc78fcf3f9e7fe79ff6fefeffc603cd379a6fe697f6
  | 3, 11 => 0xf0f0ffd423d967b2cfe487f491915fbc73f9e7f3cf1c62fd91911f3c7278e4f1cf1c60fd91115fbc7178e2f1cf1c60fd8080449023f9e7f3c2000220f0f0ffcc13f9e7924ffce7f4f0f0ffc403e9a7924ff4c7f4f0f0ffcc13d967924feca7f4
  | 3, 12 => 0xf1f19f3c7278e4f1cf9c64fdf1f188204220844108904449f1f0fffc73d967b2cfeca7f4f1f0ffe443c927924fe487f4f111fffc7178e2f1cf5c60fdf100fffc7110422084482000f0f0ffd423f9e7f3cfe487f4f0f0ffc403e9a7d34fe487f4
  | 3, 13 => 0xf0f0ffc403ed27924ff687f4f0f0ffcc83db27924fed87f46262f37f83ff217e0fff879e6262f13f82bf017e09bf879e6222f37f81bf017e057f879e4040224883ff20000fff8100f1f1fffc73f9e7f3cffce7fdf1f1ffe443e9a7d34ff4c7fd
  | 3, 14 => 0xf0f0ffd503ff27fe4fe487f4f0f0ffc403ed27da4fe487f4f0f0ffd503db27b64fe487f4a2a2f5bf83ff27fe433f87bea2a2f13f82bf057e013f879ea222f5bf81bf037e013f879e8080449103ff27fe42000220f0f0ffcc83ff27924fff87f4
  | 3, 15 => 0xf2f2ffff83ff27fe4fff87fef2f2ffe603ed27da4ff687fef2f2f93f82bf057e09bf87def2f28822022404480892044af2f0ffff83db27b64fed87f4f2f0ffe603c927924fe487f4f222ffff81bf037e057f879ef200ffff8112022404490000
  | 4, 0 => 0x200883fff800033f81000000020813fff8000f1c60003333992643fff800020004df0000000003fff80002000000000000000224900000000000000000000112480000000000f3f3fffff3ffe7ffcfffe7fff3f3ffe643eda7db4ff6c7ff
  | 4, 1 => 0x444422489797580004ebb90044bb224895124ddb64492eff44442248951248000dfff900440077ddbddb6bb6d76dabb4440077ddbd124a24944928004400224895124800044928004400000000000000000000004040224003fff8000fe48100
  | 4, 2 => 0x44440208127cf0000f9e7000444455952a2493b6d89252b444442248962490000dfff9004444000002249000089250004400224897fff800064928004440224897db68000feda9004400224895bf4800057fa90044002248957ae8000f5d6800
  | 4, 3 => 0x444466d9bffffbb6dffffb204444224897fff8000ffff9004444224897fff8000ffff9004444224897bfd8000dfff900444422489736d8000cdb78004444000003fff8000a9250004444224003edb0000ff6d1004444200882bf900009bfd100
  | 4, 4 => 0x7777bb6ed7fff8000ffffddf7777bb6ed62490000dfffddf7777bb6ed51248000dfffddf44ff224897fffddb6fffffff44ff000002edb5db6bb6d7ff44cc224897fffddb6ffffb204455224897fff8d14ffff9fd444477ddbffffbb6dffffbb4
  | 4, 5 => 0xdddd0ec07f64fe81fed27861dddd2ec8ff52fe81fec97861cccc26c8bffffe81fffff9204fff227bfffffdffffffffff4f4f227bfffff86dbffff90b4f4f003bfe36d86db89b780b4f0f227bfd36d86db45b780b4c4c2259bffff86dbffff900
  | 4, 6 => 0x4444226897fff8400ffff9084444225897fff8700ffff9004444334c97fff8100ffff994eeeee2cb9fffff0e3fffff02eeeee0c38fa79f0e38f3df02eeeee2cb9f975f0e34ebbf02cccc62c99fffff0e3ffffb00dddd2ec8fffffe81fffff961
  | 4, 7 => 0x11111f3c73fff8f1cf1c60fd11111f3c727cf0f1cf1c60fd11111f3c717ae8f1cf1c60fd0000041023fff8f1c200002054543f4c97fff8904ffff9f454542a4897fff8000ffff9404444264897fff8904ffff9204444337c97fff8700ffff99c
  | 4, 8 => 0x55442a68d7fff8000ffff90055113f7cf5ffe8f1cf7fe9fd55113f7cf57ae8f1cf5d68fd55111f3c7078e0f1cf1c60fd55003f7cf51248208449280044442658b7fff8f1cffff9204444224897fff8410ffff90044442658b7fff8208ffff900
  | 4, 9 => 0x55553f7cf7fff8f1cffff9fd55553f7cf77ef8f1cfdf78fd55552e78f7fff8f1cffff96955552a68d7fff8410ffff94955553f3cf2fff0f1cfbff1fd55551f3c727cf0f1cf9e70fd55550820422490410892504955443f7cf7fff8208ffff900
  | 4, 10 => 0x4444625997fff8240ffff9002222f13f83fff97e033f879e2222f13f82bf917e013f879e2222f13f81bf497e013f879e0000401103fff97e020002006464f34c97fff9120fffff946464a24897fff8000ffffd004444624897fff9120ffffb00
  | 4, 11 => 0x66668022022490480892540a6644f37f97fff8240ffff9006644a26a97fff8000ffff9006622f37f95bf497e057faf9e6622f13f80bf017e013f879e6600f37f95124824044928004444625997fff97e0ffffb004444224897fff8480ffff900
  | 4, 12 => 0x7777f93fc2bf917f09bfd7df77779f3e727cf0f9cf9e74ff44446659b7fff9ffcffffb206666f37f97fff97e0fffff9e6666f37f97bfd97e0dffff9e6666e27b97fff97e0fffff0a6666a26a97fff8480ffffd0a6666f13f82bf917e09bfd79e
  | 4, 13 => 0xc4c4224897fffc000ffff900c44466c897fffa000ffff900f0f0ffc403ffff924fe487f4f0f0ffc403edb7924fe487f4f0f0ffc403db6f924fe487f48080448003ffff92420002207777ff7ff7fff9ffcfffffff7777aa6ad7fff8490ffffd4b
  | 4, 14 => 0xf4f4aa4897fffc000ffffd40f4f4ffc403edb7924ff6d7f4f4f488000224940008925440f444ffcc97fffa000ffff900f4f0ffcc97db6f924fedaff4f4f0ffc403c927924fe487f4f400ffcc95124a0004492800c4c466c897ffff924ffffb20
  | 4, 15 => 0xf6f6ffff97fffffe4ffffffef6f6ffe603edb7da4ff6d7fec4c466d997fffffe4ffffb20f5f5fffcf7fffff3cffffffdf5f5ffe443edb7d34ff6d7fdc4c466d8b7fffff3cffffb20f4f4ffcc97ffff924ffffff4f4f4ffcc97ffff924ffffff4
  | 5, 0 => 0x888044912bdb6fb6d20002208800449129bf4b7e9000020088004491297aeaf5d20000208877449129124a2499b6d5df880077ddbddb6bb6d76dabb4880077ddbd124a24944928008800449129124a2490000000880000000000000000000000
  | 5, 1 => 0x888844912b36de6db00000008888000003fffc49220000008888448003edb7db620002208888401102bf957f2000020088880410227cf4f9e20000208888334c96249449256da994888800000224944920000000880044912bfffa2492000000
  | 5, 2 => 0xbbbbddb769124ffff00006ff88ff44912bfffffffbb6d7ff88ff000002edb5db6bb6d7ff88bb44912bfffffff20006ff888877ddbffffffff76dabb4888844912bfffffff32483b4888844912bfffffff2000220888844912bfffffff2000220
  | 5, 3 => 0xdddd4ed17f52fea5fec078618fff44bbfffffffffbbfffff8f8f44bbfffffffff21b7a2b8f8f003bfe36dc6db01b780b8f0f44bbfd36da6db01b780b8c8c4499bffffffff21b7a20bbbbddb76bfffffff20006ffbbbbddb76a2497fff00006ff
  | 5, 4 => 0x888844992bfffffff31c0220888855952bfffffff30402b4eeeee4d3affffffff2e39f22eeeee0c38fa79f4f30e39f02eeeee4d3af975f2eb0e39f02cccc64d1affffffff2e39b20dddd4ed17ffffffffec07a61dddd0ec07f64fec9fec07861
  | 5, 5 => 0x99005fbd79124a2494082000888846993bffffffff1c6220888844912bfffffffa104220888846993bfffffff608222098985f952bffffffff0402f498984c912bfffffffa000260888855bd2bfffffff31c02bc888844b12bfffffff2100228
  | 5, 6 => 0x99995f3d72fff5ffef1c62fd99991f3c727cf4f9ef1c60fd99990820422494492810404999885fbd7bfffffff608222099884cb16bfffffff200022099115fbd79ffebffdf1c62fd99115fbd797aeaf5df1c60fd99111f3c7078e0f1cf1c60fd
  | 5, 7 => 0x88886499abfffffff2090220a8a8f5952bfffffff32487b4a8a8c4912bfffffff2000620888864912bfffffff324832099ff5fbd7bffffffffbef7ff99995fbd7bffffffff1c62fd99995fbd7b7efefdff1c60fd99994cb16bfffffffa104269
  | 5, 8 => 0xaa88f5bfabfffffff2090220aa88c4b32bfffffff2000220aa22f5bfa9ffebffd33f87beaa22f5bfa9bf4b7e913f879eaa22f13f80bf017e013f879eaa00f5bfa9124a249009000088886499abfffffff33f8320888844912bfffffff2120220
  | 5, 9 => 0xaaaaf5bfabfffffff33f87beaaaaf5bfabbfdf7fb13f879eaaaae4bbabfffffff33f872aaaaac4b32bfffffff212062aaaaaf5a603edb7db633687beaaaaf53fa2fff5ffe33f87beaaaaf13f82bf957f213f879eaaaa8022022494492012040a
  | 5, 10 => 0xf800ffd529124a2494400000c8c866d12bffffffffe48320c8c844912bfffffffa800220c88866d12bfffffff6400220bbbbffbffbffffffff3fe7ffbbbbccb36bfffffffa12466bbbbbf93fc2bf957f293fc7dfbbbb9f3e727cf4f9ef1e64ff
  | 5, 11 => 0xf8f8ffd52bffffffffe487f4f8f8ffd52bffffffffe487f4f8f8cc912bfffffffa800660f8f8ffc403edb7db6fe487f4f8f888000224944928800440f888ffd52bfffffff6400220f8f0ffd52bdb6fb6dfe487f4f8f0ffc403c927924fe487f4
  | 5, 12 => 0xcc4466d9bffffaf5dffff920cc4466d9bffffa249ffff900cc44224897fff8000ffff900cc0066d9bd124a2494492800fafaffffabffffffffff87fefafaffe603edb7db6ff687fef9f9fffd7bfffffffffce7fdf9f9ffe443edb7db6ff4c7fd
  | 5, 13 => 0xcccc224897fffc492ffff900cccc00000224944928925000cc8866d9bffffffff77fab20cccc66d9bffffffff6ebbb20cc8866d9bffffffff6492a20cc8844912bfffffff2000220ccc466d9bfffffb6dffffb20cc4466d9bffffb7e9ffffb00
  | 5, 14 => 0xcccc66d9bffffe6dbffff900cccc66d9bfbfdf7fbdfffb00cccc66d9bf36de6dbcdb7800cccc6499abfffffffbbfd320cccc44912bfffffffa925220cccc66c897ffffdb6ffffb20cccc625997fffd7f2ffffb00cccc2658b7fffcf9effff920
  | 5, 15 => 0xdddd1f3c727cf4f9ef9e70fddd117ffdfd7aeaf5df5d68fddd007ffdfd124a2494492800cfcf66fbfffffffffffffb2bccff66d9bfffffffffffffffcccc66d9bffffffffffffb20cccc66d9bffffffffffffb20cccc66d9bffffffffedb7a20
  | 6, 0 => 0xeeeea26a97fffc492ffffd0aeeeef13f82bf957f29bfd79eee22f7ffbdbf4b7e957faf9eee00f7ffbd124a2494492800dddd7ffdfffffffffffffbfddddd6ef9fffffffffffffb69dddd4cb16bfffffffa925269dddd2a68d7fffc492ffff949
  | 6, 1 => 0xfcfcffddbffffffffffffff4fcfcffc403edb7db6ff6d7f4fcf0ffddbfdb6fb6dfedaff4fc00ffddbd124a2494492800eeeef7ffbfffffffffffffbeeeeef7ffbfbfdf7fbdffff9eeeeee6fbbfffffffffffff2aeeeec4b32bfffffffa92562a
  | 6, 2 => 0xff00eefbfd124a2494492800ff00ccb369124a2490000000ff00aa6ad512480004492800ff00ffe64100020004400000ff00f93fc012002400090000ff009f3e7010402084082000ff00882240c92192432483b4ff0088224000000000000000
  | 6, 3 => 0xff0f883bfc36d86db01b780bffbbfffffd124ffff4492effffbbfffffd124e6db4492c4bff77fffffd124a249dfffddfff77fffffd124a249cdb7c4bff33fffffd124a2494492cdfff00fffffddb6bb6d76dabb4ff00fffffd124a2494492800
  | 6, 4 => 0xff00fffffd324a6494592808ff00fffffd1a4a34954d2894ffeeffffff975f2eb4ebbf02ffeeffffff165e2cb4cb3c02ffddffffff52fea5fec97861ffddffffff12de25bcc97841ff0ffffffd36da6db45b780bff0ffffffd36da6db45b780b
  | 6, 5 => 0xff00fffffd7aeaf5d6492820ff00fffffd32ca6594492800ff00fffffd7aea249f5d6800ff00fffffd32ca249c596800ff10fffffd5a6ab4df4d28f4ff10fffffd124a249c492840ff00fffffd5a6ab4d6492820ff00fffffd3a4a74955d289c
  | 6, 6 => 0xff20fffffd9b4b36956daf94ff20fffffd124a2494492c00ff00fffffd9b4b3694492a00ff00fffffd9b4a24956da900ff11fffffd7aeaf5df5d68fdff11fffffd32ca659c596849ff119f3e7078e0f1cf1c60fdff1188224020804108104049
  | 6, 7 => 0xff22fffffdbf4b7e957faf9eff22fffffd364a6c945b2c0aff22f93fc0bf017e013f879eff228822402400480012040aff00fffffdbf4b7e94492a00ff00fffffd364a6c94492800ff00fffffdbf4a24957fa900ff00fffffd364a24945b2800
  | 6, 8 => 0xfff088224200040008800440ff80ffffffdb6fb6d6492a20ff80ffffff124e2494492800ff40ffffffdb6a249feda900ff40ffffff124a249cc92800ff33fffffdffebffdf7fefffff33fffffd36ca6d9c5b6c4bff22fffffdbf4b7e957faf9e
  | 6, 9 => 0xfff1ffffff32ce659cd96c49fff1ffe643e9a7d34ff4c7fdfff0ffffffdb6fb6dfedaff4fff0ffffff9b4f369dedafd4fff0ffffff124e249cc92c40fff0fff76bdb6fb6dfe487f4fff0ffeed7db6f924fedaff4fff0ffe643c927924fe487f4
  | 6, 10 => 0xff44aa6ad7fff8000ffff900ff4488224224900008925000ff00fffffffffa2496492800ff00ffffff36da2494492800fff2ffffffff6ffedfffaffefff2ffffff364e6c9cdb2c4afff2ffe643ed27da4ff687fefff1fffffffbeff7dffdeffd
  | 6, 11 => 0xfff4ffffff36de249cdb7c40fff4ffe643edb7924ff6d7f4ff66fffffffffb7e9fffff9eff66ffffff36da6c9cdb7c0aff55fffffffffaf5dffff9fdff55ffffff36da659cdb7849ff44fffffffffa249ffff900ff44ffffff36da249cdb7800
  | 6, 12 => 0xffaaffffff36de6db45b2c0aff99ffffffffffffff5d6afdff99ffffff36de6dbc596849ff88fffffffffffff6492a20ff88ffffff36de6db4492800ff88ccb36bfffffff2000220ff8888224224944920000000fff4ffffffffffb6dffffff4
  | 6, 13 => 0xffff8822422495db689256ffffff8822422494492892544bffccfffffffffffffffffb20ffccffffff36de6dbcdb7800fff8ffffffffffffffedaff4fff8ffffff36de6dbcc92c40fff8ffe643edb7db6fe487f4ffaafffffffffffff77fafbe
  | 6, 14 => 0xffff993e423c9479299e54dfffff9926422c9459299654dfffffe8e3cfa79f4f38f3df4bffff8ee27f64fec9fed27c6bffff883bfe36dc6db89b7c4bffffddb76a2497fff89256ffffffbb6ed62494492dfffddfffff882242edb5db6bb6d7ff
  | 6, 15 => 0xffff9f3e727cf4f9ef9e74ffffff9f3e7234d469ac9a744bffff8c32627cf4f9ea92546bffff8c326234d469a892544bffff8a2a527cf4492f9e744bffff8a2a5234d4492c9a744bffff9f26426cb4d96f9654ffffff8c22426cb4d96a92546b
  | 7, 0 => 0xffffe83bc2bf957f29bfd74bffffc83342bf957f2892564bffffc8334236946d2892544bffffa82ac2bf944929bfd54bffffa82ac2369449289b544bfffff92642ad955b29b6d7dfffffc82242ad955b2892564bffffa82242ad944929b6d54b
  | 7, 1 => 0xffffcca243edb7db6a92566bffffcca2432496492892544bffffaa6243edb4492ff6d54bffffaa62432494492cd2544bffffff3ff2fff5ffefbff7ffffffff2642edb5db6fb6d7fffffff93fc2bf957f29bfd7dffffff93fc236946d289b544b
  | 7, 2 => 0xffff88224336dc492892544bffffffffc3ffb7ff6fffd7fffffffffe73fdf7fbeffef7ffffffffe643edb7db6ff6d7ffffffffe6432496492cd2544bffffffe643edb7db6ff6d7ffffffeee243edb7db6ff6d76bfffffda643edb7db6bb6d7ff
  | 7, 3 => 0xffffccb36b36de6db892544bffffffeed7ffffdb6fffffffffffffeed7ffffdb6ffffffffffffb7fd7fffd7f2fffffdfffffbf7ef7fffcf9effffdffffffaa6ad7fffc492ffffd4bffffaa6ad736dc492cdb7c4bffff882243fffc492a92544b
  | 7, 4 => 0xffffeefbfffffffffedb7e6bffffeefbff7efefdfedb7c6bffffeefbff36de6dbcdb7c4bfffffff76bfffffffff6d7fffffffff76bfffffffff6d7fffffffdbfebfffffffbbfd7ffffffdfbf7bffffffff9e76ffffffccb36bfffffffa92566b
  | 7, 5 => 0xffffffffff7efefdffdf7cffffffffffff36de6dbcdb7c4bffffffffffffffffffffffffffffffffffbfdf7fbdffffdfffffffffff36de6dbcdb7c4bffffffffff7efefdffdf7cffffffeefbffffffffffffff6bffffeefbfffffffffedb7e6b
  | 7, 6 => 0xfffffffffffffffffedb7e6bfffffffffffffe6dbffffd4bffffffffffffffffffffffffffffffffffbfdf7fbdffffdfffffffffffbfdf7fbdffffdf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 96 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 96 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 949 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_936 : ∀ i, 936 ≤ i → i < 949 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 13 936 = true)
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
private theorem wjoin_912_949 : ∀ i, 912 ≤ i → i < 949 → wireDOK i = true := range_split wcheck_912 wcheck_936
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_768_864 : ∀ i, 768 ≤ i → i < 864 → wireDOK i = true := range_split wjoin_768_816 wjoin_816_864
private theorem wjoin_864_949 : ∀ i, 864 ≤ i → i < 949 → wireDOK i = true := range_split wjoin_864_912 wjoin_912_949
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_768_949 : ∀ i, 768 ≤ i → i < 949 → wireDOK i = true := range_split wjoin_768_864 wjoin_864_949
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_949 : ∀ i, 0 ≤ i → i < 949 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_949
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 949 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_949 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 949 then wireAt i else 0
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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 1 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := z4_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c0 : span (Z 5) 24 0 = true := by decide +kernel
private theorem z5_b0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok z5_c0
private theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := z5_b0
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
private theorem z6_c10 : span (Z 6) 19 320 = true := by decide +kernel
private theorem z6_b10 : ∀ i, 320 ≤ i → i < 339 → Z 6 i = true := span_ok z6_c10
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := range_split z6_b8 z6_b9
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 339 → Z 6 i = true := range_split z6_m0_4 z6_b10
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 339 → Z 6 i = true := range_split z6_m2_0 z6_m1_2
private theorem z6 : ∀ i, 0 ≤ i → i < 339 → Z 6 i = true := z6_m3_0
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
private theorem z7_c67 : span (Z 7) 25 2144 = true := by decide +kernel
private theorem z7_b67 : ∀ i, 2144 ≤ i → i < 2169 → Z 7 i = true := span_ok z7_c67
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
private theorem z7_m0_33 : ∀ i, 2112 ≤ i → i < 2169 → Z 7 i = true := range_split z7_b66 z7_b67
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
private theorem z7_m1_16 : ∀ i, 2048 ≤ i → i < 2169 → Z 7 i = true := range_split z7_m0_32 z7_m0_33
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 7 i = true := range_split z7_m1_8 z7_m1_9
private theorem z7_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 7 i = true := range_split z7_m1_10 z7_m1_11
private theorem z7_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 7 i = true := range_split z7_m1_12 z7_m1_13
private theorem z7_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m1_14 z7_m1_15
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 7 i = true := range_split z7_m2_4 z7_m2_5
private theorem z7_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m2_6 z7_m2_7
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m3_2 z7_m3_3
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m4_0 z7_m4_1
private theorem z7_m6_0 : ∀ i, 0 ≤ i → i < 2169 → Z 7 i = true := range_split z7_m5_0 z7_m1_16
private theorem z7 : ∀ i, 0 ≤ i → i < 2169 → Z 7 i = true := z7_m6_0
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
private theorem z8_c43 : span (Z 8) 9 1376 = true := by decide +kernel
private theorem z8_b43 : ∀ i, 1376 ≤ i → i < 1385 → Z 8 i = true := span_ok z8_c43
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
private theorem z8_m0_21 : ∀ i, 1344 ≤ i → i < 1385 → Z 8 i = true := range_split z8_b42 z8_b43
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
private theorem z8_m1_10 : ∀ i, 1280 ≤ i → i < 1385 → Z 8 i = true := range_split z8_m0_20 z8_m0_21
private theorem z8_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 8 i = true := range_split z8_m1_0 z8_m1_1
private theorem z8_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 8 i = true := range_split z8_m1_2 z8_m1_3
private theorem z8_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 8 i = true := range_split z8_m1_4 z8_m1_5
private theorem z8_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 8 i = true := range_split z8_m1_6 z8_m1_7
private theorem z8_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 8 i = true := range_split z8_m1_8 z8_m1_9
private theorem z8_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 8 i = true := range_split z8_m2_0 z8_m2_1
private theorem z8_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 8 i = true := range_split z8_m2_2 z8_m2_3
private theorem z8_m3_2 : ∀ i, 1024 ≤ i → i < 1385 → Z 8 i = true := range_split z8_m2_4 z8_m1_10
private theorem z8_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 8 i = true := range_split z8_m3_0 z8_m3_1
private theorem z8_m5_0 : ∀ i, 0 ≤ i → i < 1385 → Z 8 i = true := range_split z8_m4_0 z8_m3_2
private theorem z8 : ∀ i, 0 ≤ i → i < 1385 → Z 8 i = true := z8_m5_0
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059700407286218542475690112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (340282365574059700407286218542475690112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059700407286218542475690112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 7 → Bool => (340282365574059700407286218542475690112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_full

end PEqualNP.Outside.V_meta_114023__k11_aux

theorem PEqualNP.Outside.V_meta_114023__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059700407286218542475690112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059700407286218542475690112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114023__k11_aux.upper, PEqualNP.Outside.V_meta_114023__k11_aux.lower⟩
