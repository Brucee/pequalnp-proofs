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

namespace PEqualNP.Outside.V_meta_113575__k11_aux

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
def goal_63 : Nat := 0xfffefc88ffcccc00f0f0f00000000000fffefc88ffcccc00f0f0f00000000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (12, 44), (13, 45), (14, 46), (14, 78), (15, 47), (15, 79), (18, 82), (19, 83), (20, 52), (21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 89), (26, 90), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (35, 99), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (39, 103), (40, 44), (41, 45), (42, 46), (42, 106), (43, 47), (43, 107), (48, 52), (49, 53), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 74), (66, 82), (67, 75), (67, 83), (67, 99), (70, 78), (70, 86), (71, 79), (71, 87), (71, 103), (72, 74), (72, 88), (73, 75), (73, 89), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 82), (80, 88), (81, 83), (81, 89), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (97, 99), (97, 113), (98, 99), (98, 106), (98, 114), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (102, 103), (102, 110), (102, 118), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (112, 113), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 14, 15, 15, 18, 19, 20, 21, 22, 22, 23, 23, 24, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 35, 36, 36, 37, 37, 38, 38, 39, 39, 39, 40, 41, 42, 42, 43, 43, 48, 49, 49, 50, 50, 51, 51, 56, 56, 57, 57, 58, 58, 59, 59, 66, 66, 67, 67, 67, 70, 70, 71, 71, 71, 72, 72, 73, 73, 76, 76, 76, 77, 77, 77, 80, 80, 81, 81, 81, 84, 84, 84, 85, 85, 85, 97, 97, 98, 98, 98, 100, 100, 101, 101, 101, 102, 102, 102, 104, 104, 104, 105, 105, 105, 112, 112, 112, 112]
def r2sG : List Nat := [74, 75, 44, 45, 46, 78, 47, 79, 82, 83, 52, 53, 54, 86, 55, 87, 88, 89, 90, 91, 60, 92, 61, 93, 62, 94, 63, 95, 99, 44, 52, 45, 53, 46, 54, 47, 55, 103, 44, 45, 46, 106, 47, 107, 52, 53, 113, 54, 114, 55, 115, 60, 120, 61, 121, 62, 122, 63, 123, 74, 82, 75, 83, 99, 78, 86, 79, 87, 103, 74, 88, 75, 89, 78, 92, 108, 79, 93, 109, 82, 88, 83, 89, 113, 86, 92, 116, 87, 93, 117, 99, 113, 99, 106, 114, 108, 116, 103, 109, 117, 103, 110, 118, 106, 108, 120, 107, 109, 121, 113, 114, 116, 120]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [111533478128692, 115888239040586, 43186421642339, 115901578965361, 111503530800172, 93765198439250, 112516454834996, 43247320455220, 78199126778706, 34338790124643, 78397469520227, 112632937079604, 78396695274314, 115931473914993, 78200170558546, 43363707605617, 112584975012451, 115582522647384, 85097618895148, 112590155182410, 123400473506130, 43247794727988, 65311040100404, 65310973718836, 123628054799186, 115780426148908, 112589269066578, 78499640789603, 93712553161810, 115930414998385, 78517728080227]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 20
  | 6 => 434
  | 7 => 2574
  | 8 => 1548
  | 9 => 62
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf70d5a68f659bbebe5bb5e38de3196d1db377acadaf8a086d009012bbcecd0d2b5b41ca8a998a547a287380f9b079cad9856e0038a6c41994742fc4846adf82c38f06a3226f179d214d2634e05358bc6
  | 6, 0 => 0x27935d0926b2f8c42367876c233519102299d545220ff10c21ea7e8d20a21e051fec90d51fd942311e5e9a441e58e5d51d6206df1d22b1b01d1523e61cfc42731c6fef9d1c2e14791bcf878c1a1473fa193ee74118da49fb1814c1fb178ad40c16b3982216a2be1b15ad50751551ac751503b5a7145d393b143fd84c141a76b91416bdf51244321b113e7196110356fb0fb499160f7e770a0ec291d00e3d2aeb0c3d32a70bcd907f0b5d32830b0fd9760a7522e30a5ea3180a5e79b30a0a0f4d092d8ac1070476c006c0b9af06b721fd066261380493ff670491a32e039ddd30030c76780269b310025342ad01c3423e017cf8a7014c6a9d00bc92020097b801
  | 6, 1 => 0x45c8ecd24598dbf14546937f451925f3450401734422250a43558e0242dadd6e41ed783e40b6c6573f4dec493f2e276c3eba52983e77e15b3e6a4a113e35c2573e2668ed3e2301e53e04a1283ddff9da3d7c87ab3d62b1343cd867623c18dbd73b4ba4623b04920f3a62139e392b530c386e5af3377cd610367a8f61364b8cbf362e20413583fadf357e20aa356f090935405c1c3440622f33f5c19933d7142c3367f48832d8f7fe32284a6631f75c64313d79193130b1bd3111fd0a2fe647dc2f6151dd2f48b2032ebed2b72e8cbc6f2debb0a62dc84ef52db324822c7db4722c366c462c09acfb2ba2c5ab2b19dc922af46e6329e7c0a8292f9eba28ac2feb
  | 6, 2 => 0x6bea390c6ba872fd6b37b47c6ae878d06ad23b0b6ac2403268011ad067fb409b67f7ebfc67894808672679cb66ad517966469ecc663edd9765e328d2655fa40f65471aac6501917164b5f8e4640dfb9e63c355ae638cd15c628e484e61a45ec76195b9e56178710f610b7dd8605e5113603e69375fae6ca45f6724785e1c89f55bd9a4065b16e9665ae1474457b4746d56f09712551b36bf54e9a5ed5457551e53fa0cf153f317525379674653575de65322ad3e52f9be785271df5152522632513c286d4f003fbe4e1167a04c89f2334b63d2954b147a784af199104a91e1ec49c9dff5485c4296480f3a2348040112480019a947a607a3464e9bf645e25738
  | 6, 3 => 0x904e3b4b8fbc73728f8a15d48f42cda88e1f46458df833258ceb6c418b80b555891ef90589067518879856b086f9f81186b294d986b28f1684f6dfef83a2b1e383250bba831039ad81c59f2a8121bc7d80ce1f59809a7f8e804e796e80174f847fe2a3077f6acce57f0860a37ea15c127e1a19f37da4e1d27cfa98277c814c3c7c140a187bf13aa47b30cc9c7acd261d7a575a3d7a00de9f79c11c467967b9107942f88c7899e7187834b9a5780a6d1d77a4ff49762b993174735c8a7467733d735b954270ccfcef706cb270703ad09f70091f946f82f9e46f0045af6ef228336ef0662e6ed094286e841abf6e4281d16e2ba45f6e2907a16c3233816c0e6dd7
  | 6, 4 => 0xb75f0039b71dad3db5b8e90cb4f6575cb2b42bf9b1f60561b18e9e29b109a268b07eb30eb073eb5fb04a3e89aec6e5e0ae912a09ae40c805ad79ba80ac9cff81ac82a223aab1d996a964c8dea8b8634ba8b295b8a81062d5a8065a19a636d692a5def54fa5db28c9a2863f85a26bfe8da1c8188fa1a989bfa126c59aa02461119f99a3e89f0fd99a9e444e2a9e1e8fa09dad435a9d3a84c99bc8b0c69b6b68329afad5519a12340f99de09ab99a399bc98c2cdc297c8da0a97c43a9d977b41d99778333f970222fb96900e9f95b718cd957a35ff9476122493b234c993a022a1937b6b1d92c0b766922b8c9591e44469914d422790ef51ed90c63a269099a9e6
  | 6, 5 => 0xe0cb1670dfe346f1dfa18427df6243abdf2f9a71de4c9140ddbadad2dc0fa781db07b364da9e5d24da5714f8da5079a8da3c8dc4da1ec89dd94af27ed90c7a75d8ad4bffd86b39cad7178d0bd6946ad4d62bbfafd441e03fd39e6323d1eea083d1a76ba4d1828903d00b273fcf26469ecde12214ccdf8206cc5b299ccb0180dfcaa8eb71ca1ff906c9b9b2dbc99916f9c8a60e14c8668791c818d74fc657bdc4c5fd8e58c542f37cc47a51aac3ca6218c2cd4b3fc2cd05e8c1ddd342c1b01f6bc128eb57c01a0b20bfdb896fbe64f2c5bd82f71dbd27563ebcc15384bcb38be3bc951d36bbf039d8bbbca919b987be05b9771802b934942db8aa4d1fb7b73516
  | 6, 6 => 0xffe022b2fe951f9efd260b62fbf0ff2efb62eb30fab4228dfa878646fa8494a1f9adaca5f80efa76f68829abf6744f7cf5db1cddf5b7654df4ec02e7f4d5cc0cf4162356f3a60b48f324aa25f2eeaa1ff1a2e6b7f15e78d1f13c561bf0f186cbefd4aea6ef47147fee695609edf3671eec6546ddeaf91014eab6e191eaa48aecea63c9e4e9f2e970e9c98cdce944b171e8c5ecbae79a6e80e773774de771cf87e6660ea6e613e9f2e60e4f6fe5c84abbe4d2008ce2a611fae24a62aee24914b0e130ec17e11fac02
  | 7, 0 => 0x6e5503306e424a806dda5a506d98d0206a6b0140697c5c506954533063efc000633ab5906224d070603ddaa05fc921205ec3ba605d0aab705ced0c805b8d65005adbbba059140090570852b053731230536221b0528049f051ad9a10506709405002f5004d7b28404bdfd1504bdc87304b7652704ad0877049b233e047669ac04617871041082bc03f9772003f5c3d003d7ae3103bd5920039a769303854c200315f3bc030b4fd002fe4b1902f7377802dff8da02cb7524028aa5190287210b0258293a024fdc100231755b020893e401cb593901c3423e01c0640c015eaf5d0150ccfd014d7aff010c5e3800c78fb9008747f8007f0ee8006e4bdd0055c0b7
  | 7, 1 => 0xe4082910e11e1420deebaaa0de41bb30dc04a970d0604f80cf85acf0cf2ed950ccd3edb0ca6a9960c6fefce0c5cbd210c55024b0c522a580c44f7170c424f8e0c3d32a70c0c2d820c0047df0be1c84c0bd946370bc199b40b56227d0b31ecbc0acd4d620ab9c4a80a9b8ff30a8378680a7dec320a7dbfa80a692acb0a0a0f4d0a03c47109b3b66709a93bca0958573d093a1c26091ff913091dfc6608fb920e08e89f2108de687b08af3dee08a5546b089f21c4089832f90862d8ce0829a16508284028080b0f2407e212ea07c016ff07accf07078b05900780002b077df74a07472c95073d08cc07333be1072ee8fc0711873d070ea84d0700583106ec302b
  | 7, 2 => 0x13d04df113c2a4ad13a751b7138b39371378f22f1372a750135d17701358cd46135587661353b1211352cefd134eaf491334d8d21313b6fa130ba82b13071d591301da3f13010e0f12fcde0a12fc14f612f9f24f12cf6e4e12aa8f0012a7ac971297fb4c1285b05011eb063011dbdd2211da314011cbc5be11c91c7711a98df5119ab1631193bac71152dc7d114cdbdc11329155111aecc8110302891089bd5610812b3b104558ef103c816910343b3c10276d1e101f45e01008b64d0ff6f8b20fe31d770fd0cc8f0fa9af380fa6b52b0fa5cc470f78d4f80f4327620f3190460f2181390f10ea440efd7aaa0eecac370e9db6d80e6d1a140e6a7f740e6a5ee7
  | 7, 3 => 0x18f1a19c18dfc4e118d1730418ca3b4418ad58f018994aee188d0c7d188712cc1868d0c418602ddd185599b91821f8bb17e927b117bf30e217a707191788257e1786d881175c8c98175798e916f9d56916ece5b216e043e216d7ffdd16c4482316c38fb716ae35b516a654da168d71101637e17216187f73161125d115ee41cb15e5e8f215b8ab5a15b52dbb15a4be2715a35100159bef77159822d51578f5341570e50f1568007315397ab5152b452c15209778151ebfec151e2b79151ae874151925d814f1ec3a14dd1b7314c0331e14a3a74814a278731497ec0d148e3d11146a9338144ff65f143ecd21143ec0de143c71af1404de1913f5298313eee032
  | 7, 4 => 0x1f774ae61f01413f1ecbbea31ec5be421eb8e3731e5889591e563e891e2a7bd41e26a3cb1e1e20961df6108c1dd241471dbb7fd21d9c0e9f1d782f411d6f8d5e1d5c16e71d4c5ab91d395cdf1cfee3f11cf654931ce88b461ce86b821c6a81671c61cfaa1c4071901c3e39211c20c3941c01c0361bedc7941bdb937d1bdb6ea01bb712981bb4496e1bb1631f1ba0f3241b9e2eac1b9b14701b7a58c41b3e6b601b18bb1d1b0a47851af3bcb71af20eb41aec50bc1ad629111a9f33521a8589ee1a408c321a3f76791a2fbe411a1cb7c31a0d0a8819d88e4f19d5afcb19d1a1f519b0682819605ae4195ef4ef194c50d31937e035192a8a601927b5a018f22fbc
  | 7, 5 => 0x24d2675c24b76e8924a15c022470a4ee246bc568244c5199242e0f91242113812405f58d23fcbf0223ed28ac23d53dc923ce120623c3d9c323be0f0523a3f7db239e1012236b14c2232148ad22f9523122df98b222d65c1322cddb7d22b2247f22b174d222a2d1f0228276fd22737482226dc0da225ff78d225c19d122447c8522087f4c21f9808821e35f6021ce24082194fd3a218d830d2176ea36216fd33a2135fa33212e124b212c9b4521159af320f6691320d2168420c3c0ae20b6431a209f873f2098c9e8208881b820757a4b206462ca2064098a2061d1b42044d94d201e02f320015b2f1fed65941fe53ea01fe168bf1fd942311fc63bf11fc087c1
  | 7, 6 => 0x292d132029270085292072a628f868de28f52a4e28f0f19a28d4c27a28cbe61628c422be28bd8354282972c628244dd0282267272820dcb1281a20d52807f97727fe83f427831e9327771e0a27658ad3275c3a29273ef76927275b9b27212583270a85e726fd952b26df34ba26d5629c26cf865226ca0b2d26ad667a26903ce7268a2658268038402676b48a2668e59226630f66265728d726500d69264451e3263c1385263b2cf5263a7b602630e8792602090c25ed559225df45d125bce39025bbff842596ec1c2593e7562587630225810f732578aa142575ec372561db34255142ea2539e6632535f469251fcd6424f7147924e5f34624e527a024e0c137
  | 7, 7 => 0x2fd976282fd1a52c2fa0e9032f9a34832f9842d22f73cb732f6faad62f66ae762f274dd72efb252d2ee14ab42eddfd582eaf35342e877c7d2e4907fe2e1240002dee55d52deaee042dd298742dc15e5f2da0df0d2d93d7272d9362d52d8fd4b12d85539b2d37ff672d2ddc432d29e2182d127dbf2d0d44ea2cf707162cc2beb02ca35b662c9805282c7670c42c40fa082c3ab9182c1c53e02c1bd43f2be341c02bd6687b2bb0126b2ba7ccae2b86e8c12b6a8df02b3d326c2b3116f32b05e9dc2aed5e5d2ac0ac092abdbd742a78d2e82a6c78162a297cbc2a26725a29cc348f29bb4f5929b641ed29afdea129939cb82984555a297d457029736e20293b460a
  | 7, 8 => 0x36e05a6936c7d95b36c3529336a404283656d15f3638e738363078b135e29fdd359c394b3583fadf35809442357e20aa35394c1635175ac534fc116b34f5f111348be5cd34833893347c45e534600a21345e7f48343d83fd343774a93428488133eeb19333a8410a33935dcb338c07913372bc57337061353368c1c8336353413344afaa3321ae74331fffb5331e53d33315483c32fb638f32f22b1c32d9f44932c27631328c5b4132883be73264eca43208e43931ec69d331dfcf3f319c0d3c31713c5b315018cb314be64c3130b1bd311a6c7930ebb04830a338e930a1d866309b457930505e12303db01c3008fd9f2ffd81582ffa16062fe9199b2fda0b72
  | 7, 9 => 0x3ca5c3fd3c7135aa3c1df8be3c14d1bb3bdba2c13bda79103bbf54d33bbb54e63b9872593b31cbad3b19424a3b05e7853af0c4f53ad3b90f3ab0b85d3a81fc6e3a44d3fb3a2339033a19c6c63a1616783a0e5dd739ecd24f39ac08ed398f26bb398bc83e39821052397d78223969501c39661dda3961552c395b5f04394f7137394934e6392d4a4439243139391ff7053907e5a038f7387538bc1bf138b7deeb388f75863864e596385d43f5384f437f383efd8e383108453828db0338086ab637fdf4fb37b451143793f124379074c63779f7de3773b075375ca2063758dbbf37513853374a98ad372be805372a0b8536fccded36fbe43236fa957e36ea517d
  | 7, 10 => 0x43c4d41543b1e36d43af96ec43a41a20439d2c96435b94f843396e7f431e1a8c42f2c51742d045e442c38b5742b9a15a427cf84f42786382426e4ada426aa5b54265f7eb4264aab6424074284219e07441fbe36041e3336741e0957541c5c1544181c943417f05e5417a9a9b413f2261413821d1410fb64f40bd64ff404e86f64022be9d40182a993fed874e3fd1fb2c3fc56e9c3fb2349d3f7ff8743f432f423eefa88f3eed0fbf3ee872243ebf6f7f3e894d733e8065c83e7d155e3e3c36853e3ab3833e274eb73e136c693dd3426e3dcfd75f3db7b5733db10b2f3dae77da3d9001a83d8825723d58a7573d4404433d09ef563ce64abc3cc7136b3ca757b6
  | 7, 11 => 0x48f0fea748a9ad66483beb194800e5d247f6152547f1890d47e5206447d45f7a47c45ad347c3b4c1479e5c92479b4b6a4799fabb47843bc7477f4f88476ceef8473e52ab4729e09d471f98644701062346fe22d146e989a846d809e946d370f446b48f7a4694d10b469108214673ee49465e083f464a3f5f46380e3045f95e3345f6153b45e2415c45db473245cd089b4580fb324574bee64570ea6f4555218245549e644543a9a34540e195453e7e7e452195194507809b44f9d4a944e6bf4744e232a544dbc80e44d26d4d44c44fd1449bdc4e4468b50f44667c2a4456425d444a4e8f4444e4f74414a96f43fdcbfd43fc3f5643f6471243e249bf43d98fbe
  | 7, 12 => 0x4f0cbf6b4eff95c94ee66d144ee501a04ed7e7244ed172754e8332cb4e6fb1fc4e3f78524e31695f4e2b36b84e2622c84e1f54d04e12694d4e07d1434e06e1434df0e2584dc144b54dabea724d8108654d6d6fc14d63ec194d6076734d5389a94d51ad4a4d2c09534cda8d214cd5439d4cb1aef04c9db05d4c9d5ca04c3770e34c31372b4c2bcdf34c1951964c04ce9c4bd287fb4bbb61034b8ff29e4b58c4df4b348cff4b3289064b2194454b0abad04b0ab4724ad7e0f44ad7bf4b4ad1c6194acc8dc94ab790b34a7f689d4a6f5f524a5c0c454a49d9944a4584284a3bbc184a383f204a27e3bb498024564936e4ad492dbce0491fcca9491cdd8c48fd9330
  | 7, 13 => 0x55f7f56955e9772255e2dcb155baef0155a42cb455a26a16559eee8b558d3db5557fcfc3554e45d15540aee9551b36bf55158f9354d38e1154b38cb5549acf31546bddc45468a7105460e0a154511212542447b0541d1a9153f3f9e753ec4191539790125388f38e535114c453371a3e5300abcd52e8cbce52e656cb52bde0eb52b877c3527e7b2052261644520eeb5551e631b651da1ced51c719f751bc74cb51a18fcf519f1c37516ddd40512806f050e0bec450a0462850a04590509f4dbb506b706a505ce1aa500f8d5c4fd3063d4fbd9a714fa1e5214fa19d814f9624414f9343e44f91a3ab4f7ed7894f7c16044f7c03e24f75d13b4f39e0ae4f327868
  | 7, 14 => 0x5b78cfe85b6e118b5b58d30d5b5459345b4142af5b2f3c265af7e8ed5af37a355ac9078d5ab02e165aaa406d5aa692b75aa060105a3b5b085a0b4fd35a003e8459de382d59d21d69598f21615986766b597611025963add859292ae658e2614b58cc9aca58c5e0f658c4f52558c171d458b94cb158b79b5158af134858a01417589fcbee589294ca585c65c258543bac584f15c858272f125813afae5807752658051bf657f5037457e826bb57e7ba4457bf58615797c6c8578711a2577d09cb57629d53575ec7c357481870571de0de56cbeaba56cb965d569f0610569d1fc1566cc266564fe78c561ffb13561709965616ba02561165db560c91a955fd7ded
  | 7, 15 => 0x606f371d606927f76055d5726047369a601dfefe6017cc575ff8a51e5fae6ca45fa70f975fa00d0e5f9ad9635f80d9225f7d971b5f6b714a5f6724785f4bd0295f1bfec65f13f9f25f09b7055edbea805eae0a9b5eabfdc75eaa856c5ea342f05ea30e415e9c63fd5e7db6905e7d74675e1c89f55e05e7355de306985dcbb5485db26c395d9a1e8e5d7d5bf25d745b7d5d6a7e4e5d673a2e5d51475d5d4cc6115d1ff1175d0421ec5cec078b5cebc31c5ce6020f5cbc42095ca3db235c84b6b45c7e7c5e5c7562555c6612a25c5253385c2f53de5c263ffe5bfde5b55bf4daf05bf3d5755be2fe355bdb352a5bb092445bad3d735ba23bd85b8b76ab5b808fcb
  | 7, 16 => 0x67fdb43367eea7aa67ea138c67e413e667d9054b67b66c07678c25cf6781ea836779315c673b1b2b672679cb6725d6f0671f69c5671998016701274d66c1798b66aab29c66a4043d668abdb3666bd18466667fb5665b9b84664b08ae662062e965ddad8965c3c2a565a26e1a659cfe776586b47e6575892d65611993655c3d72654edf77654904796514f54664bcdf376478c0166457d39764438036643376c86428ce9e63ee5c4c63ca5ac363b0db5a637d18146376b4c8635a72df63332cfd631579d062b3b1d762b3315e6246973b6237eb8b622d74c961fc42bf618d87fe61851c106182b9e0617653b8615b1c0d60cce02760c41b0760c40b0960a6f22f
  | 7, 17 => 0x6bc654d76bc0bca86bbb34426baa6a356ba9eb5e6b8dfc276b89406b6b8139c86b7a0ae16b6c67c36b6a76326b4c5d9d6b3a28146b35a7b56b25a07b6b15c0856af2dfe86add38c26ac2d7136ab5a53d6ab0b4656aabe8a66a8931436a858aa76a7365ff6a713c946a6dd1ea6a6963e96a5c6cd66a46b5306a36f7f86a27dcd06a223d7b6a1729246a11dc5f6a0dbf3b6a0ad05f6a0a8c7169ef17f669ea070769e0b8af69df38c169cb260269ae53f169a84565699019fd69845c67697cdade6979a25c695961ad6936e98b6931a1056908f37468e27f2568c18d1c68a6eb496889b560686d72de68643284685c1db168512e9e684fc31d68392dbd68158715
  | 7, 18 => 0x7409224873d1af99738ec159738d8c9d737f6af87355acf3734d203b733ff66e731e9c42731e3f80730cac6772f8ef5672f7682f72dfc2bb720285b87198c7577141f9017137e7f67124515670d5c63e70ccfcef70b3da7d709aa03a708fb308708cf16470868e18708303ca706a4c2f7054a5097014c33e70091f946ffe30916fd05a6e6f4256e16f1fb1ac6f1c02906ef00d056ee6de166e94f5606e8d08ee6e751fa36e7432736e56e6e26e262bc56dcec84a6db4b01c6d96623b6d85dd4b6d6ff0866d6f9f006d4a5add6d2dd84e6cedd1b06ca5fb956ca223d86c98b8a36c96d60c6c8b7dc86c8b50b46c8109446c4392976c3e85e16c00ed3b6be33dcb
  | 7, 19 => 0x7a537c2a7a517f6b79ac062f79845cdf797e2614796b773f795bac3f795529da79062da078fc479b78fbb5f478c799b978a7f128789b60cb78855696785867237856913578533e137834b9a5781e3e88781c746e780ea38077e457b077e4399e77cd323d77b2b9d377b008aa7784a08c777bb15d7776f49a775f5296775adc957755886e77453a7e772961477726ff44771f7d7e76ed31d376e665ec76dcaf5376ccc70f76bf937176b3b319769aafbf76783e7f766de803764ed2be762f035e7621d68b7619235d75982017758eebcb756bcb8675473acd750578bb74fdddc074e2013874bddbd57487553674826dac747ed3d4744b9f7e7416eb957411e14f
  | 7, 20 => 0x7faeb73f7fa8fd517f9569a17f4a09c87f499d517f47d1597f36f07c7f25f1bd7f1b81d37f0e21987efbc9267ec0aad07e84bd567e77af107e6eaa057e67243d7e6341387e5af0207e1a4b8d7e0b49e57e0aad397dff02ce7de28a737daf72f57dab1cdf7da7abf37da3428f7d8df34c7d54df3c7d4ee60a7d3e76177d3c1fa37d34b0a47d1c89ba7cfc888e7cfa98277ce033be7cd92c367cce57037cbf92b57cba99f57ca505fc7c9beb127c919dbb7c5dd2337c442bdb7c0f82a57bff6b0a7bcfaf167bbb183f7bb780397bb11ced7b95993b7b94db047b54a1da7b3763657b2fd4127b26cd577ae470c57ab3687b7ab246a77a9339e37a6ea8fe7a5b11cd
  | 7, 21 => 0x8571f28b85591b4b8544b6a6851eb14985144f4684ff1cb484fd8c9084fb632684ec0c3a84c8faa884c6533d84a9f3a7849f8911849e9572846351a7845956a0843de1e0842f56ce8412efa383fc299d83ef1b5783c0751583972e47837e8ad4834be21e8345f355834065528340458e832751488325f7f1831ecc40831a0a4582e4bc4b82c6dc738254c9c1824f253d8207a9f38205adf282022aa781fe98cd81e0491381af98598196ec20816d32e08167a3e98164f10281622191815fd6f4815beeea8138d458812eec8080ecbdfd80dc260e808f616c808d303b80892ae880840134807124858038fc6f8038af1c801faf4f7fdfca0c7fdd96647fcb7573
  | 7, 22 => 0x8cac15768c7a63fd8c59e3188c57aaa98c10f9498bf330f38bf25b628bd084208b5dc0868b57a3f78b21df538b0f48958b0edc1e8b0d10268af918098aeac1408ac87efa8ab14fd98aa1e9f08a9372558a85e99d8a791bf88a671c4f8a6546ac8a417df389fa29bc89dbe7b489d40a1c89cdd7f389b07a678991b312898bd11c897922b9892e361f8928ad9b8928479b8924868b88ff686288c8dce588c34e65886c7d4e885ffca28822ae6d88214ca587df00ff87d4881a87c82cff87c3cfeb87b7b87f87a5018087849fc3878433098772f5ef8758b2fb86f9f81186b9abc086986728866ee495866b62308647e4d98640353185fe470a85838f5c857fd5e4
  | 7, 23 => 0x92feb15f92b4397f92a59b5d9231529292242896920e35d4920b3c7691ef3db891e8913b91dec2cd91ca301b91c385d791ae6ec29198c79c919119e391842088914d422790f76aeb90d98e1390c0a1f3909fc43790740fd7906dbd619063d43f902f8c2a90193458901807408fedfd608feb986d8fe389118f59e5a38f538fc38f471a7a8f354e8e8f32e3c08f0be6a68f091f598eefa3228ed3e7068ea25fb88e7d0c308e721bd68e71fae18e51db278e30ab1c8e2f63058e24cd998e20d2f38de359608ddaf89f8d9392868d822eda8d6c12508d5f45998d510fb38d369d9d8d3271ad8d27605e8d2447b18cfbdfce8cedf87c8cec0a138ce46f9d8cd6768e
  | 7, 24 => 0x9ca6710d9ca101779c983da49c5917379c4c3e939c40d77c9c19d2a29bf3044f9be5ab4d9bb0d73a9b69a5579b688a009b3392a69af563099af489329aef50439aa47ba69a842f789a5324169a5036859a4a503399de09ab99c6d5ad999c89b698f52ad598d334a3989f2d869883091797affae0979341b897888bc9978354119782397e9776f59f9746cacb972dbb0d96fb12f59693b98d967daed996719eef9658818c9637b59f962c5b1c95d78da99574a3169525051c94ed6bda94e4967b94cd8dc494c16d489495c2ac947ea7da94693204940828f693858268937cf74c93551ebb934f605c93413af89320ce009314ca9e930e205a930b1de193057c6a
  | 7, 25 => 0xa2f9e8b0a2f77c48a2f344d4a2c623b2a2c13176a2ad3792a2a18474a286b0cba2730f13a26cabc7a25069dea1f4bb9fa1eef376a1adbec0a16d2cf6a1541987a1478ff9a1129eeaa0ed5da7a0d3a87da0c38ea9a0b16f6ea0947f84a094561fa07b130fa04ec18fa03febb9a030821f9ff220a49fd73bc19fbd96909f963d4b9f617b229f609a299f1f074c9f13f5fd9f11ba749f011f099ef7c4c89ef39b0a9edf57179ed93a9b9ed3849c9ecbb6359ebf6cac9e93f9d89e50c8d39e38af2f9e0b1c189df6b3899deafeed9da1f4c69d538dd49d495f559d35cb4b9d2767279d07cada9cfbde349cfb71bd9cfa03249cf9a5c59cd8fd979cbe35d79cab334d
  | 7, 26 => 0xa9a41f35a9a2b29fa98b6328a96a51c4a9682b23a94bcf9ba92fc687a90f27cea8f2fc58a8e89d08a8e86358a8cbf2afa8bf41f1a897a5b9a8436bf6a818f0bba8013a22a7facf96a7c2c3e4a7bfe4bda7b1b6cfa78c076ca7799342a7542c77a73685c5a732d3cea72cec05a702a874a6fb30b6a6f8d173a6f2fa63a6e97a87a6b3dae6a6abbd55a68f5a10a66ff1a8a661bc90a5fc9ccda5eed380a5ea7582a5dc22d1a5b45376a59b5f71a580b4b2a56d2cf2a5698ceba5404c30a5333deaa4fe4871a4ad7d65a4a9a0d7a4a476e6a44216cba416a468a3fdce1fa3fa55d9a3ede419a3b6c5baa3a60ee8a3a0b7b3a352e62fa342f34da33dbd12a31d8acd
  | 7, 27 => 0xb10672d1b0f87cb7b0c537dcb0b5e838b0866998b07df96eb04d41ecb04a5066b01bd2bfb0075598aff578ddaff0f03bafc30cecaf9a7bc3af94f887af6b4db5af489e80af4117cdaf35f4f4af25b2f8af211b28af102667aef8aae0aec6516dae9fe383ae7f739dae4a9e67ae4044aeae3d6168adec3f70addc15d3adcb340eadb8de91ad8b1117ad6e3db4ad6e078dad43b60aad403a22ad3001abad28e4e7ad147067ad0c6986acce0b1eacca21fdac7d193dac7c5333ac669272ac310d25ac086690abe32ce1ab524804ab4fce24ab0b383faabe98a3aab5ff60aa7ab0a4aa763648aa4c9a61aa3c426daa09dc74aa0770f8a9e4a75da9ca08e8a9a4762a
  | 7, 28 => 0xb73f9a0cb73f9930b71bb563b71081a2b708d8bbb6dfd5f0b6be3040b6b8a03db6a709e5b69e7a87b69d3e0eb6990f0cb69554f0b6613d2cb63fef71b615747db60f1e9db5c77580b5bd657fb5b9f4b0b55c6f62b543fc64b5346b49b5039d9ab501c20fb4f6575cb4e411e7b49be2abb47a3ea2b45d6904b40df883b3ebb524b3ab63b5b3ab3777b3a54db6b383e35fb372dc56b3588e1cb32fc4f6b32be49bb2f85b36b2f58a69b2cb2afdb2a285a3b27d0642b27449cdb26b4873b25afb16b252b664b243173ab2271d67b1fc9ca4b1ed5f2eb1ea176ab1c729b9b1c0f712b1afa3c4b1401360b13dcac1b137981ab1332c53b1326bbfb12fbb00b11b58ca
  | 7, 29 => 0xbd7b8d4ebd6da60fbd46d5c4bd459eebbd43f725bd240af2bd03098ebcf4f9cdbc733f92bc6eb093bc6aa235bc59ca0bbc4ba865bc4af7e4bc3f4445bc383644bc358c48bc341605bc2285bdbbe0770dbbd48085bbbcfb83bbae6738bbab5610bb67edd4bb48025abb361848bb2f9153baf2a93dbaeaf1c5baaf7931baab56a6baa4282aba7240b3ba522e86ba3e9669ba392a8eb9d8adb8b9a98123b9a83da6b99c3c99b96e61e5b94b78efb9497329b93ea741b936cbb1b921544ab909df4fb903b864b8f9d960b8cec011b8aab136b89923a2b87df050b8795524b8753454b82d9611b81c8a4cb80d2eb0b7cdb657b7916f37b78a89f4b785aa79b7761f7c
  | 7, 30 => 0xc299178ec26c48b2c25ad5fec23f13eec21376eac1fdcfc4c1fa932bc1f3eb37c1e20e7cc1d8a217c1d198bac1ba6bfdc1afa28bc18a17f2c16842efc1667a8cc15190b1c128eb57c11dd1d3c0f060a6c0d200abc0c8dc67c0a950b4c0912ca0c08212ccc07d514fc06329dfc0581890c03f7d6fc02c9800bff885babfec77d7bfd33750bfcd712fbfc7ce36bfc5110ebfbdd349bfb9d5bdbf9bb47abf94d70fbf85586bbf6527b0bf5abc60bf4b9d90bf381b23bf36c0ebbf0b2c11bee7c9f1bee20c57bed70309be981458be665f38be4da411be4000c7be3f9450be3dc858be2039e3be128963bdf41defbddeebaebdc93975bdb6a1cfbd9642e8bd8c6886
  | 7, 31 => 0xc97832e6c9639d1dc95d134ec90ed46ac8c0d1bdc838f1fdc82c8510c7f9ffebc7f8649ac7f6392cc7ef458ec7ed93f1c798569fc7750e55c7490501c73a90f1c6c3ae69c6adaf7ec69cfbabc67fb2fdc61d4399c5df6476c5cbd7f6c5c0c8a4c5a6d644c5972e49c5685d12c51fda8ec51bffd9c510325ac4fae84dc4f4af23c4f49e29c4f43e09c4ce771bc4c9150ac4bafc7bc4a14887c4958451c46ec33fc45be2bec43b7da7c42b8eb3c40c944cc40a4645c3f15a25c3ca6218c3948c71c38b4920c38613b4c377f4e9c3745dd9c356ae04c32a33bdc31f015ec31a205ec2ed5c5cc2e51256c2e0f430c2ca6d0dc2c2a6d0c2bb636cc2b518c9c29fb517
  | 7, 32 => 0xcf3b55c8cf34bbe7cf28ba36cee18f6ccee1720acecf33aaceb7b77dcea4375fce9fa9d7ce8fabdace62cb3ece60f9dace5b69bcce491fd1ce4681b6ce371f63ce263894ce06fceece0263d0ce00efaccde12214cdd8b587cdca980bcd96d787cd7d9df6cd7c6272cd4c588fcd421f9bcd2b336ccd163683ccc77024ccbfb7e3ccbd6e30ccb4a6c7ccb06bcdcc96b7a3cc602b7ecc46771acc25657fcbf90d51cbad447bcb91ab56cb763888cb564062cb0401f6caf51647cada9cfacab38a4bcaaf585bcaac4db6caa8eb71caa7f3aaca9746d5ca47d943ca436b6dca436137ca3268c2ca2b9e05ca25f963ca05abbaca0143c4c9de80b7c9bf5ae3c9a96600
  | 7, 33 => 0xd5a8d4b1d5a55458d5984612d583c8b5d550f0b9d54b50bed548cb4dd54343a3d5288a9ed50ee71ad506127cd4f02f04d4e9cbb8d4cd89cfd48c47e0d467473cd458de51d435c078d3fe30cad3f2ed67d3ddf01bd396d8f7d3785d75d376a44dd372a609d3511374d30e43ced2f83300d2d8173bd2d57038d2d1b3efd2b57206d26d7224d251775ed24eb843d20678f1d1c326ccd1c29b77d1bfccefd1974cedd18180ced16afe6cd140392fd13512ced124b0c2d1182d6ad10be2eed0c62392d0a4f3e1d0844606d07a1787d056bc3fd053bf5fd01f14b7d01bae82d00ccf82cfda465dcfcd92e7cf8a8d56cf7993a0cf78fe25cf675d50cf561d88cf3c23f0
  | 7, 34 => 0xdbeffa23db98c009db8242d1dafdf39cdae12910dae05f2cdada47b8da79a796da6c7920da5c31dfda2ed6c0da2989a5da260fd3d9f60420d9dd4635d9d14c68d9b95651d9a595f5d987838dd980e82dd97a2677d971b8a4d97004ced9515143d90f6e84d905b60ed8fcade1d8db7550d8ca5548d8b196e1d8998c1ed887a978d8830d1cd85bb8aad82fcbb4d8263f99d8256a4bd823f883d820538bd81136d5d7ea02d1d7d8e907d7d0c718d7cbc13fd7b05ddbd7665c0ad76038ded75e5096d74f2045d7387299d7226c12d6fcb309d6ac7f15d6a7275ad6a0c75dd6a0284ed682fe35d674bb69d6720974d634a6e1d628347ad5d2128ad5c0ef12d5ac8174
  | 7, 35 => 0xe29c05e7e251d35ae2348339e22b0babe1ed7347e1c5c35ce1ba2886e1ad926ae19fb81de199af01e198347be17c856ee171c041e143715ee127757ce11406a7e10b6430e0f0f0abe0d044f2e0c7be58e0b24a14e0a92c17e0802fdde07c4179e0735a22e0531973e04f5267e044ac95e042626fe037035ee030a151e028eb1cdfdc36ebdf9248a2df836d26df63983bdf4ec898df26791edf231c2ddea1fa9dde8af857de7ba249de5663bade4a7ce1de35f615de234715de10f30ade024bd9ddfff954dde6b792dda46a62dd5a0961dd4b8be9dd3b37bbdd260f8bdd0bc937dcf289cbdcee4bdcdcbb6c20dc92e14ddc42bc3fdc3488d6dc1833a4dc01e37a
  | 7, 36 => 0xe9871b6de970a7a3e92d2f69e9250838e90c5694e8ff4fa1e8da9e5ce8a7bbbde88d2794e879ae0ce865e309e82e8dcee81659b9e7e93dbbe7e45ec8e7bf2419e7af0737e7acda2be7a6cbc2e77204d9e7548204e753e22be74e5ae4e74524c6e7109934e7089c67e6e94ed2e6a54cd5e68e6315e67a7ca5e675b20de643ef64e64136b3e5ca85bae5bd15b7e5a80d98e5915526e58afeeee586c0b4e56985a0e553a332e5509ea8e51195d3e4f90b58e46323f1e45fb6a7e44ac94de42f3a65e42934e9e4278e91e3acdaf1e3a6a84ae392d785e381e2c4e35d9c85e3380dcae32acc87e329f155e326310fe31bd6a9e2f3c51ee2d378abe2ca61dde2bc5ac4
  | 7, 37 => 0xf1fad9bef1b1323bf1a1af2af16e8d52f150f215f150a249f1252fbff117938af0edf4d1f0bd20b8f0bcb441f0bae849f0804683f075408df03ed30ff033f81ef033c1c0f025b1ffefe3cc6aefde4be6ef7c6097ef7219beef4c52a8ef110edfeef85ed6eeac7199eea2d080ee2bb5d3ee1ba9f7ee1b3d80ee197188ede6e999ede01e42ed46da2aecdc857cecd0a2fdec9583bfec85bfc0ec7950e4ec4fb91cec1ebf8debf7675eebdb6968ebcf084febc2cad7ebab1b86eb9021f6eb8f6beceb768b55eb4c8d9ceb23d413eafe2cfbeaf586e5eacc0359eaa42ac9ea97b06eea8d318aea207983ea11ffeae9fafa9be9ce2bbfe9b6eb25e9b08117e9ab12aa
  | 7, 38 => 0xf68a9d43f68958aef6876636f67b0e4ff66e7a16f6435517f61cbdb1f611ac62f608d64af6061a6cf5f3e0e4f5c03968f5beb873f5ad865ff5ab69cff59d00e4f58c1178f5594631f557342bf54b6f3ef4f8ba94f4f77845f4f36478f4de2803f4d6917df4cd0940f48905e3f484ea1cf4838cd5f47cca0ef466c7ccf45e3434f456624df4526661f4509119f4382dddf434d2a1f430c1e2f42ab945f423dde0f3f99499f3f92822f3e5ef75f3e380fcf3dbeb7df3da08e6f3cd0355f3b2c308f37f2886f37035a1f355ebaef353c8b4f34ee06af31399b1f303ef82f2e049d0f2d12f01f2ae8d9ff2875fe3f268d355f23789c3f2297bdaf2092e31f2003c17
  | 7, 39 => 0xfdd31be5fdd1fd28fdb6ccf3fd920598fd685827fd5ceb81fd5c5637fce7e8abfcdc599efc950993fc693050fc674350fc2e3b2ffbda333ffbc052effbbac15efb9d94fafb83a999fb69beb9fb62eb30fb1866d8fafbb09bfaf22f98fab47c1ffaadd1dbfa7026dbfa6c40fbfa375345fa20e9edf9f9321af9ede85bf9d34529f9c3da17f9c21b76f9af9a24f949e6a8f93a4babf938bc7ef913973ef90740aef8c424baf8bc1fe6f8ad9a4ff8a6df37f8533437f7ffa3daf7f90269f7bca62bf7a9d6f4f7a27831f7a0bd42f77efbf5f778083ef7715dfaf753b118f712b7a6f70ad3ebf6ed4381f6ec48bdf6b2cdd5f6ac083ef6a352b5f6a16fa6f6942d7f
  | 7, 40 => 0xfff09b78ffecae26ffc345d9ffa2ca34ff9eb266ff6854f6ff27a048ff25e410fed251fbfe9e0f6ffe82195efe7e5789fe6a321efe340867
  | 8, 0 => 0xab4b0400ab3dc890a6f2ba00a6d03160a692acb0a1d3f570a1c270d09ea54f009b3b5a2097fbce309787fa40969b65c08d96896085a63850840f8b6082676e2081d600007e797a6077bd630072ee8fc070ea84d06f8c65406f28f8006f2211006ec302b0697c5c5067d0ac20640a8a8063efc00062d427b05ad804e05a3ccca053731230536905c04c6d9550495e24a0462e5cb045ff93c045c08310459a41b04152ab203b0233a03af7e69038bcbba0361fc4f034096e102fe4b1902f017b002e9c0970264e3e6023f935702141e1801d380ce01cc040501c0640c01b61bb501a2052701287f1800c78fb9009f20200088e64b00696149003e9fb40002fecb
  | 8, 1 => 0x14a278731451798514277d8b141c6c3c13d253a113aec90f136b67d6136638d7133a298f13382da21324ade412e1a7e2129a63bd12757bea1225d94d1204547311ef8f1411ae4df011a5bb9a118d7c84118b5b1a117af57b1165b07e113fd63d110dbdc710d80f231091c72b105b2117103c81690ff3c8a20febee640fb301df0fafedc10fa6dcba0fa6aace0f5defdc0f1884d50eda0d3e0e891a7f0e0ac7bf0dda92540dcb75420d7258c50d629c640d55534a0d45d8130cfe0fa30cbc791b0c8e22330c46ad8c0c4275ce0c424f8e0c3765b00c359c1e0c3382bf0c1256550c0c2d820baf37b10b56227d0b3d3b810b1b39110ae73bb40aca57660ac818af
  | 8, 2 => 0x1f7407dc1f6291dd1f6186e71f5e24071eff685c1eef052a1e8356941e614bf21e59ab6c1e4f268e1d107a491cfee3f11cf219421ceaf93b1cd04a6f1cb6841e1ca598921c9184271c66f8a91c51b0931c3acdba1c3483d41bf1a4941bb4496e1b8ef7b71b6c52821b6be99b1afcf6a81af3bcb71a6a8be61a47fa961a3998ca1a20723219ce66f419b039d219abb75c19a6a44419a30d12195bd45d18c4ecb5185bc132183a1b5617bdec2f177cdc661769dce21758e01d16bddd6a16974ddc165a4e08164f7b6a163241e316023be415f4e63b15a422ca1599452d15887434157bd6e81578f534156800731547c219151e2b7914e6ddd814ad8b7c14a48671
  | 8, 3 => 0x298024ef29692a9029625f922956aa6c294aa70a2926ebc5290cf43028f0f19a28c422be2876683928672efe2855a9d028540216282972c6281ed78228000c8727e23a1127e112f327d07af527cc4ad827c4aafa27831e93272879e22714538a26fa2e8e26b2e6622693070026871ef82665dc68264451e3260afbe825df45d125684bdf256278f2254a4cf32540d5192539e66324b5e8e4241faae123d7dfa923b5d79c232f1baf232dff0a22b8c15222a76b3b22a2d1f02247b6b621bfc7e021ad83dc219c89f92167e6ac213668e820e72c4520bea25f20aa089220969f65207963bb204a02df2011c0ce20015b2f1fc78f7e1fc63bf11fc202921f8e2474
  | 8, 4 => 0x37748af73759b0fc3754e17e371c1c5836fccded368be4ac36849dfb36736ef535fadbea35eafd8c35959c1835809442357cd31e35394c16351bb14e34fc116b34ec421c347535df343ba28233eeb19333b99e7d33b987f8335d0d01330e30503276b3e831e5fcb031609d7b31605eab313f2706312a659e30ebfdfb309285f82fa445072f9940a12f3c13a62f15f25f2ec04e8f2ebff71b2ea988cf2e9808942e6c38ea2e213d662daa357a2da0df0d2d587f3a2d34c4f12ce011202cd037e52c9171062c5f5ba42c3362922c08120e2be931342be0aecb2b7491b42b6b5e552b32fe422aed5e5d2aa6e4902a9f0e702a6dc1992a6609582a1d8b2929fb8de1
  | 8, 5 => 0x40ac12b4406746364057b245402a66b33ff0e56e3fc13f943f807b8f3f660e0f3f54d3ec3f45043a3f3db45e3f2b894b3f18ebac3eda10bf3eb485a13e5ee8e73e4693043e3f9a7c3e2c57a23e0166703df874043db63b843d57dec33d35c7273d22ecb93d0d42c93ce199c13cd311d83cb075153c9c6dd83c51cf7d3c5159973c312aff3c143fd93c130ee03c11454e3c06697e3b8ae0e13b1ff75e3afc530f3ad91ff93ab0b85d3a2347b23a0e5dd739eca22639d2296b39c56f6939661dda394df9c6392d4a443914e5b638d174be38c7938b38c160e438bbcecd38a7e687387aa06f3851a43538490b5e3826c65738086ab637edd7e837939dfd3791bb1b
  | 8, 6 => 0x491642ce49121e0c490ff7cc48f6a41748a9ad6647f31c6447f1890d47df6d1f47d45f7a47cba84b47a40a6a479b4b6a477f4f88476e91e34767e1c2475135364729728b471f9864471dc7004701062346f678f446e61f9d46d809e945f7ff9045db473245d76cdb45aa940445a2820c4598a226452e874c44f9d4a944eddc6244e81a6e44e232a544a2f93e448dd021448cd258442b6de144224d0e43b1e36d43a41a2043942626438bd9494386d7ba435737de433a06ab42fad6dc42c0bdb142a61a39428ae1754278fbf2425c81fe4259bd86421356184201827d41f0f98241e372b541c6a3c541b03c594189f7204168cb83413c9dd041330a3040cb2394
  | 8, 7 => 0x5440d1a3543f5a0f54394bdb542aa3cd53e96ae553e0f7f253dcd4d753c0165653a57918539cd1f85395007f52eeb15852abad1452a4c00e52a07ea1523db5535230208e521aa4e352128c045200f17d51b697a551892d0c517ddec65126c9785101fbb050e50b9650aad10950a16b14508d943e5046fd2a50207bf94fc9120b4f845e804f7483ad4f6f39334f3278684ef230734ee501a04e9ca1cd4e77a1d64e2565b14e16d4b14e06e1434dfecbb04dee9c0c4dcca4f04d6076734d57216a4d0a8d594ccdc2724c6cefb04c5a8a8d4c1f4a024bb4f5544b8419324ad7bf4b4ab790b34a7fd9964a7f689d4a770fa2498044164962fa154961c107493473eb
  | 8, 8 => 0x5e77223e5e5dcebc5e577de65e1a807d5e0eebbf5e0357bb5df49f565de771575de681085dc6304a5da6afb85d565aa75d451d8d5d2c36325cec078b5cd8eb5b5cc965bc5cc463cc5cbc53255c9aab1a5c7e8bb85c3b04d45bf4daf05bc48fba5b8e50d85b55b6fa5b30c4b95af8b9ca5af355645aaa406d5a8293515a5c19715a3b5b085a003e8459f9345959d896f559b83dea59879bba59043ee958d170a25899041158881bd9585c43f05811ecd3580775265806a9ca57e826bb57d9d19157c51660577d09cb576717ae575ec7c357263d1256bc9781567967f756700410565fd3e155e6a51855e2dcb155e0e26b55a42cb4559d9d1154976a0b544865cf
  | 8, 9 => 0x6aec79e76a6b9ce46a4266946a3b59a26a178cde6a10bdee69abbfd569933ef56973324f696bfbfe68e27f25682e38ef6826e3706812bc0968037a3067f8a625676f472d6738c555671f69c566ea402a66e8704566b910f066a6e74766a6208c668b237f666aef996666a1096636be6e65faa44065f8f518659dd5c2657145486541b36664ed93e964de0e4464db46f7649b5a71649a7c876497d9cc6436cc18642402c5641ea6a5639547ad62f34a9c62ce076c62915dc8628c90476289cbb7627e5b4962642fbc624f608a621b66336218ef7661a9103860c41b076074954e6069a751604b10675fd71efb5f6b714a5f63dab05f13f9f25f10cacd5edc7b95
  | 8, 10 => 0x73f9075073f0e17173bafa4273b6c09773678279731e3f8072e6d0ae72c6d69b727898ab726c26147212ff1a71faa72171f1356c71eb9c4a71e316c271d1f3dd71a3d26e71649e8c715a596d7117c37c70d5c63e70c3a41470ad6ece708896f570254bb46fb2c5e96f6137856f3fba506f2d95066ef00d056ec5bb9b6eb8e9886eb318436e821f106e3bcd366df9f1116da76bba6d942d026d7ae6776d6e4f056d6569566d58487e6d4d31cf6d34cba86d157d3d6cbcaa116c96d60c6c8c1e456c75cd386c10b05c6c09f0f46bfb5a8e6bf6cb7e6bb29be66bac88196b8dfc276b7fdeab6b4f2fea6b4466116b42b8d96b38eebe6b0702946b05fd2d6af65a58
  | 8, 11 => 0x7ce8d3187c9fb36f7c88e2e17c4219467be01a067bc2f1937bace4d67baa48dc7b9cd9617b95da117b6ac6037b47723f7b34f57f7afc607d7aa7d06b7aa51eb37a7d31327a7857107a25bdaf79e3785d79c8023d798d684879456d1b793ea34578dfc1d3789df292786a5fa5785d77997858248c783d1cad7833460c7815d67d77f03b5d77e48fbc77bd8a8a77af2946779d2f97778a6b617782cf2877653a5f775adc957749a729773261ad7726ff4476cb3bfa76b6bb7a7688f5df76783edb764ed2be7620e92d7608f93a759974a7753f76a47520245a7512660f74e9360474e0f48b74b9ff9e74b17eb57480594d747e274d747092ad7463c2627421c6fe
  | 8, 12 => 0x861f698a85ef9b2385d00cdd85b5fe138553510a855052268547efcd85294c618521dfff84f432d684ad407f84a500a0849e9572846c04d78458bbb38456359f83f83d3c837cb696836f9bb883585d19834065528340458e8331e5a5832916a18309c83683078fc782c6dc73829528b68280693e823de9e6820bc9be81622191815beeea81478ce38119c1be80a896298075e2668074a0ce804ad1a080426dff802a90f17fcf46657fb6cefb7fb1dc527facfbc07f5ea3107f5ae4a47f4a09c87f3cd2a27f33d4827f1c8de77f01a9f57ee14f6c7ec0aad07e8202f17e784afd7e31ad187e1321787ddd02627dda74e07dd37d647dce07847dab3e7f7d83de6d
  | 8, 13 => 0x911a29f890f6e87c90ea588b908cba9e9086bea19063d43f8ebf090a8eaa15048e7578808e71fae18e53a9528e5297e38ddaf89f8dcbe8ee8dade4aa8d31a9868d27605e8c7931838c6844898c64ecaf8c59e3188c40eab28c2c44368c1967b38bd084208baae22f8baa686f8b999d1e8b95cce18b948ef68b2e97008b1624028b0f48958b0c6de98b02e5ac8ae2a6738ac87efa8abedb3a8a85e99d8a6b1b168a4546958a334a8a89cdd7f38957eef6892e361f88fe0c3988dcf3d288ba222c88b7d1998874ad41885e53e08855b54887e9b46087cec44287a469be8777a5bf876f87a986ed806886c4dc0986bf09f286b9abc086975f7a863b7d1186287eac
  | 8, 14 => 0x9bf05d9b9bea7dd19be3c1af9be23c5a9ac6c5c79a6a51029a5b24e69a4a50339a465f289a3b188199de575d99c83b41999c89b699690c27995c1d48993b55c49935b427991faec398f180ca98d711b998ce8df498bf83fa98aa0d1898a4a5c8980cedb79809e21f97e0557897a3c05897888bc997823faa9743f3f3971d5c0a97146e8596fb12f596a428499691963f9680bfcd967504ad960457dd95febf9e95d8b57895d48ed295aee668955bc07c955603e2951dc52e95028f0694ba2b8b9466213593e4b101937a988a92f26a8b92a34a739237cba59207ec7791f4ad5b91e78af391dec2cd91cd7ff191c1a3dc91ae6ec291ad4cf19198c79c914d4227
  | 8, 15 => 0xa79933baa782b848a75e147ca6ef72ada6de0a8ca6c61e1ea69474b9a69264aaa67e4b98a5e11150a5df8ba4a5dba8b3a5d692a9a59cde46a5575da5a545fcb3a5404c30a536c01ea5333deaa51c28caa50b2a7ba4f94e22a4bc9dbba4354c1ca38c99e0a3674c38a361e62da2f2fe7aa2da584fa2a9554ca2730f13a26cabc7a25069dea1cb34efa1ca04dba19479bda151461ea09f0737a07f6a58a07b130fa03febb9a039a0dda0303c2e9fca57c29fab45219f13f5fd9efb2e759edd59419ec7c90e9e96a96b9e514b8b9df00ea39dead8ec9de1783d9da1f4c69d9ebedb9d92bebe9d1b2c9f9d0cb88f9cfbde349cdc78079cd8fd979ca0bea69c24836b
  | 8, 16 => 0xb2bf8df0b26bfff7b264c8b9b1dcc42bb1d88b56b160be03b12fbb00b124535ab0e75b2db0bdc282b0b5f44fb0506b23b04d41ecb000fe5eafea2aeaafb99b13afb92e9cafa0869faf7f545daf064ccbaec6516dae83be7fae6e9419ae6e6326ae52693eadecd830ada90f42ad9de8ddad79806ead771e5cad4e2ec2ad17e409acf493b0acc446ebac766ba3abcdff41abadb375ab896928ab866158ab7f2d4bab6168a5ab5673e4ab032519aafab23caade99a3aad809adaa9a885daa611753aa40e17aaa07e816aa0770f8a9fbf42ca9b017b9a986e509a9187f5ca911288da8f215aaa8f0b6b6a8c27fc1a8984e34a82292b2a818c5dda7e35b86a7a77b27
  | 8, 17 => 0xbe5f4f32be4000c7be3f9450be3dc858be2a0786be270861bdfe1b49bdb6a1cfbda7921ebd7b7e19bd3671dfbcf4f9cdbcdf1a34bcd8cef2bcc002c4bcba6917bc914c5ebc48a66fbc16261bbbd8fd5cbbc30ee2bb9cad58bb55a9d0bafcd157bae3bd71bacb8b98bac3b7d0baa03fdbba63bd13ba0df78cb9f9b62fb99410c6b8faaaa9b8cc576fb8aa8d41b89c897bb884093cb7ee72f3b7d5b8d2b6a3d870b69a3f36b68471b2b6748299b6434d78b6254111b615747db5fb12bab5e5e840b583e091b56d423bb5647040b5371dabb4ef796eb47ad9eeb41ca47fb3e76d06b3a98756b3a28e7eb385e789b3462f17b3311d88b32e06b0b32c30ffb32a467b
  | 8, 18 => 0xc7fc9c00c7ce2dc4c7a1cec6c77faef7c7596ef3c740b4f0c6b8c54ec6b07c4ec6adaf7ec6738c88c633e951c630cc8bc60a83f9c6078198c5d010efc5619111c522e571c4fae84dc4f94da9c4f43e09c4bfe976c4b59df1c48db83ac4789cdcc4487dfac441ca65c423fdbbc40a4645c3f3a7efc3f15a25c3c5b11dc3948c71c374086dc33eb8fbc31901c8c2aead1ac21fc73bc1f3b1d3c1f33038c1d3af03c1b3713dc18254a1c17c78edc17b3f0fc15bf0a4c13c28fbc118a86fc0d291acc0767496c06329dfc05b29b8c0581890c050604fbfc9043fbfc6a140bfb321dcbf74a209bf67fc7cbf241132bf1f469abede7e32bed6d0d7be9ab23abe6b89ba
  | 8, 19 => 0xd3670d93d32fe24ed31c2728d2c90410d2b856f1d2b24dc2d2960bd9d2624941d1c7619dd166a199d155d137d13bc3f1d13512ced1235dcad1040f5fd0f623e0d0dd81f2d0c376f0d0a62cefd07ab067d07a1787d039d6f1d02f5fead01bdeccd0169d25cfd176d8cfc00ff9cfa00f99cf5997f8cf3dc20ccf1ca107cefec555cee49b55cee18f6cce8821c6ce6c2417cdc59f61cd61c471cd41802fcd416eb1ccb940b2ccb82137cc5331d2cbc795b8cba323f1cb657fe8cb618d34cb4bade5cb456df5caecedb4cacf0c23cab22251ca9f30deca68e9cbca464b2fc9ada6efc9a1d8bcc95d134ec94b24a8c933961cc8fbb0acc8be1853c8aa3724c8906e0f
  | 8, 20 => 0xddf76ac5ddba4ae3dda306bbdd84b872dd5ebe0fdd4719dddd33ff3ddcf289cbdce0cfebdca9067fdc9f585ddc79141ddbf474a5dbf14eb3dbeffa23db71ab30db567218dae8464bdad83359daa9da22da60fc54da514801da2989a5da0843ead9e7f2e8d9d79d5cd9c91a02d9973b54d978ee12d9735368d906ad7ed8a14b62d87e7f7fd86a1bc3d8283e70d819fe37d8043741d7db514ad787700bd72badebd70ad9f0d6ac7f15d6825c83d66c9d4ad65d2d27d6589b09d6560a9dd64196dcd628347ad601e66ed5dfd4a7d5dcbe3dd5788776d570da04d56385fad55ae72cd50b5b2bd4f3b7fcd4b1a816d43799a7d3ed91dfd3e1292ed3d138fbd3b0228a
  | 8, 21 => 0xe72e106be725041be71f037ae71d1baae71504e9e709f652e700806ce6f89a5ce6e5ef06e6e32207e65be4f4e65b1678e6466259e5dfec0ce57bd6d6e578dcc9e5732ee5e553a332e5120986e4f3a8d7e4dc876ae47d89cee46f690ce46323f1e43cabd1e42934e9e3ff85ffe3f6aa71e362a314e34b63b6e3380dcae326310fe310e216e30b2009e2f3c51ee2d82c96e2ca8c61e2b78cdde2b74b4ee2a3e031e29c05e7e28f1af3e273f793e236bb04e213e5e4e1ed7347e19f4c4be0a9ae3ae0a53bbee0405ea9e03fbb9ee03f6b70e0262f33e018c0e4dfdc36ebdfc83041dfb587fedf954443def5211bde7d95bede1a834ade0e176ade05faadddfc2243
  | 8, 22 => 0xf0dc6f23f0c095ccf0bd20b8f07a57b0f06a2b5df059d3adf042e7e8f033c1c0f025b1fff0138211f007f9d5efe444b9efcda6e5efc7662def7c6097ef566a9aeec4575aee7ccbaaee3af862ee1ba9f7ee197f74ee03fbe9edfc43caed9dc1b1ed8f4ca4ed6964a5ed1d5fccecd3cc46ec966fc1ec4ce602ec3a2824ec28170aec06abfdebdb6968ebd84682ebbbeb06eb768b55eb6a4a73eb27942aeb0bfb93eb054803eaf3431deaf2bf16eae673edea9f776eea97ee80ea7be90bea6b151eea52f6fdea52d8c3ea424883e9ea6938e9d490a2e9c16110e970a7a3e8ddcfc9e88d2794e86a22eae844c7c1e83ac0fae8071f8ce8010082e7f43b8be7b16202
  | 8, 23 => 0xfd5c5637fccfbcc9fcb1e6cdfc2c68defc242765fbe2c517fbb39a88fbadf6affba742b4fb557e15fb194754fb0c9185faf1f502fa793df5fa77d78ef9dd918df92b6a14f918fb9ff901cb78f89da6fef8376d7af7f0a1a8f7e65623f6ecd2f7f69fa519f6876636f6368a68f611ac62f60f9281f5b1ca83f5ab69cff59d00e4f57f0010f539e004f52349e4f5046735f4f26090f4d8eaadf4c3a77ef489117ff4526661f424de39f418e304f3f99499f3e7ffedf3da08e6f3b92da3f39d169af37b3450f37035a1f341a1dcf339fe58f303ef82f2da43b6f2c31185f268d355f24a356ef2412a05f1d8ddadf15abfb8f150f215f109c26af102de84f0e1b6ba
  | 8, 24 => 0xff4f6d0eff273167ff024ea3ff00bd64fef92823fedc36b0fea6ea18fe8cda03fe850a5efe82ca5bfdf711b3fdba7e16
  | 9, 0 => 0xfc2c68def7f0a1a8f15abfb8f025b1ffedfc43cae9d490a2e19f4c4bdce0cfebdad83359d3b0228ad0c376f0c3948c71c0581890be5f4f32be4000c7bdb6a1cfbaa03fdbb7d5b8d2afb99b13ada90f42a9fbf42ca59cde46a09f07379cdc780798ce8df490f6e87c8ebf090a8ddaf89f861f698a7afc607d77bd8a8a74e0f48b6c96d60c671f69c55bf4daf05b30c4b95aaa406d58990411565fd3e152a4c00e5230208e4ee501a04e9ca1cd4962fa15438bd9493cb0751537939dfd35959c1833b99e7d2c5f5ba42a1d8b2927831e93260afbe821ad83dc1cf21942151e2b791225d94d11ae4df00dda92540c3765b00baf37b10697c5c5
  | 10, 0 => 0x8ddaf89f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccc0000000000000000aaaaaaaaaaaaaaaa000000000000000055555555555555550000000000000000333333333333333300000000000000000f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ff00000000000000000000ffff0000ffff000000000000000000000000ffffffff
  | 0, 1 => 0xff00ff0000000000ff00ff000000000000ffff000000000000ffff0000000000000000ffffffffffffffff0000000000000000ffffffff000000000000000000000000ffffccccffffcccc0000000000000000ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f0
  | 0, 2 => 0x5555555500000000000000000000000055550000000000005555000000000000333333330000000033333333000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000000000000f0f0000000000000f0f000000000000050505050000000005050505
  | 0, 3 => 0xfafafafa00000000fafafafa00000000f0f0f0f000000000f0f0f0f000000000cccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa000000005f5f5f5f000000005f5f5f5f00000000555555555555555555555555000000005555555500000000ffffffff00000000555555550000000055555555
  | 0, 4 => 0xffffffffffffffffffffffff00000000ffffffffffffffff0000000000000000ffffffff0f0f0f0fffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000f0f0f0f000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff0000000000ff00ff00
  | 0, 5 => 0xaaaa0000aaaa0000aaaa0000aaaa0000555555555555000055555555555500005555000055550000555500005555000033ff000033ff000033ff000033ff0000333300003333ffffffffffffffff0000333300003333000033330000333300000f0f00000f0f00000f0f00000f0f000000ff000000ff000000ff000000ff
  | 0, 6 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff000000000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff00000000000000000000ffff000000000000ffff000000000000ff000000ff000000ff000000ff000000f0f00000f0f00000f0f00000f0f00000cccc0000cccc0000cccc0000cccc
  | 0, 7 => 0x330033003300330033003300330033000f000f000f000f000f000f000f000f0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffff00000000ffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff00000000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff0000ffffffffffff
  | 0, 8 => 0x55005500550055ffffffffffffffff00550055005500555555555555555555005500550055005500ff00ff00ff00ff00550055005500550055005500550055005500550055005500000000000000000055005500000000005500550000000000333333003333330033333300333333003300ff003300ff003300ff003300ff
  | 0, 9 => 0xaa00aa00aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa00aa0000000000aa00aa000000000055555500555555005555550055555500550055ffffffff00550055ffffffff005500555555555500550055555555550055005500ff00ff0055005500ff00ff
  | 0, 10 => 0xff00ff00ff00ff000000000000000000ff00ff0000000000ff00ff0000000000ff000000ff000000ff000000ff000000f000f000f000f000f000f000f000f000cccccc00cccccc00cccccc00cccccc00cc00cc00cc00cc00cc00cc00cc00cc00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa
  | 0, 11 => 0xff00ffff00ff0000ff00ffff00ff0000ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff0fff0fff0fff0fff00ff00ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00f000f000f000f0
  | 0, 12 => 0x5050505ffffffff05050505ffffffff050505050505050555555555555555550505050505050505050505050505050503030303030303030f0f0f0f0f0f0f0f0303030303030303030303030303030300ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffff0000ffff0000ff00ffffffffff00ff00ffffffffff
  | 0, 13 => 0xf0f00000f0f00000f0f00000f0f00000f000f000f000f000f000f000f000f000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0555055505550555055505550555055505055555050555550505555505055555
  | 0, 14 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f0f000000000f0f0f000f0f0f000f0f0f000f0f0f00
  | 0, 15 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 1, 0 => 0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0fffff0f0fffff0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f
  | 1, 1 => 0x1155115511551155115511551155115511115555111155551111555511115555111111115555555511111111555555551111111111111111555555555555555511111111111111113333333333333333111111111111111111111111111111110fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ff00ff00ff00ff0
  | 1, 2 => 0x330033003300330033003300330033003030303030303030f0f0f0f0f0f0f0f03030303030303030303030303030303022aa22aa22aa22aa22aa22aa22aa22aa2222aaaa2222aaaa2222aaaa2222aaaa222222222222222222222222222222221f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f15151515151515151515151515151515
  | 1, 3 => 0x333333333333333333330000333300003333333333333333330033003300330033333333333333333030303030303030333333333333333322222222222222223333333333333333000000000000000033333333000000003333333300000000333300003333000033330000333300003300ff003300ff003300ff003300ff00
  | 1, 4 => 0x3333333333333333cccccccccccccccc3333333333333333777777777777777733333333333333333f3f3f3f3f3f3f3f333333333333333333ff33ff33ff33ff33333333333333333333ffff3333ffff333333333333333333333333ffffffff3333333333333333333333333333333333333333333333333333333300000000
  | 1, 5 => 0x33ff33ff33ff33ff33ff33ff33ff33ff33ff000033ff000033ff000033ff000033cc33cc33cc33cc33cc33cc33cc33cc3333ffff3333ffff3333ffff3333ffff3333cccc3333cccc3333cccc3333cccc33333333ffffffff33333333ffffffff33333333cccccccc33333333cccccccc3333333333333333ffffffffffffffff
  | 1, 6 => 0x5550555055505550555055505550555055445544554455445544554455445544550055005500550055005500550055005454545454545454545454545454545450505050505050505050505050505050444444444444444444444444444444443f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
  | 1, 7 => 0x555555554444444455555555444444445555555500000000ffffffff00000000555555550000000055555555000000005555555500000000000000000000000055555500555555005555550055555500555550505555505055555050555550505555444455554444555544445555444455550000555500005555000055550000
  | 1, 8 => 0x5555555555555555555500005555000055555555555555555500550055005500555555555555555550505050505050505555555555555555444444444444444455555555555555550000000000000000555555555555000055555555555500005555555555005500555555555500550055555555505050505555555550505050
  | 1, 9 => 0x5555555555555555aaaaaaaaaaaaaaaa5555555555555555777777777777777755555555555555555f5f5f5f5f5f5f5f555555555555555555ff55ff55ff55ff55555555555555555555ffff5555ffff555555555555555555555555ffffffff5555555555555555555555555555555555555555555555555555555500000000
  | 1, 10 => 0x55555555ffffffff55555555ffffffff55555555ffffffff000000000000000055555555aaaaaaaa55555555aaaaaaaa55555555777777775555555577777777555555555f5f5f5f555555555f5f5f5f5555555555ff55ff5555555555ff55ff555555555555ffff555555555555ffff5555555555555555ffffffffffffffff
  | 1, 11 => 0x55775577557755775577557755775577555f555f555f555f555f555f555f555f5555ffff5555ffff5555ffff5555ffff5555aaaa5555aaaa5555aaaa5555aaaa5555777755557777555577775555777755555f5f55555f5f55555f5f55555f5f555555ff555555ff555555ff555555ff55555555ffffffffffffffffffffffff
  | 1, 12 => 0x77777777777777777777777777777777666666666666666666666666666666665f5f5f5f5f5f5f5fffffffffffffffff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5757575757575757575757575757575755ff55ff55ff55ff55ff55ff55ff55ff55aa55aa55aa55aa55aa55aa55aa55aa
  | 1, 13 => 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a88aa88aa88aa88aa88aa88aa88aa88aa888888888888888888888888888888888888888888888888000000000000000088888888000000008888888800000000888800008888000088880000888800008800880088008800880088008800880080808080808080808080808080808080
  | 1, 14 => 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000a0a00000a0a00000a0a00000a0a00000a000a000a000a000a000a000a000a00099999999999999999999999999999999
  | 1, 15 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa88aa88aa88aa55aa55aa55aa55aa55aa55aa55aa55aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa00aa0000000000aa00aa0000000000aa000000aa000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
  | 2, 0 => 0xaaaa8888aaaa0000aaaa8888aaaa0000aaaa888888888888aaaa888888888888aaaa888800000000aaaa888800000000aaaa5555aaaa5555aaaa5555aaaa5555aaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa00000000000000000000aaaa000000000000aaaa000000000000
  | 2, 1 => 0xaaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa0000aaaa0000aaaa8888aaaa88888888888888888888aaaa8888aaaa88880000000000000000
  | 2, 2 => 0xaaaaaaaa00000000ffffffff00000000aaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaa000000000000aaaaaaaa00000000aa00aa0000000000aaaaaaaa00000000a0a0a0a000000000aaaaaaaa000000008888888800000000aaaaaaaa000000000000000000000000
  | 2, 3 => 0xaaaaaaaa88008800aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa00000000ffffffffffffffff
  | 2, 4 => 0xaaaaaaaaa0a0a0a00000000000000000aaaaaaaaa0a00000aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa00000000aaaaaaaa888888888888888888888888aaaaaaaa888888880000000000000000aaaaaaaa88880000aaaaaaaa88880000
  | 2, 5 => 0xaaaaaaaaaa00aa00aaaaaaaa00000000aaaaaaaaaa00aa00aa00aa00aa00aa00aaaaaaaaaa00aa000000000000000000aaaaaaaaaa000000aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa00000000aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0
  | 2, 6 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaa00000000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaaaaaaaaaa00000000000000000000aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 2, 7 => 0xaaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0
  | 2, 8 => 0xaaaaaaaaaaaaaaaaa0a00000a0a00000aaaaaaaaaaaaaaaaa000a000a000a000aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa8888888800000000aaaaaaaaaaaaaaaa8888000088880000aaaaaaaaaaaaaaaa8800880088008800aaaaaaaaaaaaaaaa8080808080808080aaaaaaaaaaaaaaaa5555555555555555
  | 2, 9 => 0xaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaaaaaaaaaaaaaaaaa88aa88aa88aa88aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa0000000000aaaaaaaaaaaaaaaaaa000000aa000000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa0a0a0a000000000
  | 2, 10 => 0xaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaa88888888aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa000000000000
  | 2, 11 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00
  | 2, 12 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee
  | 2, 13 => 0xaaaaaaaaffffffff00000000ffffffffaaaaaaaaffffffff0000000000000000aaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaafafafaf
  | 2, 14 => 0xafaaafaaafaaafaaafaaafaaafaaafaaaaffaaffaaffaaffaaffaaffaaffaaffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaaaaaaffffffffffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa
  | 2, 15 => 0xc0c0c0c0c0c0c0c00000000000000000c0c0c0c000000000c0c0c0c000000000c0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaabbaabbaabbaabbaabbaabbaabbaababababababababababababababababaafafafafafafafafafafafafafafafaf
  | 3, 0 => 0xcc00ffffcc00ffffcc00ffffcc00ffffcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000000000000000cc00cc0000000000cc00cc0000000000cc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 3, 1 => 0xcccc8888cccc8888cccc8888cccc8888cccc3333cccc3333cccc3333cccc3333cccc0000cccc0000cccc0000cccc0000cccc0000cccc00000000000000000000cccc000000000000cccc000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc88cc88cc88cc33cc33cc33cc33cc33cc33cc33cc33
  | 3, 2 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc88888888cccccccc88888888cccccccc33333333cccccccc33333333cccccccc00000000cccccccc00000000cccccccc000000000000000000000000cccccc88cccccc88cccccc88cccccc88cccccc00cccccc00cccccc00cccccc00ccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 3, 3 => 0xcccccccccccccccc0c0c0c0c0c0c0c0ccccccccccccccccc00cc00cc00cc00cccccccccccccccccc0000cccc0000cccccccccccccccccccc00000000cccccccccccccccccccccccc0000000000000000cccccccccccccc00cccccccccccccc00cccccccccccc0000cccccccccccc0000cccccccccc00cc00cccccccccc00cc00
  | 3, 4 => 0xccccccccccccccccc000c000c000c000cccccccccccccccc8888888888888888cccccccccccccccc8888888800000000cccccccccccccccc8888000088880000cccccccccccccccc8800880088008800cccccccccccccccc8080808080808080cccccccccccccccc4444444444444444cccccccccccccccc3333333333333333
  | 3, 5 => 0xcccccccccccccccccc88cc88cc88cc88cccccccccccccccccc00cc00cc00cc00cccccccccccccccccc00cc0000000000cccccccccccccccccc000000cc000000ccccccccccccccccc8c8c8c8c8c8c8c8ccccccccccccccccc0c0c0c0c0c0c0c0ccccccccccccccccc0c0c0c000000000ccccccccccccccccc0c00000c0c00000
  | 3, 6 => 0xcccccccccccccccccccccccc88888888cccccccccccccccccccccccc00000000cccccccccccccccccccccc00cccccc00ccccccccccccccccccccc0c0ccccc0c0cccccccccccccccccccc8888cccc8888cccccccccccccccccccc0000cccc0000cccccccccccccccccccc000000000000ccccccccccccccccccc0ccc0ccc0ccc0
  | 3, 7 => 0xcccccccccccccccccfcfcfcfcfcfcfcfccccccccccccccccccffccffccffccffccccccccccccccccccccffffccccffffccccccccccccccccccccccccffffffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000cccccccccccccccccccccccccc00cc00ccccccccccccccccccccccccc0c0c0c0
  | 3, 8 => 0xccccccccffffffffccccccccffffffffccccccccccccccccffffffffffffffffccccccccccccccccffffffffccccccccccccccccccccccccffffccccffffccccccccccccccccccccffccffccffccffccccccccccccccccccfcfcfcfcfcfcfcfccccccccccccccccceeeeeeeeeeeeeeeeccccccccccccccccdddddddddddddddd
  | 3, 9 => 0xdddddddd55555555dddddddd55555555dddd5555dddd5555dddd5555dddd5555dd55dd55dd55dd55dd55dd55dd55dd55cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fccffccffccffccffccffccffccffccffccff00ffccff00ffccff00ffccff00ffccccffffccccffffccccffffccccffff
  | 3, 10 => 0xececececececececececececececececeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ddddddddddddddddffffffffffffffffdddddddddddddddddddddddddddddddddddddddddddddddd5555555555555555
  | 3, 11 => 0xeeaaeeaaeeaaeeaacc00cc00cc00cc00eeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaeeaaeeaaeeaaeeaa0000000000000000eeaaeeaacc00cc00eeaaeeaacc00cc00eeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaaeeaaeeaa00000000eeaaeeaa00000000eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ee00ee00ee00ee00
  | 3, 12 => 0xeeeeaaaaeeeeaaaa0000000000000000eeeeaaaacccc0000eeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeeeaaaa00000000eeeeaaaa00000000eeee0000eeee0000eeee0000eeee0000eecceecceecceecceecceecceecceecceecccccceecccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 3, 13 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee00000000eeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaaeeeecccceeeecccceeeecccceeeecccceeeecccccccccccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaacccc0000cccc0000eeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaa
  | 3, 14 => 0xf000f000f000f0000000000000000000f000f00000000000f000f00000000000f0000000f0000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeecccccccceeeeeeeecccccccc
  | 3, 15 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00000f0f00000f0f00000f0f00000f0f00000f0f000000000000000000000f0f0000000000000f0f0000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff00ff00ff00ff00ff000f000f000f000f000f000f000f000
  | 4, 0 => 0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f00000f0f0f000f0f00000f0f0f000f000f000f0f0f000f000f000f0f0f00000000000f0f0f00000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 4, 1 => 0xf0f0f0f050505050f0f0f0f050505050f0f0f0f030303030f0f0f0f030303030f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000000000000
  | 4, 2 => 0xf0f0f0f0c0c00000f0f0f0f0c0c00000f0f0f0f0c000c000f0f0f0f0c000c000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f0f0a0a00000f0f0f0f0a0a00000f0f0f0f0a000a000f0f0f0f0a000a000f0f0f0f080808080f0f0f0f080808080f0f0f0f055555555f0f0f0f055555555
  | 4, 3 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f000000000f0f0f0f0f0000000f0f0f0f0f0000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f000000000
  | 4, 4 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f000f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f000000000
  | 4, 5 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 4, 6 => 0xf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000
  | 4, 7 => 0xf0f0fffff0f0fffff0f0fffff0f0fffff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fafafafaf0f0f0f0fafafafa
  | 4, 8 => 0xf8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f555555555f5f5f5f555555555f5f55555f5f55555f5f55555f5f55555f555f555f555f555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00000000f0fff0ff00000000
  | 4, 9 => 0xfaaafaaafaaafaaaaaaaaaaaaaaaaaaafaaafaaafaaafaaa0000000000000000faaafaaaf000f000faaafaaaf000f000faaafaaaaaaaaaaafaaafaaaaaaaaaaafaaafaaa00000000faaafaaa00000000faaaaaaafaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 4, 10 => 0xfafaaaaafafaaaaa0000000000000000fafaaaaaf0f00000fafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaaaaaaaaaafafaaaaa00000000fafaaaaa00000000fafa0000fafa0000fafa0000fafa0000faf0faf0faf0faf0faf0faf0faf0faf0faaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaaf000f000f000f000
  | 4, 11 => 0xfafafafa00000000f0f0f0f000000000fafafaaafafafaaafafafaaafafafaaafafafaaa00000000fafafaaa00000000fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0f0f0f0f0fafaaaaafafaaaaafafaaaaafafaaaaafafaaaaafafaaaaaf0f00000f0f00000fafaaaaafafaaaaaaaaaaaaaaaaaaaaa
  | 4, 12 => 0xfc00fc00fc00fc00fc00fc00fc00fc00fafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaaaaaaaaafafafafaaaaaaaaafafafafa00000000fafafafa00000000
  | 4, 13 => 0xfcfcccccccccccccfcfcccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fcfc0000cccc0000fcfc0000cccc0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0fcccfcccfcccfcccfcccfcccfcccfcccfcccfcccccccccccfcccfcccccccccccfcccccccfcccccccfcccccccfccccccc
  | 4, 14 => 0xfcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfcccccccccf0f0f0f000000000fcfcfcfc00000000fcfcfcfc00000000fcfcfcfc00000000f0f0f0f000000000fcfcfc00fcfcfc00f0f0f000f0f0f000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0fcfcccccfcfcccccfcfcccccfcfccccc
  | 4, 15 => 0xfefeaaaafefeaaaafefeaaaafefeaaaafeaafeaafeaafeaafeaafeaafeaafeaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcccccccccccccccccfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0
  | 5, 0 => 0xff00cc00ff00cc00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff00aa00ff0000ffff0000ffff0000ffff0000ffff000000ff000000ff000000ff000000ff000000ff0000000000000000000000ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefefefefefe00000000fefefefe00000000
  | 5, 1 => 0xff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000ff00ffff00ff0000000000ff00ff0000000000ff00ff00000000000000000000000000ff00fc00ff00fc00ff00fc00ff00fc00ff00fc00ff00cc00ff00fc00ff00cc00ff00f000ff00f000ff00f000ff00f000ff00f000ff000000ff00f000ff000000
  | 5, 2 => 0xff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff000000ff000000ff00ff00ff00ff00ff000000000000000000ff00ff00ff00cc00ff00ff00ff00cc00ff00ff00ff000000ff00ff00ff000000ff00ff00f000f000ff00ff00f000f000ff00ff00cc00cc00ff00ff00cc00cc00
  | 5, 3 => 0xff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff00f000ff00f000ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00fc00fc00fc00fc00ff00ff00ff00ff00fa00fa00fa00fa00ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00f000f00000000000ff00ff00ff00ff00cc00cc00cc00cc00
  | 5, 4 => 0xff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ff0fff0fff0fff0fff00ff00ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00ff00ff00f000f000ff00ff00ff00ff00ff00ff00cc00cc00ff00ff00ff00ff00ff00ff00aa00aa00
  | 5, 5 => 0xff55ff5500000000ff55ff5500000000ff555555ff555555ff555555ff555555ff33ff33ff33ff33ff33ff33ff33ff33ff333333ff333333ff333333ff333333ff0fff0fff0fff0fff0fff0fff0fff0fff00ffffff00ffffff00ffffff00ffffff00ff00ffffffffff00ff00ffffffffff00ff00ff00ff00ffffffffffffffff
  | 5, 6 => 0xff55ff55ffffffffff55ff55ffffffffff55ff55ff55ff55ffffffffffffffffff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff00ff00ff00ff00ff55ff55ff55ff555555555555555555ff55ff55ff55ff550000000000000000ff55ff55ff00ff00ff55ff55ff00ff00ff55ff5555555555ff55ff5555555555
  | 5, 7 => 0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaffaaaaaa00000000ffaaaaaa00000000ffaa0000ffaa0000ffaa0000ffaa0000ffaa0000ff000000ffaa0000ff000000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff88ff88ff88ff88ff88ff00ff88ff00ff88ff00ff88ff00ff5fff5fff5fff5fff5fff5fff5fff5f
  | 5, 8 => 0xffaaeeaaffaaeeaaffaaeeaaffaaeeaaffaacc88ffaacc88ffaacc88ffaacc88ffaacc88ff00cc00ffaacc88ff00cc00ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaff000000ff000000ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaa0000000000000000ffaaaaaaff000000ffaaaaaaff000000
  | 5, 9 => 0xffaaffaa00000000ffaaffaa00000000ffaaffaa00000000ff00ff0000000000ffaaffaa00000000aaaaaaaa00000000ffaaffaa000000000000000000000000ffaaff88ffaaff88ffaaff88ffaaff88ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ffaaff00ff00ff00ffaafaaaffaafaaaffaafaaaffaafaaa
  | 5, 10 => 0xffaaffaafaaafaaaffaaffaafaaafaaaffaaffaaf0a0f0a0ffaaffaaf0a0f0a0ffaaffaaeeaaeeaaffaaffaaeeaaeeaaffaaffaacc88cc88ffaaffaacc88cc88ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaff00ff0000000000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaaaaaaaaa0000000000000000
  | 5, 11 => 0xffaaffaaffaaaaaaffaaffaaffaaaaaaffaaffaaffaa0000ffaaffaaffaa0000ffaaffaaffa0ffa0ffaaffaaffa0ffa0ffaaffaaff88ff88ffaaffaaff88ff88ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ff00ff00ff00ff00ffaaffaaff00ff00aaaaaaaa00000000ffaaffaaff00ff000000000000000000
  | 5, 12 => 0xffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaafaaafaaafaaafaaaffaaffaaffaaffaaf0a0f0a0f0a0f0a0ffaaffaaffaaffaaeeaaeeaaeeaaeeaaffaaffaaffaaffaacc88cc88cc88cc88ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffaaffaaffaaff00ffaaffaaffaaff00
  | 5, 13 => 0xffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaffaaffaaffaaffaaaaaaaaaaffaaffaaffaaffaaffaaffaa00000000ffaaffaaffaaffaaffaaff00ffaaff00ffaaffaaffaaffaaffaaaaaaffaaaaaaffaaffaaffaaffaaffaa0000ffaa0000ffaaffaaffaaffaaffa0ffa0ffa0ffa0ffaaffaaffaaffaaff88ff88ff88ff88
  | 5, 14 => 0xffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ff000000ff000000ffcc0000ffcc00000000000000000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ffc0ff00ffc0ff00ffc0ff00ffaaffaaffffffffffaaffaaffffffffffaaffaaffaaffaaffffffffffffffffffaaffaaffaaffaaffaaffaaffaaffaa
  | 5, 15 => 0xffccfcccffccccccffccfcccffccccccffccccccffccccccffccccccffccccccffccccccffccccccff000000ff000000ffccccccffccccccccccccccccccccccffccccccffcccccc0000000000000000ffccccccff000000ffccccccff000000ffccccccccccccccffccccccccccccccffcccccc00000000ffcccccc00000000
  | 6, 0 => 0xffccffccffccffccccccccccccccccccffccffccffccffcc0000000000000000ffccffccff00ff00ffccffccff00ff00ffccffccccccccccffccffccccccccccffccffcc00000000ffccffcc00000000ffccff00ffccff00ffccff00ffccff00ffccff00ffccff00ff00ff00ff00ff00ffccff00ff00ff00ffccff00ff00ff00
  | 6, 1 => 0xffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffee0000000000000000ffeeffaaffeeffaaffeeffaaffeeffaaffeeffaaffeeffaa0000000000000000ffeeccccffccccccffeeccccffccccccffeeaaaaffeeaaaaffeeaaaaffeeaaaaffccffccffccffccffccffccffccffccffccffccffccffccff00ff00ff00ff00
  | 6, 2 => 0xfff0ff00fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0fff0f0f0ff000000fff0f0f0ff000000fff0f0f0ff000000f0f0f0f000000000fff00000fff00000fff00000fff00000fff00000ff000000fff00000ff000000
  | 6, 3 => 0xfffaaaaafffaaaaafffaaaaafffaaaaafff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff00000000000000000fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff000000000fff0fff000000000
  | 6, 4 => 0xffff0000000000000000000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffcff00ffccff00fffcff00ffccff00fffcccccffccccccfffcccccffccccccfffafffafffafffafffafffafffafffafffafffa00000000fffafffa00000000fffaffaafffaffaafffaffaafffaffaafffaffaa00000000fffaffaa00000000
  | 6, 5 => 0xffff0000ffff00000000000000000000ffff0000ffcc0000ffff0000ffcc0000ffff0000ff000000ffff0000ff000000ffff0000f0f00000ffff0000f0f00000ffff0000cccc0000ffff0000cccc0000ffff0000aaaa0000ffff0000aaaa0000ffff00000000ffffffff00000000ffffffff000000000000ffff000000000000
  | 6, 6 => 0xffff0000ffff0000fcfc0000fcfc0000ffff0000ffff0000fafa0000fafa0000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000f0f0000000000000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff000000ff000000ff0000ffff0000ffff00000000ffff0000ffff
  | 6, 7 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff000000ffff0000ffff0000ffff0000f0f00000ffff0000ffff0000ffff0000cccc0000ffff0000ffff0000ffff0000aaaa0000ffff0000ffff0000ffff000000000000ffff0000ffff0000fff00000fff00000ffff0000ffff0000ff000000ff000000
  | 6, 8 => 0xffff3333ffff3333ffff3333ffff3333ffff0f0fffff0f0fffff0f0fffff0f0fffff00ffffff00ffffff00ffffff00ffffff0000ffffffffffff0000ffffffffffff0000ffff0000ffffffffffffffffffff0000ffff0000ffffff00ffffff00ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff0000ffffffff
  | 6, 9 => 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff8888ffff8888ffff8888ffff8888ffff8800ffff8800ffff8800ffff8800ffff5555ffffffffffff5555ffffffffffff5555ffff5555ffffffffffffffffffff5555ffff5555ffff5555ffff5555ffff5555ffff55555555555555555555ffff555555555555ffff555555555555
  | 6, 10 => 0xffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000ffffaaaaffff0000ffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaaaa00000000ffffaa00ffffaa00ffffaa00ffffaa00
  | 6, 11 => 0xffffccccffff0000ffffccccffff0000ffffccccccccccccffffccccccccccccffffcccc00000000ffffcccc00000000ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffff0000ffff0000ffffcc00ffff0000ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc000ffffc000ffffc000ffffc000
  | 6, 12 => 0xfffff000fffff000fffff000fffff000fffff000ffff0000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffeeee0000000000000000ffffccccffffccccffffccccffffccccffffccccffffccccffff0000ffff0000ffffccccffffccccccccccccccccccccffffccccffffcccc0000000000000000
  | 6, 13 => 0xfffffafa00000000fffffafa00000000fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffff0f0ffff0000fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f000000000fffff0f000000000
  | 6, 14 => 0xffffff00ffff0000ffffff00ffff0000ffffff00ff00ff00ffffff00ff00ff00ffffff0000000000ffffff0000000000fffffcfcfffffcfcfffffcfcfffffcfcfffffcfcfffffcfc0000000000000000fffffcfcffffccccfffffcfcffffccccfffffcfc00000000fffffcfc00000000fffffafafffffafafffffafafffffafa
  | 6, 15 => 0xffffffaa00000000ffffffaa00000000ffffff0fffffff0fffffff0fffffff0fffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ff00ff00ffffff00ffffff00ffffff0000000000ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00ffffff00ffffff000000000000000000
  | 7, 0 => 0xffffffff0000000000000000ffffffffffffffff000000000000000000000000fffffff0fffffff0fffffff0fffffff0ffffffccffffffccffffffccffffffccffffffccffffffcc0000000000000000ffffffcc00000000ffffffcc00000000ffffffaaffffffaaffffffaaffffffaaffffffaaffffffaa0000000000000000
  | 7, 1 => 0xffffffff00000000ffff000000000000ffffffff00000000fff0fff000000000ffffffff00000000ff00ff0000000000ffffffff00000000fcfcfcfc00000000ffffffff00000000fafafafa00000000ffffffff00000000f0f0f0f000000000ffffffff00000000cccccccc00000000ffffffff00000000aaaaaaaa00000000
  | 7, 2 => 0xffffffff05050505ffffffff05050505ffffffff00ff00ffffffffff00ff00ffffffffff0000ffffffffffff0000ffffffffffff00000000ffffffffffffffffffffffff00000000ffffffff0f0f0f0fffffffff00000000ffffffff00000000ffffffff00000000ffffff0000000000ffffffff00000000fffff0f000000000
  | 7, 3 => 0xffffffffaaaa0000ffffffffaaaa0000ffffffffaa00aa00ffffffffaa00aa00ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff88888888ffffffff88888888ffffffff55555555ffffffff55555555ffffffff33333333ffffffff33333333ffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f000f00ffffffff0f000f00
  | 7, 4 => 0xffffffffcccc0000ffffffff00000000ffffffffcc00cc00ffffffffcc00cc00ffffffffcc00cc00ffffffff00000000ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaa0000000000000000
  | 7, 5 => 0xfffffffff0f00000fffffffff0f00000fffffffff000f000fffffffff000f000ffffffffeeeeeeeeffffffffeeeeeeeeffffffffccccccccffffffffccccccccffffffffccccccccffffffff00000000ffffffffccccccccccccccccccccccccffffffffcccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000
  | 7, 6 => 0xffffffffff000000ffffffffff000000ffffffffff000000ffffffff00000000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffafafafafffffffffafafafafffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000
  | 7, 7 => 0xfffffffffff0fff0fffffffffff0fff0ffffffffffccffccffffffffffccffccffffffffffccffcc0000000000000000ffffffffffaaffaaffffffffffaaffaaffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff000000000000000000
  | 7, 8 => 0xfffffffffffff0f0fffffffffffff0f0ffffffffffffccccffffffffffffccccffffffffffffcccc0000000000000000ffffffffffffaaaaffffffffffffaaaaffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffffff0000ffff0000ffff0000ffffffffffff00000000000000000000
  | 7, 9 => 0xffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff00ff00ff00ff00ffffffffffffffffff0000ffff0000ffffffffffffffffffff0000333300003333ffffffffffffffff00000000ffffffffffffffffffffffff0000000000000000ffffffffffffff00ffffffffffffff00ffffffffffffff000000000000000000
  | 7, 10 => 0xffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff5555555555555555ffffffffffffffff3333333333333333
  | 7, 11 => 0xfffffffffffffffff000f000f000f000fffffffffffffffff000f00000000000ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffccccccccccccccccffffffffffffffffcccccccc00000000ffffffffffffffffcccc0000cccc0000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffc0c0c0c0c0c0c0c0
  | 7, 12 => 0xffffffffffffffffff00ff0000000000ffffffffffffffffff000000ff000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffffafafafafafafafafffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f000000000fffffffffffffffff0f00000f0f00000fffffffffffffffff0f0000000000000
  | 7, 13 => 0xffffffffffffffffffffccccffffccccffffffffffffffffffffaaaaffffaaaaffffffffffffffffffff0000ffff0000ffffffffffffffffffff000000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffccffccffccffccffffffffffffffffffaaffaaffaaffaaffffffffffffffffff00ff00ff00ff00
  | 7, 14 => 0xffffffffffffffffffffffffffff0000ffffffffffffffffffffffffff00ff00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffccccccccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffff00000000ffffffffffffffffffffff00ffffff00fffffffffffffffffffff0f0fffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xf2b3fc2ea4825156003cad9adb825bb5df72fa920966d156f2b3fc96096ed15600392d8f0cc0a315f2b3fc2edba92096e4b7dcbedb8c59b6f2b3fa2a096ed156df760a92096ed156003cad8f028251550033fb62a48259b500392df6fb8c53a5003cadf6fe825155f2b3fc92a4825156f2b3fb16a4825bb6003cad7309825155
  | 5, 0, 1 => 0xd833fb6ea4825bb6003cacfedb809bb500334a920966d155f2b3fbfea4825156
  | 6, 0, 0 => 0xf2b92df73fbfa31455c00f2b3fa92607e9bb6f2b3fa92096ed1035dc00f2b92df6feb12316f2b3fa92096ed152d5c00f2b3fa925d8c5bb6e4b3fcbedba923166dc00f2acfa92096ec376e4b7dcff068c5bb4e9fcae4b3fbfac4a92097003cacfecf825bb169800f2b92d73098c55a6003cacfea4825bb4bdbcae4b3fbf6a48c5157003cadd73fb6e316ed800e4b3f8c5bb5685d6
  | 6, 0, 1 => 0xf2b3fbfaa48c609455c00f2b3fb6e096ecfc6003cacfea4825bb451800f2b3fa925d815bb6003cacfe9a825bb455800f2b3fa92096b9156003cae4b7dbfa31455800f2b92d8f028c4c96003cacfea46ed1520d800f2b3fb6e8d825bb6003cacfecfa92156ed800e4b3fa92316ed406f2b92cfefea9209455c00f2b3fa927666d156003cacfe9f825bb455bcacfea4825bb454c97
  | 6, 0, 2 => 0x392cfee1a92316b9800f2b3fa92096ed056003cacfe096ec5a131bcadcb3fa92096ed157003cacfea4825bb47d800f2b3fc0a096ed156003cacfea4825c6455800f2b3fa3a316ed5a6f2bb7cfefea9209569c00e4b3fb86a48259b6003cacfea4849bb455800f2b3fa9256825bb6f2b92cfefeb3ea48c5c00e4b3fb86a48c5af6003cacfecfa920966d800f2b29a92316ed5a6
  | 6, 0, 3 => 0x3decfea4825bb455800f2b92d6f088c55a6003cae4b7d8c55a105800f2aa4825bb35c376003cacfe316ed5a17d800f2b92d8f028c5ea6003cacfe096ecd7169800f2b92d8f028255a6003cacfed8a92096edbcacfea4825bb454d77003cacfea4825a5455800e4b63d83028c55a6003cacfea4851bb441bcacfea49da0966d15700392cfed8a923166dbcae4b3fbfabea92317
  | 6, 0, 4 => 0x3cadaaa47f1bb455800f2b3fa92097ad156003cacfea49dd7e455b92df760a92096ed5a700392cfee3a923166d800f2adba92096ec376f2b3fa92096ed30325c00f2b3fb6e096ec5a6003ca825bb4545a0ddbcae4b3fbfaa48c52c7003cacfea49d9bb455800e4b7dd83098c55a6003cacfea4855bb35d800f2b92cfea48c4f06003cae4b028c55a0a9800d833fa92096ed156
  | 6, 0, 5 => 0x3cacfecea92096ed800f2b3fb3ea4825bb6003cae4b7dbfa31569800e4b30a92316ed5a6003caa92156ed150dd800e4b5cc26315680d6003cacfe156ed15169800f2b3fa920966cd76003cacfeb7a92096edbcacfea49de0966d157003cae4b5cc26f08c5800f2b3fa9231568a96f2b92cfe8a825bb569fcae4b3fbfaa48255a7003cacfecda92096ed800f2b3fa91bb4c0836
  | 6, 0, 6 => 0x3cae4b3f8c5bb3f5800f2aa48259b4543760033fb86a48c59b091800f2b92cfdf96ed5a6003cacfebea92096ed800f2b3fa92096ed276003cacfe0966d15169800f2b3fa9115284836f2b3fa9288825bb455fcacfea49de096ed107003b8cfea48259b569800f2b3fa92096ed176003cacfea4825b2455800f2b92d7309568786003cacfea4851bb455bcae4b7dcfeda8c5bb7
  | 6, 0, 7 => 0x3cacfedb825bb3e9800f2b3fa91bb4a8836003cacfea4825da6ed800e4aa48c5bb5683a6003cacfe096ed10169800e4b3fc33028c5bb6003cacfea4825bb495bcae4b3fbfaa48c5367003cae4b7dbfa05569b92df72fa523166d5a7003cacfea49a609455bcae4b3fbfadba923170033fa91bb45483035800f2b92a92316ed046003cacfedba920966d800e4b3fa92266ed5a6
  | 6, 0, 8 => 0xf2b3fc4ea4825bb455c00f2b3fa92096ec4c6e4b7dcbf068c5bb569c00f2b3fa92096ed2c6003cadf684825bb455800e4ae1a923166c376f2b3fa92096ed15391c00cfea4825c64540d600392cfee18c59b169800e4b3fa92316eccf6003cacfecfa921d6ed800f2b63c0a31568246f2b3fa92096ed15385c00f2b3fb5aa4825bb6003caa92096ed100dd800f2b3fa921566d156
  | 6, 0, 9 => 0x392cfee7a523166d800f2b92d73088c55a6003cacfea48c5bb475bcae4b3fbfaa48c5107003cacfea48259b441800f2b3fa92096ecd7600392cfea46ed5a1f1bcacfeb5a92096ed157003cacfea4936096edbcae4b3fbfac0a92317003cae4b62c0631569800f2b92cfea48c4e66f2b92cff25825bb569c00f2b53a92096ed006f2b3fa9245825bb455c00f2b3fa92096ed326
  | 6, 0, 10 => 0x3cacfea4825bb461bcacfea4825bb440d07003cae4afe8c55a0a1800f2b92d73098c53a6f2b7dcfea4809bb455c00f2b92d8f0dc0a316003e0cfea4825bb455bcae4b3fb3ea48f5bb7f2b92cfefebc2a4825c00f2b3fa92097c0eb6003cacfea497dbb3d1800cff2fa920966d156003cae4b63c0a31455800f2b3fb6ea4825bb6003caa92096ed150dd800f2b3f825bb4545a6
  | 6, 0, 11 => 0x3cacff22a91fa6ed800cfea4825bb45c0d6003cae4b7dbf95a1e1800e4b3fa9231568a76f2b7ddd73fb6e316edc00f2b3fa920d6ed5a60033fb3ea4825bb035800e4b7dbfa315680d6003caa92606ecf50ddbcae4b7dcfedb825bb7003cacfea4855bb455800f2b3f981bb3d45a600392cfee1a927c66db92df72fa920966d5a7003cae4b7dbfaf08c5800f2b3fb3ea4824a16
  | 6, 0, 12 => 0x3d6cfea4825bb441bcae4b3fbfaa48c5157003cacfea46ecf519d800f2b92cfedb815bb6003cacfea48259b455bcadf73fa52096ed157003cad72a4825bb455bcad2b3fa92096ed15700392cbea48159b569bcadf76aa92096ed157003cacfea4825e46ed800f2b3fa92096ed296003cacfea4825bb349b92df760a92316ed15700392cfec1a923166dbcacfedbaf2a4825bb7
  | 6, 0, 13 => 0x3cacfea4825bb459800e4b34a920966d5a6f2b92df72fb6e316edc00fa33fa52096ed156003cacfea4981bb3cd800f2b3fa92096ed2d6003cacfea4825152a1800f2b3fb66a4825bb6003cacff1a7d9bb455800f2b3fa926066cf56003cacfea4825bb441800f2b92cfe31568ad6e4b78cfea4815bb4e9c00f2b92a91ff6ed5a6003cacfec0a92096edbcae4b3fbfea48255a7
  | 6, 0, 14 => 0x3caa92316ed5a0f1800f2aa4825bb4c0376003cacfe096ed30169800f2b3fc5a096ed156003cacfea46ed5a209bcae4b3fa92106ed5a7003cacfea48c595569800f2b3fb26096ed156003cacfea48619b455bcae4b3fc2edba923170033fa92316ed5a099800f2b92cfe316215a6f2b3fa92096ed15341fcae4b3fa927366d5a700392cfee1a923166d800e4b60cff028c55a6
  | 6, 0, 15 => 0x3cacfea4825bb481800f2b92d8e31568406003cacfedba9209285800f2aa482515284376f2b92df73fb62316edc00f2b3f825152845a6003cacfe99825bb455800f2b92c26315682c6003cae4b3fa91bb3dd800f2b92d73098c4c960033fa92096ecd7035800f2b92d8f028c55a600392cfee1a92312a1800f2b63a9209635156003cacfea4824d7285800f2b3fa92116ed156
  | 6, 1, 0 => 0x3cacfe096ed2a169800f2b3fa9215454a16f2b92cfec6a92096edc00f2b3fa92096ed286f2b63cff09a9209455fcae4b3fbfaa48c5307003cacfea48259b4c1800e1b3aa7e316ed5a6f2b92cfefea92094e9c00f2b3fa92606ece460033fb6ea4825bb035800a92096ed150dc0d6003cacfea4825bb455800f2b3fa9254825bb6f2b92cff12a91bb569c00cfe096ed151680d6
  | 6, 1, 1 => 0xf2b7dcfecfa92096edc00f2b3fa92096ecd36003cacfea48c5bb355bcae4b3fbf2a48255a7f2b3faf2a4825bb455fcadf763a92096ed157003cae4b7dbee31569800f2b92d73098255a6003cacfefea9209455800f2b92d8b028c55a6003cacfea4981bb3d5800cfea4855bb4540d6003caa92096ed2a0dd800f2b92df6fe8c53a60033fa92096ed18035bcae4b3fbeea48255a7
  | 6, 1, 2 => 0xf2b4ccfea4825bb455c00cfea4825bb4400d6003cacfea48259b4a9800e4b3fbeea48c53a6f2b7dcbea4825bb455c00f2b3fa9209440a16f2b7dcff1a825bb455c00f2b92a91bb568856003cacff0982586455b92df72fa923166d1570033fa920966d15035800f2b92df6fc8c55a6d833fa9231825bb455c00f2b3fa92096ed1e6003cacfea4861bb455800f2b92cfea46ece36
  | 6, 1, 3 => 0x3cae4b63c0af08c5800f2b3fa926f825156003cacff20a92316ed800f2b3fa92096ed30600392cfee1a919b1e1800f2b3fa924b825bb6003cae4a858c5bb569bcae4b3fc2ea48c5157003e2cfea48259b455800f2b3fb3ea46ec836003cae4aa48c5bb371bcae4b3fa2e096ed5a70033fa92096ed16035bcacfecfa92096ecc97f2b3fa92096ed15229fcae4b7dcfedb8c59b7
  | 6, 1, 4 => 0x3cacfea482515285bcad8f3fa9277825157003cacfea49d19b455800f2b34a92096ed156003cacfea4825dc6edbcae4b3fc92a48255a7003cae4b7dbfa31325800f2b92d8f0256878600392cff0ca92316ed800f2b3fa92096a5156003cae4b5cc2631781800f733fa920966d15600392d8f028c55a035800f2b76cfecf8c5bb6003e2cfea4825bb441800f2b3fa9260801bb6
  | 6, 1, 5 => 0x3cacfea4825bb4a9800fb72fa92096ed156003cacfea4980f5285800f2b92d8f028c50b6003e2cfea4821bb455800f2b3fa92096a9156003cacfedaa92096ed800f2b92d72315683f6003cae4b7dbf631569800f2b3fa92136ed156f2b3fa926d825bb455c00cfea4825bb4540d6003cad73098c55a091bcadf73fb6e096ed157f2b7dcff09825bb455fcae4b3fbf6a48255a7
  | 6, 1, 6 => 0x3cacfea4825bb4b9bcacfedba92096ecc97f2b92cfefba9231455c00f2b3fb32a4825bb600392cfea48c5a0569800f2b92cfea46055a6003cae4b3f8c5bb381800e4b3fa5a316ed5a6003cacfea4825bb129800f2b92cfea4568b06003cacfea46ecd720d800f2b92df6fe8255a6f2b92df73fb6e316edf92d833fb6ea48c5bb70033fa92606ecf5035800f2b3fa92096ecd66
  | 6, 1, 7 => 0x3cacfea4825bb44dbcacfea4855bb454c97e4b3fcbee1a92096edc00f2b3fa92094549b6003cacfea4825bb121800f2b66a92096ed156f2b92cfefca9231455c00f2b3fb6e097d9bb6003cae4b5cc2631455800f2b3fb6ea46ec836003caa91bb454830ddbcae4b7dcfedb815bb7f2b92cfea4835bb569fcadf73fa920966d157003cacfea497dbb3d5800f2b3f6ed1520c5a6
  | 6, 1, 8 => 0x3cacfea4825bb361800f2b92d8f028c53a6f2b3fa920966d15325fcae4b7dcfed98c5bb70033fa92096ed30035bcacfea4825d16ed157003cacd6a4825bb455b92cff2fb62a48c5bb7003cacfea4825b6455800f2b928c5bb568616003cacfea482530285bcae4b7dcfec08c5bb7f2b7dcfea4825bb441c00e4b34a923166d5a6003cae4aa48c58e569800f2b3fa92746ed156
  | 6, 1, 9 => 0x3cacfea46ed1020d800f2b3fa9209699156003cacfedda92096ed800f2b3fb3ea4879bb6003cae4aa48c55a2adbcacfea4825bb440c97003cacfea4825bb449b92d833fbc2a4825bb7003cacfea4825bb499800e4b3fa923166c476e4b7dcbf088c59b569c00f2b3fa919b454836003cacfea46ed15205bcae4b3fb16a48c5bb700387cfea48c5bb569800f2b3fb6e097e1bb6
  | 6, 1, 10 => 0x33fa92096ed2a035bcad8f3fb6ea4825bb7f2b7dcfea4825bb455c00e4b3fc3aa48c5896003cae4b3f6ed5a221800f2b3fa92094a8a16003cacfea4809bb455800f2b7dcfedb825bb6003cadf6fe8c55a091800f2b3fa92096ed116003caceaa4825bb455b92cfee1a923166cc97f2b3fc42a4825bb455c00f2b3fa9209799bb6e4b78cfea48159b569c00cfea4825152840d6
  | 6, 1, 11 => 0x392cfee1a9231699bcacfea48259b454d77
  | 7, 0, 0 => 0x3cae4b3fa91bb568967003cae4b3fb6e316ec5a7f2b3fa92608c5bb568658003cae4a316ed15168377003cae4b3f8c5b25685a700000f2b92d73098c55a6003cae4b3fa92316ecbd700392cfea48c59b4e80d7003cae4b3fa92386ed5a7003cae4b3fa92316ed197003cae4b3fa92316b55a7003cae4b3fa92096ed157f2b92df73fa92316695a8003cae4b3fa92246ed5a7003cae773fa92316ed157003cae4b3fa923142ca17
  | 7, 0, 1 => 0x3cae4b5aa92316ed5a7003cadd73fa92316ed157003cae4b3fa92316bd5a700392d833fa923166d5a7003cae4b3fbc2a48c592700392cfea48c5c55680d7003cae4adba92316ec377f2b92cfea48c5bb4c0c98003cae4aa48c5b2568377003cae4b3fa92316ecd17003f2e1b3fa92316ed5a700392cfea48c5bb42c0d7003cae4b3fbb2a48c5bb7003cae4b3fad6316ecb57f2b92cfea4825bb4e8c98003cae4b3fb96a48c5bb7
  | 7, 0, 2 => 0x3cae4b3fa92315e8a17003cae4b3fa927166d5a7003cacfea48c5bb5b4247003caeb33fa92316515a7003cae4b5ca92096ed5a7f2b92d2b3fa92096ed5a8003cae4b3fa92317ad157f2b92df76aa92096ed5a8003cae4b3fa92518c59b7003caeef3f825bb5685a7003cae4b3fa8a316ed5a7003cae4b3fa91bb4e8837003cae4b3fc26316193a7003cae3b3fa92316ed5a7003cae4b3fa919b4e8787003cae4b3fbf2a48c55a7
  | 7, 0, 3 => 0x3cacfea48c59b454247003cae4b3fb36a48c5bb7003cae4b3f875bb5685a7003cae4b3fa91bb568727003cae4b3faadbb5686e7f2b92cfea48c5bb568c98003cae4b3fb8ea48c5bb7003cae4b3fa920966d5a7003cae4b3fa91bb42c787003caeeea4825bb568377003cacfea48c4c9284247003cae4b3f8c5bb4d85a7003cacff1e7e1bb568247003caeb33fa9231568aa7003cae4b6ca91fe6ed5a7f2b92df73fa52096ed5a8
  | 7, 0, 4 => 0x3cae4aa4875bb568377003cacfea48c5bb524247003cacfea496a316ec247f2b92cfea48c5bb5688b8003cae4b3fa92317a99b7f2b92df72fa92316ed3a8003cae4a3166d5a168377003cacfea48f5bb4e8247003cae4aa48c5bb4d8377003cae4b3fa92317b5bb7003cae4b7dbfaa48c55a7003cae4b3fa927d6015a7f2b92df73fbc2a48c59b8003cae1b3fa92096ed5a7003cae4b3fa9e316ed5a7003cae4b3fa7e316ed5a7
  | 7, 0, 5 => 0x3cae733fa92316ed157003cacfea48c5bb138247003cae4b3fa923166cd77003cae4b3fa92606ecf57003cae4b3fadea48c5bb7003cae4b3fa92315689d7003cae4b3fa92166ed5a7003cadf6848c5bb568247003d5e4b3fa92316ed3a7003cacfea48c5e06ec247003cae4b3fa4e316ed5a70033fa92316ecc90900d7003e3e4b3fa92256ecc97003cae4b3fa92096ed517003cae4b3fa924a8c5bb70033fa92317195a0900d7
  | 7, 0, 6 => 0xf2b3fa91bb454836003cae4b3fa92316b95a7003cae4b3fb3aa48c5bb7003cacfea46ecc91e0247003cae4b3fa92316ed317003cacfee2a92316ec247003cae4b3fb3ea48c5bb7003cacfea48c5bb4ec247003cae4b63c0a316355a7003cae4b3fa91bb568757f2b92cfed3a92316ecc98003cae4b63a9231634c97003cae4b3fbc2096ecfc7003cae4b3f8c5bb3b85a7003cacfea48c6096ed157003cacfea4825bb454c97
  | 7, 0, 7 => 0x3cae4b3fa92316c9157003cae4b3fa92316ed1a7003cae4b3fa92316ecd47f2b92cfea48c5bb568c18003cad5f3fa92608c5bb7003caedf3fa92096ed5a7003cae4b3fa92316ed707f2b92cfea48c5bb534cc8f2b92cfef0a92316ec87800392cfea48c5f43b40d7003cae4b3fa92316ed607003cae4b3fad2a48c5bb7003cae4b3fbc2a48c49b7f2b92cfea48c5bb4e88a8f2b92cfea48c5bb568e28003cae4b3fa6a316ed5a7
  | 7, 0, 8 => 0x3cae4b3fa91f43b4787f2b92cfea48c5bb5681a8003cacfea4825bb619157003caec73fa92096ed5a7003cacff1aa92096ed157003cae4b3fc69f66ed5a700392d833fa92316ed087003cae4b3fb46a48c5bb7003cacfea4a36096ed157003cacfea48c5bb440247003cae4b3fa92316ed177003d0e4b3fa92315689b7003cae4b3fa9231568a4700392cfea48c55a26c0d7003cacfea48c5bb534247003cae4b3fa52056ed5a7
  | 7, 0, 9 => 0x3cae4b3fa9231568a27003cae4b3fa92316e55a7f2b3fa92096ed5a454d78003caeef3fa92096ed157f2b92cfea49f60966d5a8003cae4b3fa9231795bb7003e8e4b3fa52096ed5a7003caec33fa92096ed5a7003cacfe608c5bb5685a7f2b92cfefea9231568c98003cacfea48c5bb5c4247003b8e4b3fa923166d5a7003cae4b3fa92316ed357003cae4b3fa92316d15a7003cae4b3f8c5bb4f45a7003cae4b3fa9209568a87
  | 7, 0, 10 => 0x3cae2b3fa9231568a17003cae4b3fbc2a48c5b67003cae4b3fa92316ed427003cae4b1e7e1bb568377003cacfea4982316ecf57003cae4b35a9231568a17003cae4b3f8c59b4545a7f2b92cfeb3a92316ed5a8003caecf3fa92096ed3a7003cae4b3f8c5bb568587003cae4b3fa92438c5bb700392d8b2fa923166d5a7f2b92cfea48c5d066d5a8003caa92608c5bb568377003cae4b3f8c4c92845a7003cae4b3fa915a26c787
  | 7, 0, 11 => 0x3cae4b3f8c5bb5245a7003cae4b3fbc2a4879bb7003cae4b3f96a316ec5a7003cae2b3fbc2a48c5bb7003cae4b3fa92316ec947003cae4b3fa92316ec4f7003c0e4b3fa923166d5a7003cae4b35bc2a48c5bb7f2b92cfea48ddbb568188003cae4b3fb72a48c5bb7003cae4b3fa921d6ed157003cae4b3fafaa48c5bb7003cae4b3fa92316ed277003cae4aa48c4c9284377003caee33fa92096ed5a7f2b92cfea4815bb568c98
  | 7, 0, 12 => 0x392cfea48c5b65680d7003cae4aa496a316ec377f2b92cfec4a9284825bb8003cae4b3fa92316ed3f7003cae4b3f8c5e06ec5a7003cae4b3fa92317195a7003cae4b3fa92316ed587003cae4b3fbc2a48f5bb700392cfe316ecc91680d7f2b92cfea4825bb568d08003cae4b3fa9231554a17003cae4b3f905bb568547003cae4b3fb6ea48c59b7003cae4b3fa923d568a17003cae4aa48c59b45437700392cfe317195a1680d7
  | 7, 0, 13 => 0x3cae4b5ba923166d5a7f2b92cfef0a923166cc9800392a92316ecc90dc0d7003cae4b7d8c5bb5686270038acfea48c5bb5680d7003e8e4b3f8c5bb5685e7003cacfea4825bb454fc7003cae4b3f8c5bb1684e700392cd6a48c5bb5680d7003cae4b3fc0a316ed5a700392a92317195a0dc0d7003cae4b3fabaa48c5bb7003cacfea4825bb635157003cae4b3fa2e316ed5a7003cae4b3fa92316ecc97003cae4aa48c5bb524377
  | 7, 0, 14 => 0x3cae4b3fb8a316ec5a7003cae4b3fa92316ecc77003cae4b3fc5a096ed5a7003cae4b3fa9231568a07003cacfea49f19b56824700392cfea48c5bb5540d7003cae4b3fa91bb568707003caeef3fa920966d5a7003cae4aa48c5bb138377003cacfee1a92316ec24700392cfea48f5bb5680d7003cacfea4982316eced7f2b92cfea48c5bb5681b8003cae4b3fa921866d5a7003cae4b3fa92316c9517003cae4aa48c5e06ec377
  | 7, 0, 15 => 0x3cae4aa46ecc91e0377003cae2b3fa91bb568787003cae4ae2a92316ec377003cae4b3fa921d66d5a7003cae4b35a91bb568787003caeee8d8c5bb568377003cae633fa91bb568787003cacfea48c5bb30c247003cacfea48255a284247003dce4b3fa923166d3a7003cae4b3fa91b6568787003cae4b3fa924f8c5bb7003cae4b3fa923166d367f2b92df73fc22316ed5a8003cae4b3f6ecc91e05a7f2bbbe4b3fbfaa48c55a8
  | 7, 1, 0 => 0x3cacfea48c5bb568677003cae2b3fa92316a95a7003cae4b3f8c5bb5345a7003cae4b3fa91bb554787003cae4b35a92316a95a7003cae4b3fa92116ed5a7003cae4b3fbc2a4865bb700392cfea48c5c45680d7f2b92cfea49da3166d5a8f2b92df72fa52316ed5a8f2b92cfea4825bb5c4248003cae4b3fa9219568a17f2b92cfea48c5bb4a8c98003cae4b7db12848c5bb7003cae4b3fa92316ed257003cacfef0a92096ec247
  | 7, 1, 1 => 0x3caf0f28a9231568a17003cacfe316ed5a168247003cae4b3fa92396ed5a7f2b92df73fa12316ed158f2b92cfef7a92316ed158003cae4b3fb6e316ecfa7003cae4aa48c5bb534377003dce4b3fa923166d457003cae4b3fa9231769bb70033fa92096ed5a0900d7f2b92cfea48c5bb568138003cae2b3fa92316ed127003cae4b3fa92316955a7003cae4b3f8c5bb4405a700392d8f60a92316355a7003e3e4b3fa91bb5687d7
  | 7, 1, 2 => 0x3cae4b3fc69f86ed5a7003cae4aa48c5bb5c4377003cacfea48c59c568247003caa92316ed5a0dc247003cacfea4982316ed157f2b92cfea4a12096ed158003cae4b63a92096355a7003cae4b3fa92316ecc17003cae4b3fa92316ed4b7003caf0f28bc2a48c5bb7003caf0f28a92216ed5a7003cae4aa48c5bb440377003cae4b3f8c5bb5c45a700392cfea4865bb5680d7f2b92cfef0a92316ec188003caeef3fb3ea48c5bb7
  | 7, 1, 3 => 0x3cae4b3fa92616ecf57003cacfea4825bb454837003cae4b3fbfaa48c4c97003cae4b3fa92316ed527003cae4b3fa919f568787003c3ca2a48c5bb5680d7003cae4b63a92317a98d7003cae4b3f8c5bb568407003cae4b3fc79f86ed157003cae4b3fa922c6d95a70033fcbea48c59b568247f2b92cfea48c5bb454e18003cae4a958c5bb568377003cae4b3fbce316ed5a7003cae4b3fb5aa48c5bb7003cae4b3f8c5bb40c5a7
  | 7, 1, 4 => 0x3cae4b3fa92316ed0f700392cfef0a92312840d7003cae4b3fa92216ed3a7003cacfeb5a92316ec247003cacfea499a096ed15700392cfea48c5c64540d7003cae4b3fa92096ec447003cae4b57a923178dbb7003cacfec4a92316ec247003cae4b3fa92314e8a17003cae4b3fa92316c15a7003cae4b3fa922c6ed557003cae4b3fbc2a48c5a67003cacfea4825bb454d77003d7e4b3fa92316ed3a7003cae4b3fa92316ec517
  | 7, 1, 5 => 0x3cae4b3fa927d568b1700392cfea48c5a65680d7f2392df73fa92316ed5a8003cacfea48c5bb490247003caf0f28a91bb568787003cae4b3fa92056ecc97f2b92cfea4825bb568278003cae4b3fa92316e95a7003cae4b7da12316ed157003cae4b3facea48c5bb7003cae4b57a9231408a17f2b92cfef7a923166d5a8f2b92cfea48c5bb568da8003cacfea48c5bb35cbd7f2b92cfea48c5bb454e48f2b92df73fc26316ed3a8
  | 7, 1, 6 => 0x3cae4b3fc79f866d5a700392cfea4829bb5680d7003cae4b3fa66096ed5a700392d933fa92316ed5a7003cae4b3fa9231514a17003cae4b3fa92096ecd07003cae4b3abc2a48c5bb7003cae4b3f9f19b5685a7003cae4b3fa92316ed4f700392cfea48c5bb4e80d7003d2e4b3fa92316ed3a7003cae4b3fb86316ec5a7003cacfea49823166d5a7f2b92cfea4a120966d5a8003cae4b3fa92316ed2c7003cae4b3aa9231568a17
  | 7, 1, 7 => 0x3cae4b3fa92316ec4c7003cae4b3fbc2096ec5a7003cad12a48c5bb568217003cae4b3fa92096ed307f2b92cfea48c5d1568b28003cae4b3f8c5bb30c5a7003cae4b3f8255a2845a7003dee4b3fa92316ed5a7f2b9bcfea48c5bb568bd8003cae4aa49f19b568377003cae4b3f8c59e5685a7003cae4b3fbc2a428478700392d5ea48c5bb4080d7003caeef3fa36316ed157003cae4ae1a92316ec377f2b92cfea48c5c666d5a8
  | 7, 1, 8 => 0x3cae4b56a92316ed027003cae4aa48c5bb30c377003cae4b3fa925a8c59b7003cae4b5ca9231781bb700392cfea48c5bb5140d7003cae4aa48255a284377003cae4aa48c58d5682a7003cae4b3fab63156897700392cff2fa92316c95a700392d833fa92316ed5a7003cae4b3fa91a6568787003cacfea4825bb455027003cae4b3fc52a46ed5a700392ceaa48c5bb5680d7003cae4b6ea91fe6ecc97003cae4b3fa925e8c5bb7
  | 7, 1, 9 => 0xf2b3fa92848c6096ed158003cae973fa923166d5a700392cfef0a91bb1e00d7003cae4b3fa92316ed73700392cfea48c5652840d700392cfea48c59b3240d7e4b3fcbea4a52316ed3a8003cae4b3fa92518c5bb7003cae4b3fa91bb4e8717f2b92cfea48c59b568e48003cae4b3fa92316ed627003cae4b3fa920e6ed5a7003cae4af0a92096ec37700392cfea4568a11e00d7003cae4b3fa91bb4e8787003cae4b3fa923166d497
  | 7, 1, 10 => 0x3cae4b3f8c5bb3d85a7003cae4b3fa92096ed5a7f2b92cfecfa92848c5bb8003cae4b3fa923166c4e7f2b92d2aa48c5bb568b88003cae4b3fa92316a93a7003cae4b3fa92206ed5a7003cae4b3fa92656ecf47003cae4b57a91bb408787003cacfecfa92096ed5a7003cae4b3fa92316ed6a7003cae4b3fa92716ed5a700392cfe096ed5a1680d7003cae4b3fa921c6ed5a7003cae4b7da123166d5a7003cae4b3fa92317819b7
  | 7, 1, 11 => 0x3cae4b46a91bb5686f7f2bb7cfea4a12096ed5a800392cfea48c5bb58c0d7003ede4b2fa92316ed3a7003cacfea499a606ecf57003cae4b3fa92317a9bb7003cacfea4825f06ed157003cae4b53a92316ed007003cae4a316ed5a168377003cae4b3fa91bb514787003cacfea48c5bb454247003cae4b3fa92316ed327003cae4b3aa91bb568787f2b92cfea48c5bb56810800392a92096ed5a0dc0d7003cae4b3fbf6a48c55a7
  | 7, 1, 12 => 0x3cae4b3fa92316ecd77003cae4b3fa92317a19b7003cae4aa48c5bb5d0377f2b92df73fb9ea48c5bb8003cacfedba92096ed157f2b92cfeb5a92316ed158003cae4b3fa92316ed077003cae4b3fa924d8c5bb700392cff2f8c59b5685a7003cae4b3fa91bb324837003cae4b3fc2631618c97003cae4b3fa919b324787003cae4b3f7e1bb5683e7003cacff09a92096ed157003cae4b3fb8aa48c59b7003caeef3fa363166d5a7
  | 7, 1, 13 => 0x3cae4aaa8c5bb568327003cad72a48c5bb568247003cacfea48f5bb32424700392cfea46ed651e00d7003cae4b3fad6316ec5a7003cae4b3fa923166d4d7003e7e4b3fa52316ed5a7003cae4b3fb12316ec5a7003cae4b3fa92317ad5a7f2b92d8f3fc26a48255a8003cae4b3fa922c6ed3a7003cae4b3fb4ea4825bb7003cae4b3fb0ea48c5bb7003caecf3fa91bb568837003cae4b3fa92316855a700392cbea48c59b568377
  | 7, 1, 14 => 0x3cae4b3fa923166d717003cae4b3aa922c6ed5a7003cae4b3fadaa48c5bb7003cae4b3fbc2a4855bb7003cacfea48c59b568247f2b92cfea48c5bb4a8138003cae4b3f8c5bb4905a7003cad8f3fa92096ed157003cae4ab5a92316ec377003cae4b3fa9215568a17003cae4ac4a92316ec377003cae4b3fa9231765bb7003cae6b3fa92315689a7003cae4b3fa91bb5dc787003cae4b3fa92476ed3a7003cae4b3fa923166d107
  | 7, 1, 15 => 0x392cfea4855bb5680d7003cacfea4825bb4545a7f2b92cfeb5a923166d5a8003cacff18a92316ed157f2b92d2f3fa92316ed3a8003dae4b3fa923166d5a7f2b92cfebea92848c5bb8f2b92cfea49de3166d5a8003cae4b3fa927c66d157003cae4b3fa92146ed3a7003cae4b3fba2a48c5bb7003cae4aa48c5bb490377003cae4b3fabea48c5bb7003cae933fa92096ed5a7003cae4b3fa9231735bb7003cacfea48c6096ed307
  | 7, 2, 0 => 0x3cae4b3fbc6a48c5bb7003cae4b3fa925e815bb7f2b92cfea4825bb454248003cae4b3fbfaa48255a7f2b92cfea48c5d26ed3a8003cae4aa48c5bb568387003cae4b3fa9209454a17003cae4b3fa92315689f7003e2e4b3fa92316ed3a7003cae4b458c5bb568557003cae7f3fa92316ed157003cae4b3fa92316ed5c7003cae4b7dd8f098c55a7003cacfea48c5bb544247003cae4b7dcfefe8c55a700392d0aa48c5bb5680d7
  | 7, 2, 1 => 0x392cfea4825bb4540d7003cae4b2ea92316ed5a700392d8b2fa92316ed5a7f2b92cfea48c5d06ed5a8003cacfea4986316ed157f2b92cfea483dbb568c98003cae4b3fa9231744b27003f2e1b3fa9231568a1700392cfea4895bb568037003cae6f3fa92316ecbd7003cacfea4825bb454f37f2b92cfea48c5bb4c0d28003cae4b5cc26316ed5a7003cae0b3fa92316ed5a7003cacfef08c5bb3f0247003cae4b3fa92312f4a17
  | 7, 2, 2 => 0x3cae4b3fa91bb4f8787003cae4b3fb9e948c5bb7003cae8f3fa92156ed157003cae4b3fb86a48c59b7003cae4b3fbc2a48c5af700392cfea48c5bb2f40d7003e8e4b3fb8a948c5bb7003cacfea4999bb3d4247003cae4b3f8c5bb4545a7003cae4b3fa9a316ed5a7003cae433fa92316ed5a700392cfea48c59b5689b7f2b92df73fa922c6ed5a8f2b92df763a92096ed5a8003cde4aa48c59b568377003f2e1b3fbc2a48c5bb7
  | 7, 2, 3 => 0x3e8e4b3fa52316ed4d7003cae4b3fa7e31568a17f2b92cfea48259b568248003cae4b3fbc2a48259b7003cae4b3fa92236ed5a7003cae4b3fa923166cc3700392cff2fa923166d157003cae4b4aa92316ecb87003caeb33fbc2a48c594700000f2b3fb3ea4825bb6003cae4b3fb6ea48c5bb700000f2b92df6fe8c55a6003cae4aa48c5bb454377f2b92cfef5a92316ed5a8003cae4b3fa92316c95a7003caeef3fa92096ed307
  | 7, 2, 4 => 0xe4b60cfea48c6096ed5a8003accfea48c5945680d7003cae4b3fbc2a49f5807003caecf3fa92096ecc97003cae4b3fa91bb2f4787003cae1b3fbc2a4825bb7003cae4b3fa92186ed5a7003cacfea48c55a2a0247003cae4b3fbc29f8c5bb7003cae4b3fa92317c0eb7003cacff1ea92096ed157003cae4b5ba92316ed5a7f2b92cfef0a92316ecc98003cae4b3fa921d6ed307f2b92cfea4885bb568c98003cae1b3fa9209568a17
  | 7, 2, 5 => 0x3cae4b3fa92317055a7003cae4b3fa92316ed367003cae4b3fa92316d9557f2b92cfee7a92316ecc98003cacff2fa92096ed157f2b92df73fa923166d3a800392cfea48259b5680d7003f2e1b3fa91bb568787003cae4b3fa92316ec457003e8cfe948c5bb568247003cae4b5c8c5bb5685a7003cacfea48c5bb5b0247003cae2b35a92316ed5a7003cacfea49f1bb568247003cae4b3fbc2978c5bb7003caeef3fa92096ed5a7
  | 7, 2, 6 => 0x3cacfea48c609454a17003cae4b3fa92096ed2a7003cae3f3fa92096ed5a700392dcf3fa92316ed5a7003cae4b3fa921d6ed5a7003cae4b3fac6a48c5bb700392cfea49f5805680d7f2b92cfea48c5bb568b7800386cfea4825bb5680d7f2b92cfea48c5bb568b4800392cfea78c5bb5680d700392cfe9f8c5bb5680d7003cae4b3f8c59b5685a7003cae4b3fa92316ed217f2b92cfea48c5bb5687a8003cae4b3f8c5bb3f0447
  | 7, 2, 7 => 0x3cae4b3fa7dbb568787003cae4b3fbc2a48c5ae7003cae4b3fa6a31568a17003cae4b3fc26096195a7003cae4b3fa92698c55a7f2b92cfecfa92316ec248003cae4b3f8c5bb5445a7003cad4f3fa92096ed157003cae4b3fb92a48c5bb7003cae4b3fb3ea48c4a17003cae4b3fa92316ed187003cacfea4825f46ed157003caeb33fa9194568787f2b92cfea48c5bb440d08003cae4aa48c59b568377003e3e4b3fa92256ed497
  | 7, 2, 8 => 0x3cae4b3fa92314e89b7003cae4b3fad6a48c59b7003cae4b3fa92316ed41700392cfecfa92316ec0d7003cae4b3fb12a48c59b7f2ba3cfea48c5bb454c98f2b92cfea48c5aa568c98003cae4b3fa92316ecee7003cae4b3fa92317855a7003cae4b3fa9231568a67003dce4b3fa923166cc9700392cfea48c55a2a09b7003cae4aa48c5bb5443770033fa9231825bb4540d7f2b92cfea48c5bb594c98003cae4b3fbc29a8c5bb7
  | 7, 2, 9 => 0x3cacfea4825bb454787003cacfea48c571284247003cae4b3f999bb3d45a7003cae9b3fa92096ed5a7f2b92cfea49f19b5680d8003cae4b3fa921b6ed5a7003cae4b3fa923166d247f2b92cff2fbfaa48c55a8003cae4af08c5bb3f037700392cfea48c5bb5800d7f2b92df72fa92096ed5a800392cfe9a8c5bb5680d700392cfea48c5ae5680d7003f2e1b3fa922c6ed5a7f2b92cfea4a12316ed2c8f2b92df73fc6a096ed5a8
  | 7, 2, 10 => 0x3e3cfea4895bb568247003cae4b3fa92316ecef7f2b92cfef0a92096ec448f2b92cfea48b1bb568c98003cae4b3fa69bb568787003cae4b3fa91bb568737f2b92cfedbaf2a48c5bb8003cae4b3fa91ae568787003cae4b3fa920f6ecc97f2b92cfea48c5bb568df800392cfea48c5bb45c0d7f2b92cfea48c5bb5688d8003cae4aa4999bb3d4377003cae4b3fb3ea46ec787003cae4b3fa923e6ed5a7003cae4b3fa92316f15a7
  | 7, 2, 11 => 0x3cacfea48c6096ed2a7003cacfea4982316ed5a7f2b92cfea4825bb5688a8f2b92cfea4a12096ed5a8f2b92df73fa92316ed548003cae4b3fa6a316a95a7003cae4b3fa92316ed3d7003cae4b3f8c55a2a05a7003cacfea4825bb455107003cae4b3fa923168d5a7003cae4b3fa92316ed4370033fa92316ed710900d7003cae4b3fa91bb5687e7003cae4b3fa92508c5bb7003cae4b3fa7e2c6ed5a7f2b92cfef0af6a4825bb8
  | 7, 2, 12 => 0x3cae4b3fc79f86ed5a7003cae4b3fb06a48c5bb7003cae4b5ca92316ed157f2b92d2b3fa92316ed158003cae4b3fa92314fca17003cae4aa48c55a2a0377003cae4b3fa92316ed6d7003cae4b3fa9231791bb7003cad8ea48c58d568247003cae4b3fa92688c55a7003cae4b3fa92316ed297003cae4b3fa92316ecd27003caee73fa92096ed5a7003cae4b3f9f1bb5685a7f2b92df75fa92316ed5a8003d6f2b3fa92096ed157
  | 7, 2, 13 => 0x3cacfea46ed711e0247f2b92cfea48c5bb568ce8003cae4b3fa923166d157003cae4b3fc0af08c5bb7003cae4b3fa92216ecc97003e8e4a948c5bb568377003cae2b3fa92316ed3a7f2b92df73fa52316ed158003cae4b3f8c4a11684e7003cae4b3fc0a31568a17003cae4aa49f1bb568377003cae4b35a92316ed3a7003cacfea4825bb568137003cae4b3fbc2a48c5c67003cae4b3fa9231324a17003cae4b3fa92316d93a7
  | 7, 2, 14 => 0x3cacfea4825bb568227003cae4b3aa92316d95a700392cfea48c5c65680d7003cae4b3fa92316ed497003e3f2b3fa92096ed157003cae4b3fbe6a48c55a7003cae4b3fa925a8c5bb7003cad773fa92096ed5a7003e2e4b3fa920966d5a7003cacfea4825bb568d77003cae4b81af6a48c5bb7003cae4b3fa923d6ed3a7f2b92cfefea9231568788f2b92cfea48c5d16ed3a800392cff2fa927c66d5a700392cff2fb86a48c5bb7
  | 7, 2, 15 => 0x3cae4b3aa92316ed557003cae4b3fa92316ec4e7003cae5b3f8c5bb568567003cae4b57af6a48c5bb700392cfe316ec5a1380d7003cae4b7da12316ed5a700392cff028c5bb5680d7003cae4b3fa9231781bb7003cae973fa92316ed5a7003cacfea48c5bb110247f2b92cfea48c59b4e8c9800392cfea48c5bb3240d7003cae4b2fa92056ed5a7003e2e1b3fa92096ed5a7f2b92cfea48c5bb568e48003caeef3fa36316ed307
  | 7, 3, 0 => 0xf2b92df73fa523166d5a8003cae4b3fb8aa48c5bb7003caeef3fa36316ed5a7003cada33fa92316ed157003cae4b3fa91c6568787003cae4b5ca923166d5a7003cae4b3fb02a48c5bb7f2b92d2b3fa923166d5a8003cacfea48c5bb340247003cae4b3fa92316ed3b7003cae4b3fa92316ecbe7f2b92cfea48c5bb42cc98003d6e4b3fa92316ed107f2b92cfea4815bb568788003cacfea4825bb454fa7003cae4b3fa92316ed227
  | 7, 3, 1 => 0x3cae4b3fa92366ed5a7003cae4b3fa91cb66d5a7003cacfef08c5bb168247003cae4b3fa92317a1bb7003cacfea48c5bb4c0247003cae4b3fa92196ed3a7003cacfe31568a1168247f2b92cfef0a92316ec138003cae4b3fa91bb324717003cae4b3f6ec781684e7003cae4b3fc09bb568787003cacfea48f5bb5681e7f2b92ca2f7a92316ed5a8003cacfea4825bb4e8247003cae4b3fa91bb324787003cae4b3fa9231719657
  | 7, 3, 2 => 0x3ede4b2fa92316ecc97f2b92cfea48c5bb4e8188003cae4b3fa923166d517003cae4b3fa92588c5bb7f2b92cfea48c5bb568cc8003cabc2a48c5bb0dc247003cae4b3fa92316ed4d7003cae4b3fa926f8255a7f2b92cfefea92848255a8003cae4b3fa9255825bb7003caa9231568a10dc247003cad5f3fa92096ed157f2b92df73fa92316d95a8f2b92cfea49de096ed3a8003cae4b3fa92313b48a7003cae4b3fa92316a8c97
  | 7, 3, 3 => 0x3cae4b3fa92316ed1b7f2b92cfea4916316ed5a800392cfea88c5bb568097003cacfea48c5bb568247003cae4b3fa92306ed5a7003cacfe408c5bb5685a7003caeef3fb4e8d8c5bb7e4b3fcbf08a923166d5a8003cae4b3fa92316ed6970033f8c5bb5685a0900d7003e3e4b3f895bb5685a7003caf0f28a92316ed3a7003cae4b3fa92317c8ed7003cae4b3fa92316ad5a7003cae4b6ea91bb568867003cae4b3fa92316ed107
  | 7, 3, 4 => 0x3cae4b3fa927c6ed157003cbcfea48c5bb568227003cae4b638c58d5685a7003cae4b3fa92316ed2d7003dce4b3fa920966d5a7003d7e4b3fa92314e8a17003cae4b3fa56316ed5a7003cacfe096ed5a4545a7003cae4b3fa9231454a87003cae4b3fbc23166cfc7003cae4b3fc8ea47e9bb7003cae4b3fa92316ed5b7002a48c5bb568370900d7003e3e4aa4895bb568377003cae4b3fb66a48c5bb7003cae4b3fa92316ed717
  | 7, 3, 5 => 0x3caa91bb568780dc24700392cfea48c53a2840d7003cae4b3fa92096a55a7003cacfea4825bb454f57003cae4b3fa92316ed167003cae4b3fa926666cf57003cae4b3fa92316993a7e4b7dde33fa923166d5a8f2b92cfedba92848c5bb8003cae4b7dbfa848c55a7003cacfdbb56878168247003cacfedba92096ed5a7003caa92096ed5a454377003cae4b3fa922c6ecc97003cae4b3fa92316ed037003e8e4b3fa52316ed157
  | 7, 3, 6 => 0xf2b92cfea4a0e096ed5a8003cae4b3fa92316ecce7003cae4b7da12056ed5a7003cae4b3fa92316ec697003cae4b3fc22316155a7003cacfea49de096ed157003cae4b3fa92316ed0d7f2b92cfea48c5bb454d08003cae4b3fa92666ecf37003cae4b3f8c5bb168447003cae4aa48c5bb56839700392cfea48c59b5680a7003cae4b3fa92316ecc07003cacfed3a92316ec247f2b92cfea48c5f43b4c98003cae4b3fa923177dbb7
  | 7, 3, 7 => 0x3cae4b3f831bb5685a7003cae4b3fb26316ed157003cae4b3fa927c66d5a7003cae4b3fa913a284787003cae4b3fb86a48c5bb7003cacfea4825bb454ed700392d833fbc2a48c5bb7003cae4b3fb22a48c5bb7003d7e4b3fa91bb4e8787f2b92cfea4a12316ed368003cacfea48c5bb45418700000f2b3fa92096ecd7600392d833fa9231568a17003cae4aa48c5bb110377003cae4b3aa92316ed3a7003cae4b34a92096ed5a7
  | 7, 3, 8 => 0x3cacfef0b3ea4825bb7003cae4b3fa9209568a17003cae4aa48c5bb340377003cae4b3fa92316795a7003cae4b3fa927d6a95a7003cae4b3fbbea48c5bb7003cae4b6ea925a7f9bb7003cae4b3f825bb4e85a7f2b92cfefaa92316ed5a8f2b92d8f3fa92778255a8003cae4b3fa92518c4a17003caf0f3fa92096ed157003e8e4b3fa523166d5a7003cae4b3fa927466d5a7003cae4b3fa920e568a17003cae4b3f8c5bb3405a7
  | 7, 3, 9 => 0x3cae4a31568a1168377003cacfefea923156824700392cfea46ed3a1e00d7003cae4b3fa927e8c5bb7003cae6f3fa92096ed5a7f2b92df73fc1a316ed5a8f2b92df73fc26096ed5a8f2b92cfea4825bb568248003cacfea48c515284247003cae4b3fa7a316ed5a7003cae4b3fbc2a4825bb7003cae4aa4825bb4e8377003f2e1b3fa92316d95a7003cae4b3f8c5bb4c05a7003cae4b3fa92096ed487003cae4b3fa92316ecc37
  | 7, 3, 10 => 0x3cae4b3fa92316ed727003cacfea4825bb454377f2b92cfea4919bb568b38003f2e1b3fa92316ed557003cae4b3fa92316ed617f2b92cfea48c59b568d08003cae4af08c5bb168377003cae4aa48c5bb4c0377003cae4b3fa92317a8a17003caecb3fa92096ed5a7003cae4b3fb2ea48c5bb700392cfea4946316ec0d7003cae4b7da0e316ed5a700392cfea48c5bb5880d7003cae4b63c0aa48c55a7003cacfea4855bb569157
  | 7, 3, 11 => 0x3cae4b3fa92136ed5a700392cfea48c5ea6ec0d7f2b92cfea48c5b6568c98003cacfea4815bb568247003928c5bb5685a0dc0d7003cae4b3fa92316ecf67f2b92cfea4855bb56818800392d833fa91bb568787003cae4b3fa923135ca17f2b92cfea49b6096ed5a8003cae4b3f8c5bb5685a70033fa92316ed150900d7003e3e4b3fa92256ed157f2b92df73fa92316ed3a8003cae4b3fb9ea4825bb700392cfea4825bb5680d7
  | 7, 3, 12 => 0xf2b92df73aa92316ed5a8003caca2a48c5bb5680e7003cae4b3fc2631781867f2bc3e4b3fbfaa48c55a8003cae4b3fa92316715a7003cae4b3fa92316ecc47003cae4b3fa92516ec787003cae4aa48c5bb568377003cae4b3fa92316eccc7f2b8acfea48c5bb568c98003cae4b3fbaea48c5bb7f2b92cd6a48c5bb568c98003cae4b3fa7e316d95a7003cae4b3fa922d6ed5a7f2b92cfea48c5bb5688e8003cae5f3fa92316ed5a7
  | 7, 3, 13 => 0x3cae4b3fa92096ed657f2b92cfea48c5e06ec8f8003cae4b3f8c5bb5d84e7003cae4b3fa7e316ed55700392cfea48c5bb35c0d7003cae673fa92316ed15700392cfea4a523166d3a7003cae4aa482dbb568377f2b92cfea48c5bb554c98003cacfea48c5bb454bd700392cff2fa923166d5a7003cae4b3fa92316ed467f2b92cfea48f5bb568c98003cae4aa48c5bb4f0377003cae4b3fa92316ed747003cae4b63a9231635157
  | 7, 3, 14 => 0x3e0e4b3fa92316ed5a7003cae4b3fb12a48c5bb7f2b92cfea4a26096ed5a8003e2e4b3fa92086ed5a7003cae4b3fb4e316ec5a7003cadbaa47f9bb568247003cae4b3fa91ea6ec787003cae4b3fa927c6015a7003cae8f3fa92096ed157003cae4b3fa92096a95a7003cae49bb56878168377003cae4b3fc02316ed5a700000f2b3f825bb4545a6003cacfef0a923166c247003cacfea46ed151e024700394cfea48c5bb5680c7
  | 7, 3, 15 => 0xf2b92cfea48c5bb56811800392cfea48c5bb5953a7003ede4b2fa92096ed5a700392cfe948c5bb5680270033fa923166d5a0900d7003e3e4b3fa922566d5a7003cae4ad3a92316ec37700000f2b3fb6ea4825bb6003cae4b3fa92156ed3a7003cae4b3da92316ed5a7003cae4b3fa927c568a87003cae4b3fa92317d0ec7f2b92cfea48c5bb568668003cae4b3fad6a48c5bb700000f2aa4825bb454376003cae4aa48c5bb568357
  | 7, 4, 0 => 0x3cae4b3fa9231568a37003cae4b3fa927f8c5bb7003cae4f3fa92316ed5a7f2b92cfefea9231569158f2b92cfea48c5bb568168f2b92cfea4865bb568c98f2b92cfea4a123166d158003cae2b3fa6a316ed5a7003cacfea48c5bb4a8247003cacfea48259b569157f2b92cfefea92096ed5a8003cae4b35a6a316ed5a7003caeb33fa92196515a7003cae4b3fa92316ed247003cae4b3fbc2498c5bb7003cae4b3fa91bb35c787
  | 7, 4, 1 => 0x3cde4b3fa923166d5a7003f2e1b3fa92316ed3a7003cae4aa48c515284377003cae4b3fa91bb568747003cae4b3fa92316ed4e7003cae4b3fbfa315685a7003cae4b3fa92326ed5a7003cae4b3fa92316d55a7f2bbbe4b3fa923d6ed5a800392cfef1a92316ec0d7003cae4b3f8c5152845a7f2b92dfb3fa92316ed5a8003cacfea46ed5a20c247003cacff098c586568247003cacfea466d5a1e0247003cae4b3fa92313249b7
  | 7, 4, 2 => 0xf2b92df73fa92056ed3a800392cff2fa9231568a87003cacfea48f5bb5c424700392cfe316ed151680d7f2b92cfec0a92848c5bb8f2b92cfea48c5bb568d38003bde4b3fa92316ed5a7003cae4b3fa92316ed207003cae4aa48fdbb568317003cae4b7dbfa316ed5a7003cae4afea923156837700392cbf28a923166d5a7003cacfea48c5bb568237003cae4b3fa923166c447003cae4b3fbc2a48c5b27003cae4b3fb6ea48c4a17
  | 7, 4, 3 => 0x392cfedba92316ec0d7003cae4b3fa924c825bb7003cae4b3fa923166cd07003caeef3fa9209568a1700392d833fa92316ed0b700392a92316ed150dc0d7003f2e1b3aa92316ed5a7003caeb33fa92316513a700392cfea48c5b25680d7003cacfea4825bb56871700000f2b3fa92156ed156003cacfea48c5c75681d7003cae4b3fa92316ed157003cae4b3f815bb5685a7003cae4b3f8c5865683f7003cae4b3fa92548c5bb7
  | 7, 4, 4 => 0x3cae4b3fa927d6013a7003cae1b3fa92096ed3a7003cae4b3fa7e316ed3a7003cae8f3fb3ea48c5bb7003cae4b3fa92314d8a17f2b92cfea48c5bb4e8c98003cae4b3fbfac4a92317f2b92cfea49f20966d5a8003cae4b3fa920966d3a7003caeef3fbc2a4825bb7003cae4aa4815bb568377003cae4b3fa92317a5bb7003cae4b3fa92316cd5a7003cae4b3f8c5ca568527f2b92cfea48c5a6568c98003cae4b3fa92466ecb37
  | 7, 4, 5 => 0x3cae4b3fa92096ed0b700392cff33a923166d5a7003cae4b3fa92316ec8e7f2b92d5ea48c5bb408c98f2b92cfea48c5bb4e88b8003cae4b3fb82a48c5bb7003cae7b3fa92096ed5a7003cae4b3fa921d568a17003cae4b3fa92316ecbc7003cae4b3fa92316d8c97003cae4b3fbc23166c5a7003cacfea4825bb569107003cae4b3f6ed151e05a7003cae4b3fa92216ed367003cae4b3fa923166d307003cae4b40a92316ed5a7
  | 7, 4, 6 => 0x3cae4aa46ed151e0377f2b92df73fa92096ed158f2b92df73fc16316ed5a8003cae4b3fa91b2568787003cae4b3fa92317d0e7700392cff06a92316ed3a7f2b92cfeb8a92316ed5a8003bbcfea4825bb5680d7003cae4b3fbc2a4875bb7003cae4b6e7f9bb5685a7003cae4b3fc36a48c5bb7003cae2b3fa92316ecc97003cae4b3fa92316f95a7003cae4b3fa921f6ed5a7003cae4b35a92316ecc97f2b92cfea4a12316ed108
  | 7, 4, 7 => 0x392cfea48c5c15680d7f2b92cfea48c5bb514c98f2b92df72fc26316ed5a800392cfea48c5bb4d80d7003cae4b3fa92317015a7003cae4b5ca92316ed5a7003cae4b3fa92316ed287003cae4b3fb1ea48c5bb7003cae4b3aa7e316ed5a7003cae4b3fa923d6ecc97003cae373fa92096ed5a7f2b92d8f3fc26a48c5158003cae4b3fb6ea46ec78700392de33fa92316ed3a7f2b92ceaa48c5bb568c98003cae4af0a923166c377
  | 7, 4, 8 => 0x3cae4b3fa91cb6ed5a7f2b92cfea4815bb568848003cae4b3f8c5bb4a85a700392a923166d5a0dc0d7003cae4b3fa927c5fd5a7003cae2f3fa92316ed5a7003cae4b3fa92316e15a7e4b3fa92316ed3a324c38003cae4b3fa923166d5a700392cfea4875bb5680d7003cae4b3fc26878c55a7003cae4b3fa91bb5e06a7003cae4b3fa92317b0ed700392cfea48c5c666d5a7003cae4b3fa92666ece4700392cfe3166d5a1680d7
  | 7, 4, 9 => 0x3cacfea4825bb324247003cae4b3f6ed5a20c5a7003cae4b3f66d5a1e05a7003cae4b3fa92316ecdb7003cae4b3fa92316ed517003cae4b3fa91bb4d8787003cae4aa48c5bb4a8377003cae4b3fa6a316ed3a7003cae4b3fa92316ed79700392cfee1a923166d5a7003cae4b3fa92316b93a7f2b7ddd73fa92316ed158003ede4b2fa92316c95a7003cacfea4825bb45500700392cfea48c5bb4600d7003cae4b3fa92317ccec7
  | 7, 4, 10 => 0xf2b92cfea48f5bb568138003cae4b57a92538c5bb7f2b86df73fa92096ed5a8003cae4b3fbc2316ecfc7003cae4b3fbfaa48c5157003cae4b3fa92196ecc97003cae4b3fb4ea48c59b7003cae4b67a91fe6ed5a7003cae4aa46ed5a20c377003cae4b098c586568377003cae4b3fb9e316ecfb7003cae4aa466d5a1e0377f2b92df73fa920966d5a8f2b92dd33fa92096ed5a800000f2b3fa920966d156f2b92cfea4a1e096ed5a8
  | 7, 4, 11 => 0xf2b92cfef0a9284825bb8003cae4b3fa92097d0ed7003cae4b3fa92056ed157003cacfea498231568a17f2b92cfebca92316ed158f2b92cfea48c5bb568de8003caa923d6ed5a0dc247003cacfea4825bb5681c7003caf0f28a92316ecc97003cae4b3fa92666ecf57f2b92df763a92316ed158003cae4b3fb9e316ecfc7003cacfea48e9bb568247f2b92cfea48c5bb594788003cacfe3d6ed5a168247003cae8b3fa92316ed107
  | 7, 4, 12 => 0xf2b92df73fa92316b95a8f2b92cfea4855bb568c98003cae4b3fa92095689b7f2b92cfea48c5bb568908f2b92df73fb3ea48c5bb8003cae4b3fc7af07e1bb7003cae4b3fa92316ec427003cae2b3fa927d6ed5a7003cae4b3fa92316ecd37003cae4b3fc79f8568a17f2b92cfef0a92316ecb88003cae4b66a92096ed5a7f2b7dcfea48c6096ed158003cae4b7da1e316ed5a7003cacfef0a92608c5bb7f2b92cfea48c59b5687d8
  | 7, 4, 13 => 0x3cae4b3fa92746ed5a7003cae4b3fa92316ed6c7003cae4a848c5bb568287003cae4b3fa927c6ed5a7003dccfea48c59b568247003cae4b3fa92317193a7003cae4b6ea91fe6ed157003cae4b3fa9231524a17003cae4b3fa92346ed5a7003cae4b3fa9231698c97003cae4b3fa925a8c4a17f2b92cfea4825bb4e8d08003cae4b3fa92316ec6b7003cacfea48c5bb5681f7003cae4b3fa9231568a870033fa92608c5bb5680d7
  | 7, 4, 14 => 0x3cae4b7dbc2848c5bb7003d7f2b3fa92096ed15700000f2b3fa92096ed106003cae4b3fa91bb3bc787003caeeb3fa92096ed5a7003cae4b3fad6316ec447f2b92cfef0a92316ece48003cae4b3fa92316ed087003cae4b7da1231568a17003cae4b3fc0a316ed3a7003cae4b3fa9231780a1700392cfef0a92317180d7003cae4b3fa92316ed1e700392cfea48c4c92840d700392cff1e7e1bb5680d7003e8e4b3fa52316ed5a7
  | 7, 4, 15 => 0x3cacfea48f1bb56824700392cfea48c5e06ec0d7003cae4b3aa92316ecc97f2b92cfea4825bb454c9800392cfea48c5bb5240d7003cacfea4981bb568787f2b92cfef0a92316ecc3800392cfea496a316ec0d7003cae4b3fa920566d5a7003cae4b3fa92317d1897f2b92cfea48c5bb4a8d3800392d833fa92316355a7003cae4b58a92316ed5a7f2b92cfefebe2a48c55a8003cae4b3fa92312844e700392cfea48c59b4540d7
  | 7, 5, 0 => 0x3cae4b3fb9a9a8c5bb7fcb86cfea48c5bb568c98003cae4b3fa91bb454837003cae4b3fc2631619157003cae4b3f825bb3245a7003cae4b3fa919b454787003cad473fa92096ed5a700392cfea48c59b5683b7003cacfea4825bb4540d700392cfea48c5bb1380d7003caeef3fbc28d8c5bb7003cae4b3fa90c9284787003cacfea48c5bb5bc247003cae4b3fb8aa48c4a1700392df6848c5bb5680d7003caeef3fa3631568a17
  | 7, 5, 1 => 0x392cfee2a92316ec0d7003caecf3f825bb5685a7003bbcfe8d8c5bb5680d700000e4b3fb86a48c59b6003cae4aa4825bb32437700392cfea47195a1e00d7003cae2b3fa92096ed5a7f2b92cfef0a92316ec658003cae4b3fa91bb524787003cae4b3fb26316ed5a7003cae4b35a92096ed5a7003cae4b3fa925a6ec787003cae4b6ea91fe66d5a7003cae4b3fa92096d95a7003f2e1b3fa7e316ed5a7003cae4b3fc7ea48c5bb7
  | 7, 5, 2 => 0x3cae4b3fa91bb1e04e7003e3e4b3fa927a6ed5a7003cae4b3fa92316a9497003cae4b3fa92096ed557003cacfea9a92096ed5a7003cacfe316ed3a168247003cae4b3fa9231440a17003cae4b3fc5a316ed5a7003cae4b7da11bb568787f2b92cfea4825d16ed5a8003cae4b3fa92316ed477003cae4b3fa91e06ec78700392cfea46ecc91e00d700392cfea48c5c65940d7f2b92cfea48c5bb4e8138003cae4b3fa9231534a17
  | 7, 5, 3 => 0x3cae4b3fa92076ed5a7f2b92cfe9f8c5bb568c98003cae473fa92316ed5a7003cacfef0a92316ec247003caa92316ed3a0dc247003cacfea4885bb568247003cae4b3fa923166d2a7f2b92cfea48c5bb594c38003d8e4b3fa923166d5a7003cae4b3fa92315c4a17f2b92cfea48259b568c98003cacfea48c55a284247f2b92df72fa92316ed158003cacfea48f5bb454247003cacfea4825bb651157003caecea4825bb568377
  | 7, 5, 4 => 0x3e3e4b3fa92256ed5a7003cae4b63a92316455a7003cae4b3fa919b568837003cae4b3fa91bb568817f2b92cfea48c5bb5682e8003cacfea48edbb568247003cae4b37a92316ed5a7f2b92cfea48c5bb4e8e5800392cfea48c5bb4400d7003cae4b3fb8aa46ec787003caeef3fa35bb568787003cae4b3fbbaa48c5bb7003cae4b5cc26316195a7f2b92cfee1a92316ec47800392cfea48c5bb5340d7f2b86cfea4825bb568c98
  | 7, 5, 5 => 0x3dce4b3f8c59b5685a7003cacfea4825bb569157f2b92d333fa92316ed15800392cbea48c5fe66d5a7003cacfea4825bb5680f7003cae4b3fa92316ed5d7003cacfea4902316ed5a7003cae1b3fa91bb568837003cae4b3fa92316ed64700392cfea48c5bb5c40d7f2b92cfeb6a92316ed3a8003cacfee7a92316ec247003d7e4b3fa92316993a7003cae4b63cff028c55a70033fa92316ed5a0900d7003cae4b3fa923169d5a7
  | 7, 5, 6 => 0x3e1e4b2fa92316ed5a7003dce4aa48c59b568377f2b92cfecfa92316ecc98f2b92df72fa923166d5a8003cacfea48f59b568247003cae4b3fa91bb440787003cae4b3fa92316ec937003cae4b3fa92316ed377f2b92cfea48c5bb4548a8003cae4aa48c5c8568307f2b92cfea4a12316ed158003cae4b63a92316355a7f2b92cfea48c5bb524cd8f2b3fa9231825bb454c98003cacfea497e316ed5a7003cae4b3fa91bb534787
  | 7, 5, 7 => 0x3cae4b3fa9231568417003cacfea48c5bb454837003d7e4b3fb86a48c5bb7f2b92cfea4825bb568188003cacfea48c5bb594247f2b92cfe9a8c5bb568c98003cae4b47a9231568997003cacfea46ed5a1c4247003cae4b3fa91bb5c4787f2b92cfea48c5ae568c98003cae4b3fa91bb46c787f2b92cfefea92316515a8003cae4b3fa92156ecc97003cacfea46ed5a1e024700392cfea48c5bb4580d700392cfea48c5bb5680b7
  | 7, 5, 8 => 0x3edcbea48c5bb568247f2b92df33aa92316ed5a800392d833fa92316ed3a7003cae273fa92096ed5a7003cacfea48f6096ed5a7003cae4b3fa923130ca1700000f2b92d8f028c55a6003cae4b3fa92316ec447003cae4b3fa92316ec507f2b92cfef6a923166d5a8003cae4b3fa92316ed447003cae4b3fbc2a49f19b7f2b92cfee2a92316ec468003cacfea48c5aa568247003caf0f28a92096ed5a7003cae4b3fb86a48c4a17
  | 7, 5, 9 => 0x3cae4b3fa66316ed5a7003cae4b3fa92316ecd07003cae4b3fa920c6ed5a7003e2f2b3fa92096ed157003cae4b3fa92096995a7003cae4b3fa92316ed067003cae8f3fa92316ecd77f2b92cfea48c59b5688a8f2b92cfef0a92096ec24800392cfea49f19b5680d7003cae4b3fa92316fd5a700392cfee1a92316ec0d7003cae4b3fa92316ed597003caea33fa92096ed5a7003cae4b3fa924b8c5bb7003cae4b3fbc2a4824a17
  | 7, 5, 10 => 0x3cae4b3fa92316ed307003cae8b3fa92316ed157003cacfea48c5bb568257003caeeb3fa36316ed5a7003cae4b3f8c55a2845a7003cae4b3fa8e316ed5a7003cacfea48b1bb56824700392cfef0a92096ec0d7003f2e1b3fa92316ecc9700392cfea48c5bb30c0d700392cfea48255a2840d700392d0ea48c5bb5680a7003cae4b3fa92096ed3a7003cae4b3fc2631568af7003caecf3fa92096ed157003cae4b3fa92036ed5a7
  | 7, 5, 11 => 0x3cae4b3fa92096ed457003caeb33fa9231650c97003cae4af0a92316ec377003cae4aa4885bb568377003cae4b3aa92096ed5a700392cfea48c5bb5840d7f2b92cfea491a096ed5a8003cae4aa48c55a284377003cae4b3fb86a46ec787003cacfea4981bb568f57f2b92cff10a92096ed5a8003cae4b3fbc2316ec5a7003cae4a316ed3a168377003cae4b3f885bb5685a7003cae4b57a92096ed027f2b92cfea48c5bb5a0138
  | 7, 5, 12 => 0x3cae4b3fa92316ed397003cae4b3fa92316ed5a7003cae4b3fa925b6ed5a7003cae4b3fa920966cc97003cae4b3fbb6a48c5bb7f2b92cfea48c5c6568c9800392cff2fbc2a48c59b7003cae4b3fa91bb30c787003cae4b3fb9e316ec5a700392cfe316ed5a1680d700392d833fc26a48c55a7003cacfe096ed5a168567f2b92cfefea92848c5158003cae4b3fa9231739bb700392cfea48c5bb340c37003cae4b39a92316ed5a7
  | 7, 5, 13 => 0x3cae4b3fad6a48c4a17003cae4b3fc3ea48c5897003cae4b3fa920b6ed5a7003cacfea498a096ed157003caecf3fa920966d5a7003cae4b3fb12a48c4a17003cae4aa48c5bb4082d7003cae4b3fa92316ed3c7003cae4ae7a92316ec377003cae4b3fa927d600c9700392a92316ed5a0dc0d7003cae1b3fa92096ecc9700392cfea48c5bb4e8057003cae4b3fa7e316ecc97f2b92cff028c5bb568c98003cae4b3fa92316dd5a7
  | 7, 5, 14 => 0xf2b3fa92096ed156003cae4b3fa9266801bb7003cae4b3f8c5bb5945a7003cae4b3f6ed5a1c45a7003cae4b3fa9231490a17003cae4aa48c5bb61d5a7f2b92cfea48c5bb5687b8003cae4b3f6ed5a1e05a700392cfea4825bb5940d7003cae4b3fa92316ecca7003cae4b3fa92578c5bb7003cae4b3fa92316ed667003cacfea48c59b4e8247003cae4b3fa92026ed5a7003dce4b3fa923166d157f2b92cfea4825bb454d78
  | 7, 5, 15 => 0xf2b92cfea48f5bb568788003cae4b3fa92316ed53700392cff2fa919b568787003dcf2b3fa92096ed157003cae4aa48c5bb594377003cae4b3fa92316f55a7003cae4aa46ed5a1c4377003d4e4b3fa92316ed3a700392cfeb5a92316ec0d7003cae4b3fb4ea48c5bb7003cae8f3f8c5bb4545a7003cae4b3f8c5aa5685a7003cae4aa46ed5a1e0377f2b92df73fa92096ed5a800392cfec4a92316ec0d7003cacfea48c5bb42c247
  | 7, 6, 0 => 0x3cae4b3fb12a46ec787f2b92cfea49f6096ed3a8003cae4b3fa92448c5bb7003cacfe8d8c5bb5680f7003cacff28a92096ed157f2b92cfea4a0e316ed158003cae4b3fa6a316ecc97003ede4b2f8c5bb5685a7003cae4b3fa9231771bb7003cae4b3fa92316b8c9700392cfea48c5bb4900d7003cae673fa91bb454787003cae8ea48c5bb454377003cae4aa48c5aa568377003cae4b3fa921a6ed5a7003cae4b3fa92316ed2b7
  | 7, 6, 1 => 0x3cae4b3fa92216ed157003cae4aa48b1bb568377003cae4b3fa92316c93a7003caf0f28a92316ed367003cae4b3fa9231454a17003cae4b3fa6e316ed5a7003cae4b3fa91bb490787003cae4b3fa92316695a7003cae4b62a92316355a7003cae4b3fa922f6ed5a7003cae4b3f8b1bb5685a7003cae4b3fa92316ec497003cae4b3fb42a48c5bb7003cae4b3fad6a46ec787003cae4b3fa92316ed1c700392df760a92316ed5a7
  | 7, 6, 2 => 0xf2b92cff28bfaa48c55a8003cacfea48c5bb5ac247003caeef3fa92096ed3a700392cfea48cdbb568087003cae4b3fa92056ed5a700000f2b3fa92606ecf56003cae4b4ea92316ed02700392cfea48c5bb4540d7f2b3fa9231825bb454d78003cae4b3fbc2316ec4e7f2b92df73fb6e316ed158f5f92cfea48c5bb4e8c98f2b92df73fc26316ed158003cae233fa92096ed5a7003cae4b3fbfaa48c55a7003cae4b3fa92046ed5a7
  | 7, 6, 3 => 0x3f2e1b3fa92096ed5a7003cae4b3f8c5bb568597f2b92cfea4825bb568b58003cae4b3fa921d6ed3a7003cae2b3fa92316ed497003cacfea49f6096ed157003cae4b35a92316ed497003cae4b5cbc2a48c5bb7003cae4b3fa9231718c97003cae4b3f8c59b4e85a7003cae4b5ca9231568a17003cae4b3fa92096ecbd7003cacfea48c5f43b424700392cbea48c5bb568017003cacfea4826086ed157003cacfea48c5bb5c41c7
  | 7, 6, 4 => 0x392d72a48c5bb5680d7e4b60cfea48c5bb568c98003cae4b3fb6aa48c5bb7003cae4b6ea91fe6ed5a7003cae4b318c5bb5685a7003cae4b3f8c5bb42c5a7003cae4b3fa91bb454717f2b92df73fc263166d5a8003cae4aa47f9bb568297003cae4b3fbc2a48c59b7003cae4aa48c59b4e8377003cacfea48c55a26c247003cae4b3fa922166d5a7003cae4b3fa91bb454787003cae4b3fa923170d5a7003cae4b3fc0a316ecc97
  | 7, 6, 5 => 0x3dce4b3fa927c66d5a7003cae4b3fa92656ecf57003cae4b3fb9ea48c59b700392cfea48c59b5680d7f2b92df73fa92316c95a8f2b92cfea4946316ecc98003cacff28b3ea48c5bb7003d2e4b3fa923166d5a7003caeb33fa92096515a700392cfef0b86a48c59b7003cae4b3fab2a48c55a7003cae4b3fa9231544a17003cae4b3fb56a48c5bb7003cae4aa48c5bb42c377003cae4b3fa92315e4a17003cae4b3fa92316a9157
  | 7, 6, 6 => 0x3cae4b5ca91bb568787f2b92cfefea92316ed158003ece4b2fa92316ed5a7003cae4b3fa92316ecd67f2b92cfec4a92316ec4b8003cae4b3fbc2313f0a17003cae4b3fa927666d5a7003cae4b3fa7e096ed5a7003cae4b3fa92316ed2a7003cacfea4825bb66d157f2b92cfea4825bb568c98003cacfea48c5bb5b8247003ede4b2fa92316ed157f2b92cfea48c5bb4d8d18003cae4b3fafea48c5bb7f2b92df73fb6ea48c5bb8
  | 7, 6, 7 => 0x3cae4b3fa92663d4a17003cacfe316ecc916824700392d533fa923166d5a7003cae4b3fa923166d657e4b3fcbea4a523166d5a8003cae4b3fa919b568717003cae4b3fa922c6ed157003cae4b3fa91bb3d4657003cae4b3fa91bb568837003cae4b3fc26316195a7003cae4b3fa919b568787003cae4b3fa92316ed4a7003cae4b3fa9231755bb7f2b92cfea48c5ea6ecc9800392cfea48c5bb5440d7f2b92cfea48c5bb568128
  | 7, 6, 8 => 0x3cae4b3fb3ea4825bb7003caedb3fa92316ed5a7003cae4b3fa91bb544787f2b92cfef7a92316ed3a8003caa92316ecc90dc247f2b92cfea48c5bb568b68003cacd6a48c5bb568247003cae4b3fa92316ecb97f2b92cfea48c5a1568c98003cae8f3fa923166d157003cacfea48c5b6568247f2b92cfea48c5bb5688f800392cfef08c5bb3f00d7f2b92df73fa92316ed368003cae4b3fbc2316ece17f2b92cfea496a316ec688
  | 7, 6, 9 => 0x3cae4b3fbc2a48c4a87f2b63cfea48c6096ed158003cae4b3fbc1bb3f0787003cacfea4825bb569307003cfe4b3fa91bb568767003cacfea4982316ed3a7f2b92cfea4a12096ed3a8003cae4b3fa6a096ed5a7003cae4b3fc26316455a7003cae4b3fa92096b95a700392cfea4999bb3d40d7003cae4b3fa923d6ed717003cacfea48c5bb554247003ede4b2fa923166d5a7f2b92df72fa92316ed5a8003cacfea48f5bb568247
  | 7, 6, 10 => 0xf2b92d233fa92316ed5a8003cae4b6aa91fe6ed5a7003ede4b2fa92316ed517003e8e4b3fbc2948c5bb7003cae533fa92096ed5a7003cae4b3fbc2a49f1bb7003cae4b3fa92316ec4a7003cae4b3fa92317095a7003e8e4b3fa5231568a17f2b92cfea48c5c66ed3a8003cae4b3fc79f86ed3a7003cae4b3fa927c568a1700392e033fa92316ed5a7003cae4b3f8c5f43b45a7003cae4b3fa92598c5bb7f2b92cfea4a12316ed308
  | 7, 6, 11 => 0x392cfea49f1bb5680d7003cae4b3fb0aa48c5bb7003cae7b3fa92316ed15700392cfea48c5c64e80d7003cae4b3fa924766d5a7f2b92cfea4815bb66d5a8003cae4b3fbc231761bb7003cacfea4825bb601157f2bc3e4b3fa923d6ed5a8003cae1b3fa922c6ed5a7f2b92def3fa92316ed5a800392cfea48c55a2a00d7003cae4b3f8c55a26c5a7003cacff22a92316ed5a7003cae4aa48c5f43b4377003cae4b3fa922c66d5a7
  | 7, 6, 12 => 0x3cae4b3fa915a2a0787003cae4b3fa92126ed5a7f2b92cfea48c5bb568c28003cae4b3fa92226ed5a7f2b92cfea48c5bb514ce8003dfe4b3fa52316ed5a7003cae4b3f8c5bb1684d7003cacfea4865bb568247003cacfea48c5bb5c5157f2b92cfefea92318255a8003cae4b7da12316ed3a7003cae4aa48c55a26c377f2b92cfea48c5bb5688a8003cacfea4825bb5c4247f2b92cfea48c5bb4e8e48003cae4b3fb7aa48c5bb7
  | 7, 6, 13 => 0xf2b92cfea48c5b2568c98003cae4b3fc063166d5a7003cacfea4a12096ed15700386cfea48c5bb568007003cae4b3fa92317d18f700392cfee1a92316ed9b7f2b92cfee7a92316ecd08003cae4b3fb52a48c5bb7003e8e4b3fa51bb568787003e2e4b3fa923166d5a7f2b92cfea48c5bb5c4188003caeef3fa36316ed3a700392d833fa92316ecc97003cae4b3fa92315689c7003cae4b3fb32a48c5bb7f2b92cff2fbf2a48c55a8
  | 7, 6, 14 => 0x3cae4b3fba6a48c5bb7003cae4b4da92316ed5a7003cae4b3fa923166d0b7003cacfef0a9231284247003cae4b3f825bb1684e7003cae4b3fc0a096ed5a7003cacfea4825bb5f9157003cae4b3fa92096ecc97003cacfecfa9231825bb7003cae4b3fa92316ed2e7003cae4b3fa92097195a7003cae4b3fa927c6a95a7f2b92cfedba92316ecc98003f2cfea48c5bb568277003e2e1b3fa92316ed5a7003caef33fb3ea48c5bb7
  | 7, 6, 15 => 0x3cae4b3fa91bb568777003cae4b3f8f5bb5685a7f2bbbcfea4825bb568c98003cae4aa48c5b6568377003cacfea48c5a6568247003cae4b3fc0a317a9bb7003caecf3fa92096ed5a7f2b92dcb3fa92096ed5a8e4b3fcbf06a92316ed5a8003cae4a316ecc9168377003cae2b3f8c5bb5685a7f2b92df73fa923166d158003cae4b358c5bb5685a7f2b92cfea4a1e316ed158003cae4b3fbc2b58c5bb7003cae4b3f8c5b65685a7
  | 7, 7, 0 => 0x3cae4b3fa923166d237003cae4aa48f5bb568377003cae4b3fa92316ec8f7003cacfea4825bb568277003cae4b3fa923a6ed5a7f2b92cfea48c5bb4d8c980033fbc2a48c5bb0900d7003e3e4b3fbc2a4895bb7f2b92df72fa92056ed5a8003cae2aa48c5bb5683770033fa9231568a10900d7003e3e4b3fa9225568a17003cae4b3fa92066ed5a7003cae4b3f8c5bb5545a7003cacfea48c5bb4e8247003cacfea4825fe6ed157
  | 7, 7, 1 => 0x3cae4b3fa926f8c55a7003cae4aa48c59d568377003cae4b63bc2a48c58d7003cae4b3fa92558c5bb7003caceaa48c5bb568247f2b92cfea49da0966d5a8f2b92cfeb5a92316ed3a8003cacfef0a92096ed157003caeef3fa91bb568837f2b92cfea49de316ed3a8f2b92cfea4875bb568c98003cacfea48255a454a17003cae4aa48c5bb554377003cae4b3fa9231684c97003cae333fa92316ed5a7003cad5ea48c5bb408247
  | 7, 7, 2 => 0xf2b92cfea4825bb568d78003cacfea498a096ed5a700392d8ea48c58d5680d7003cae4b3fa92376ed5a7003cacfe096ed5a1682470033fa92096ed5a4540d7003cae4b3fa92314549b7003cacfef0a91bb1e0247003cae4b3fa92316ec48700000f2b3fa92096ed306003cacfea48c59b324247f2b92cfea4825bb568138003cacfea4568a11e024700392cfea48c5bb5900d7003cacfea48c5bb514247003cae4b63bdea48c55a7
  | 7, 7, 3 => 0x3cae4b63c0a316ed5a7003cae4b56a92316ed0170033fa91bb568780900d7f2b92cfea48c5bb4e8198003cae4b3fa92316ed5f7003cae4b3fa919b568647003cadbf3fa92316ed5a7f2b92cfea4825bb568228003caa92096ed5a0dc247003cacfea4982096ed157003cae4b3fa92316ed137003cae4b3fa91cc5686d7003cae4b3fa9231284447003cacfef2a92316ec247003cae4b3f865bb5685a7003dce4b3fa923166d5a7
  | 7, 7, 4 => 0x392daf3fa923166d5a7003cae4b63a918d568787003d7e4b3fa92316ecd07003caf0f288c5bb5685a7f2b92cfea48c59b5688c8003cae4b3fa92316a55a7f2b92cfea49f27466d5a8003e3e4b3fa92256a95a7003cae4b3fa927c66d3a7f2b92df73fa92316ed108003cae4b3fa926b66d5a7003c8e4b3fa92316ed5a70033fa92316ed650900d7003cae4aa4865bb56837700392cfea48c5bb594067f2b92df73fa92316ed4d8
  | 7, 7, 5 => 0x3cae4b3fa92314c0a17003cae4b3fa92316ed677f2b92cfea4825bb4e8248003cae4b3fa920f6ed5a7003cae673fa91bb568717003cae4b3fa92316ecc27003cae4b3fa92094e8a17003cae4b3fa92316ed6f7003cae9f3fa923166d5a7003d7e4b3fa92096ed3a700392cff0ea92316ed5a7003cae4b3fa923c6ed5a7f2b3fa9231825bb45478800392cfea48c5bb1100d7003cae4b3fa92316ed337003cae4b3fa9231340a17
  | 7, 7, 6 => 0x3cae4af0a9231284377003caeaf3fa923164d5a7003cacfea4825bb5692a7003cae4b3fa92316d9157003cae4b3fbaaa48c5bb7f2b92cfea48c5bb568bf8f2b92cfea48c59b4e8d0800392cfea48c5bb3400d7f2b92dbb3fbc2a4825bb8003caeb33fa92096ed157003cae4b62a92316315a7003caf0ea48c5bb5683d7003cae4b34a92316ed5a7003cae4b3fbc2312845a7003cae4b3fc71f86ed5a7f2b92cfea48c5bb568ba8
  | 7, 7, 7 => 0x392cfea48c5c6568077003cae4b3fa923d6ed157003cae4b3fa923166d0a700392cfea48c5bb4c00d7f2b92cfea48c5d16ed158003cae4b3fa92316ec43700392cfe31568a11680d7003cae4b3f8c5bb4e85a7003cae4b3fa91bb1e0447f2b3fa92608c5bb568c98003cae2b3fa92316ed157003cae4b3fa92196ed247003cae4b3f8c5a65685a700392cfea4825bb4e80d7003cae4b3fa92316c8c97003cae4b35a92316ed157
  | 7, 7, 8 => 0x392d833fa92096ed5a700392bc2a48c5bb0dc0d7f2b92cfea48c59b454c98003cacfea4855bb56824700392a9231568a10dc0d7003cae4b3fbc2a48c5bb7003cae4aa48c5bb4e8377003cae4b3fa92216ed5a7003cae4b578c5bb4085a7003e8f2b3fa92096ed157003cae4b3fa92316915a7003cae4b3fa92316ed487003dee4b3fa92096ed5a7003cae4b3fa9231568a17003cae4aa48c5a656837700392cfef08c5bb1680d7
  | 7, 7, 9 => 0x3cae4b3f8c5bb5145a7003dce4b3fa9231568a87003cae4b3fa922e6ed5a7003cae4b3fb6e317e1bb7f2b92cfea48c5bb524c98f2b92df73fb86a48c5bb8003cae4b3fa92316ecd87f2b92cfea496a316ecc98003cae4b3fa923b6ed5a7f2b92cfefea9231568418f2b92df73fb6e316ed5a8003caeef3fa92096ecc97003cae4b3a8c5bb5685a700392cff2fa923166d3a7003cae4b3fa92776015a7003cae4b3fa91bb340787
  | 7, 7, 10 => 0x3cae4b3fa921d6ecc9700000f2b3fa9209454a16003cae4aa48c5bb514377003caeaf3fa923166d157003cae773fa92096ed5a7003cae4b3fbc1bb1e05a7003cae4b3f8c59b3245a7f2b92cfea48c5e06ecc98003cae4b3fa91bb4c0787003cee4b3f8c5bb568577003cae4b3fb9ea48c5bb700392cfea48c5bb5680d7003cae4b3f568a11e05a7003cacfea4825bb568567f2b92df73fa927c66d5a8003cae4b3fa9251825bb7
  | 7, 7, 11 => 0x3cae4b3fa92097a9bb7003cae4a096ed5a168377003cacfea48e1bb568247003cae4b3fa92626ecf37003cae4af0a91bb1e0377f2b92df73fbc2a4825bb8003cae4b3fa91bb568797003cae4aa48c59b324377003cae2b3fa923166d5a7003cae4b3fa92766ed5a7003cacfea4825bb454247003cae4b3fb4ea48c4a17003cae4b35a923166d5a7003cae4aa4568a11e0377003cae4aa48c5bb568367f2b92cfea48c5bb3244e8
  | 7, 7, 12 => 0x3cae4b3f8c5bb5685c7003e2e4b3fa92256ed5a7f2b92cfea48c5c6568788f2b92cfee2a92316ecc9800392cfe316ed651680d7003f2e1b3fa92316ed107003cae4b3fa923166d557003cadff3fa92316ed5a7003caecf3fa92096ed2a7003cae4b3fa923d66d5a700392cfdbb568781680d7003cacfea48c5bb2f4247f2b92cfea48c5bb544cb8f2b92cfea48c5d166d5a8003cae4b3fa92196ed157003cae4b3fa9180568637
  | 7, 7, 13 => 0x3cacfea4825bb454eb7003cae4b3fa92316a95a7003cae56a48c5bb568337003cae4b3fa9231470a17f2b92cfea48c5bb45418800392a92316ed650dc0d7003cae4b3fa92096ecd77003cae4b3fc5df86ed5a700392cfed3a92316ec0d7003cae4b3fa92316ed26700392a91bb568780dc0d7f2b92cfedba92316ecd78003cae4b3fa92316ed657003cae4b3fa91bb56871700000cfea4825bb4540d6003cae4b3fa91bb568787
  | 7, 7, 14 => 0xf2b92cfea48c5bb440c98003ede4b2fa92316ed5a7003cae4b3fa92316ec477003cae4b3fa92316ed4c7f2b92cfea48c5bb534c98003cae4b63a92316350b7003caeaf3fa92316515a7f2b92dab3fbc2a4825bb8003cae4b3fa92316ed127003cae4b6aa91fc6ed5a7003cae4b3fa6a316ed497003caf0f28a92316ed157f2b92cfea48c5cf6ed5a8003cae4b3fc2aa48c5bb7003cae8f3fa92316ed157003cae4b3fa92775f95a7
  | 7, 7, 15 => 0x392cfea48c5152840d7f2b92cfea48c5bb568468003cae4b3fa922c6ed5a7f2b92cfea49de0966d5a8003cae4b3fa9231699157003cacfea49f580568247003cae4b3fa921966d5a7003cae4b3fa92316a15a7003cae4b3fa92317c0ed7003cacfe9f8c5bb568247f2b92cfea48c5bb5c4c98003cae4b3fbfaf0a92317003cae4b3fb4ea46ec787003cae4b3fb76a48c5bb7003cacfea48259b568247003cae1b3fa92096ed107
  | 7, 8, 0 => 0x3cae4b3fbc2a4815bb7003cae4b3fa92476ed5a700000f2b3fa92096ed2a6003cae4b3fa9231799bb7003caf0f28a923166d5a7003d3e4b3fa92316ed3a7003e2e4b3fa92096ed3a7003cae4b3fa92316ecbf7f2b92cfea48c59b568188003cae4b3f855bb5685a7003cae4b3fa9205568a1700392cfefea92315680d7f2b92cfea48c5bb568cd8f2b86cfea49de096ed5a8003cae4b3fa9231751bb7f2b92cfea48c5bb568c88
  | 7, 8, 1 => 0x3cacfea4986096ed157003cae4b3fa9115284787003cae4b3fa92146ed5a700392df72fa923166d5a7003cacfecfa92316ec247003cae4b3fa92316ed117003cae4b3fc79f86ecc97003cacfea4825bb4e9107003cae4b3aa92316ed157003cae4b3fa92316b94d7003cae4aa4855bb568377003cae4b3fa72316ed5a7003e8e4b3fb86a48c5bb7003cacfea4982316ecc97003cae4b3fa92317799b7003cae4b3fa92316ed577
  | 7, 8, 2 => 0x3cae4b57a92316ecdd7003cae4b6ebc2a47f9bb7003cacfea48c5bb5c0247003cacfea48c5bb4541e7003cae4b7dcfedb8c5bb7003cae4b5ca92316ed3a7f2b92d2b3fa92316ed3a8003cae4b3f825bb4545a7003cae4b6ea91fe568a17003cae4b3fa92316ed387003cacfe9a8c5bb568247003cae4b3fbfaa4568787003cae4b3f8c5bb5685b7003cacfea48c5ae56824700392cfea4815bb5680d7f2b92de33fa92056ed5a8
  | 7, 8, 3 => 0x392cfea48c5c35680d7003cae4b7da12316ecc97003cae4b3fb6ea4825bb7003cae4b3fa923166d3a7003cae4aa4825bb454377003cae4b3fc06316ed5a7003cacfea4825fc6ed157003cae4b3fa92096c95a7f2b92cfea49f19b568c98003cae4b3f8c5bb2f45a700392cfea48c5c63240d7f2b92cfee1a92316ecc98f2b92df73fa52316ed3a8f2b92df73fa92316d55a8003cae4b3fa924c8c5bb7003cacfea48c6096ecd77
  | 7, 8, 4 => 0xf2b92cfef0a92096ecc98003cae4b31a92316ed5a7003cae4b3fa92316ed0b7003cae4b3fa92314a8a17003cae4b3fbc28f8c5bb700392dbaa47f9bb5680d7003cae4aa48c5bb5d42f7003cae4b57a923166d027003cae4aa48c5bb2f4377003f2e1b3f8c5bb5685a7f2b92cfea48c5bb5684b8f2b92cfeb0a92316ed5a800392cfef0a923166c0d7003cae4aa48c5bb46437700392cfea46ed151e00d7003cae4b3fa927866d5a7
  | 7, 8, 5 => 0x3cae4b3fb7ea48c5bb7f2b92cfea48c5bb490d48003cae4b3fa915a284837003caeb33f8c5945685a7f2b92d8f3fb6ea48c5bb8003caeef3fa36316ecc97003cae4b3fa923166d45700392d873fa923166d5a7f2b92cfea4a22096ed5a8f2b9bcfea48c6096ed5a8003cae4b3fa92317155a7f2b92df73fa92316ed158003cae4b3aa923166d5a7003f2e1aa48c5bb568377f2b9bcfea4825bb568c98003cae4b3fa9231775bb7
  | 7, 8, 6 => 0x3cae4aa48259b568377003edf2b3fa92096ed157003cae4b3f9f5805685a7003cae4b3fa86316ed5a7003cae1b3f825bb5685a7003cae4b3fa92316ed237003cae4b5cc26a48c55a7003cae4b3fa92317c8ec7003cae4b3fa92316495a7003caeb2a48c594568377003cae4b3f8259b5685a700392cfea48c5bb4a80d7003cae4b3fbc2a46ec837003cae4b3fa92096ed367003cae4b3fc26f08c5867003cae4b3fbc2a466c787
  | 7, 8, 7 => 0xe4b3fcbea48c59b568c98f2b92df72fbc2a48c5bb8003cacfef0a923d6ec247003cae4b3fa92698255a7003caeef3f8c5bb568607e4b7dde33fa92316ed3a8003cae4aa49f58056837700392cfea48c59b5940d7003cae1aa4825bb568377003cacfea48f55a284247003cae4a9f8c5bb56837700392cfea46ed5a20c0d700392cff098c5865680d700392cfea466d5a1e00d7f2b92cfea48c5bb568148f2b92cfea48c59b454d78
  | 7, 8, 8 => 0x3cae4b3fa92316ed2f7003cacfe31825bb4545a7003cacfea4a52096ed157003cae4b3fa91bb568807f2b92df73fa923166d5a8003e3e2b3fa92256ed5a7003cae4b3fa92156ed157f2bbbe4b7dcfef08c5bb8003cacfe316ec5a138247003e3e4b35a92256ed5a7003cacff028c5bb568247003cae4b3fa91bb4a8787003cacfea48c5bb324247003cae4b3fa92316ed7a7f2b3fa92316ed15324bd8003cacfea48c5c6568247
  | 7, 8, 9 => 0x3caa9231825bb454377003cae2b3fa92256ed5a7003cae4b3fa92316ecc87003cae4b3fc2586568787003cae4b3fb3e316ec5a7003cae4b3fa91bb568647003caeb33fa9231651247003cae4b41a92316ed5a7003cae4b3fa92316ec467f2b92df6a48c5bb568998f2b92cfec4a92316ecc98003caeff3fa92096ed5a70033fa923d6ed5a0900d7f2b92cfea48c5bb568d9800392e033fbc2a48c5bb7003cacfea49d6316ed157
  | 7, 8, 10 => 0x392e0f3fa92316ed5a7003e8e4b3fa52316ed3a7003cae4b3fa92316ed547f2b92cfea48c5bb490c98003cae4b3fa92316ed6b7003cae4b3fa927c6ed3a7003cae4acfa92316ec377003cae4b3fa926b6ed5a7003cae4b3fa92316ed5e7f2b92df73fa92316ed518003cacff22bc2a48c5bb7003cae4b3f8c5ae5685a7003cacfedba9231825bb7003caebb3fa92096ed5a7003cae4b3fa92314e8a87003cae4b3fa92316eccd7
  | 7, 8, 11 => 0x3cae4b3fa92315689b7003cae4b76cfef08c5bb7003cae4b3fc79bb568897003cae4b63a9231568ac7003cae4b3f8c5bb4685a7003cae9f3fa92316ed5a7003cae4b66a92316ed5a7003cae4b3fa92315689e7f2b92cfef0a92316ec8a8003cae4a9a8c5bb56837700394cfea4825bb5680d7003cae4b3fa92317d0ed7003cae4aa48c5ae568377003cae4b3fa96316ed5a7f2b92cfea48c5bb5688c800392cfea48c5c25680d7
  | 7, 8, 12 => 0x3cae4b3fac2a48c5bb7003cae4b3fa92316ec4d7f2b92df73fa92056ed158003cacfea4982096ed5a7003cae4b3fc7a517e1bb7f2b92cff2fb6ea48c5bb8003cae4b3fa927c66cc97003cacfe316ed71168247f2b92cfea48c5bb4e8d08f2b92d273fa92316ed5a8003cacfea48e5bb568247f2b92cfea48c5bb440d78003f2e1b3fa92316ed157f2b92cfea48c5bb454b58003cae4b3fa921566d5a7f2b92cfef7a92096ed5a8
  | 7, 8, 13 => 0xf2b92cfea48c5bb454c98003cae6f3fa92096ecc97003cae4b3fa920966d157003cacfea4825f66ed157003cae4b3ca92316ed5a7003cae4b3fa92316ed6e7003cacfea48c594568157003cae4b3fa9209324a17003cae4b3fa92316ed0a7003caeb33fa9231651157003caa92316ed710dc247003f2f2b3fa92096ed157f2b92cfea4825bb568e18003cae4b3fc86a48c5bb7003cae4b3fa92316ec4b7003cae4b3fa82316ed5a7
  | 7, 8, 14 => 0x3cacfea48c53a284247003cde4aa48c5bb568347003d7cfea48c5bb4e824700392cfea4825c65680d7003caecf3fbc2a4825bb7003cae4b3fa92096ed497003cae4b3fa925a825bb7003cae4b3fa923166cbd7003cae4b3fa927d601157003cae1b3fa92096ed157003cae4b7dbde316ed5a7003cae4b3fa92667e9bb7003cacfea48c6156ed157003cae4b53a92316ed027003cae4b3fa7e316ed157003caecf3fa9209568a17
  | 7, 8, 15 => 0x3cae4b3fa92316d95a7003cae4b3fa92096ec4e7003caeaf3fa92316ed157003cacfea46ed5a20c717003cae4b3f8c5bb3245a7003cae4b3fa92626ecf57003f2e1b3fa923166d5a7f2b92cfea48c5bb568cb8003cae4b3fb6e8d8c5bb7003cae4b7da12096ed5a7003cae4b3fbc2a4819bb7003cae4b3fa9209781bb7003cae4b3f8c5c65685a700392cfea4825bb3240d7f2b92cfea4825bb568e48003cae4b3fa919b568967
  | 7, 9, 0 => 0x3cae4b3fa923d6ed5a7003caeef3fa36096ed5a70033fa92316ed3a0900d7003e3e4b3fa92256ed3a7003cae4a316ec5a138377003cae4b028c5bb568377003cae4b3fa921e6ed5a7003cae4aa48c5bb324377f2b92cfea48c5bb568c58003cacfea98c5bb568207003cae2b3fa92316ed5a7f2b92df73fa920566d5a8003cae4b35a92316ed5a7003cae633fa92316ed5a7003b3cfea4825bb5680d7003cae4aa48c5c6568377
  | 7, 9, 1 => 0x3caf0b28a92316ed5a7003cae1b3fa920966d5a7003cae4b3fa92356ed5a7003cae4b3fa7e3166d5a7003cae4b3fa92316755a7003cae4b63a92316353a7003cae4b3fa6a316ed157003cacfea497e316ed3a7f2b92cfea48c59b568c98003cae4b3fa92316b9157003cacfea4825bb4e9157003ede4aa48c5bb5683b7003cae4b3fa92316ed557003cae4b3fb8aa4825bb7f2b92d72a48c5bb568c9800392cff2fa923166cc97
  | 7, 9, 2 => 0x3cae4b3fa92096ed107f2b92cfea48c5bb544c9800392de33fa923166d5a7f2b92cff13a92096ed5a8003cae4b3fa92317115a700392cfea48c5bb5682b7003cacfea4946316ec247f2b92cff28a923d6ed5a8003cae4b3fa92316ed147003cae4b3fa92096ed4d7003cacfea46ed3a1e0247003cae4b3fb4aa48c5bb7f2b92e1b3fbfaa48c55a8003dce4b3fbc2a48c59b700392cfea48c59b56804700360cfea48c5bb568247
  | 7, 9, 3 => 0xf2b92a92317f9bb5686f8003cae4b3fa92196ed5a7003cce4b3fa92316ed5a7003cacfea48c60966d157003caebf3fa92096ed5a7003cae4b3fa923167d5a7003cae4b3fa92096ed717f2b92cfea4916096ed5a8003cacfea4825bb568247003cae4b3ba92316ed5a7f2b92cfea48c5bb568c68003cae4b3fa92317cced7003cae4b3fb6e316ecfc7003cacfea48c5bb5a8247003cae4b3fa91bb568847003cae4b3fa92316ed097
  | 7, 9, 4 => 0xf2b92cfea48c5bb568188003d6e4b3fa92316ed3a7003cae4b3fa92568c5bb7003cae4b3fa6a3166d5a7003cae4b3fa9242568957003cae4b3fa915a2a0967003cae4b3fa92316c55a7f2b97cfea499a316ed5a8f2b92cfeb5a92096ed5a8f2b92cfea48c5bb568688003cae4b3fb3ea48c59b7003cacfea48c5ea6ec247003ca8c5bb5685a0dc247003cae4b3fa91bb5687f700392cff0ebc2a48c5bb7f2b91df73fa92316ed5a8
  | 7, 9, 5 => 0x3d7e4aa48c5bb4e8377003cacfea4825f86ed157f2b7dcfea4825bb569158003cae4b3f8c53a2845a7003d7e4b3f8c5bb4e85a7f2bb7e4b3fbfaa48c55a8003dbe4b3fa923166d5a7003d9e4b3fa923166d5a7003cae4b3fa9231779bb7003cacfea48c5bb35c247003caf0f28a92316ed5a7003dce4b3fa919b568787f2b92cfea4825c76ed5a8003cacfea4a02316ed5a7f2b3fa92316ed1535cbd8003cae4b3f8c5c96ed5a7
  | 7, 9, 6 => 0x392cfea48c55a2840d7003cae4b3fa92316ed3a7f2b92cfea49f1bb568c98003cae4b3fa925b6ed3a7003cae4b3fa92316995a700392cfe316ed3a1680d7003cae4b3fb86a4825bb7003cae4b3fa92316ed1f7003cacfea48c59b5c4247003cae4b3fc0a316ed157003cae4b3fbc2a4885bb7003cadc73fa92316ed5a7003cae4b3fbc2a48c4a17003cae4aa48c53a284377003cae4b3fa9221568a17003cae4b3fa9231719157
  | 7, 9, 7 => 0x3cae4b3fc37028c5bb7003cae4b3fa92316ecc57003cae4b3f8c5bb1684c7003cacfea4825bb454a17003cae4b57a92316ed027003cacfea48c6096ed107003cae4b3fa92096ecc37003cae4b3fa92316ec6c7003cae4b3fa920a6ed5a700392cfef0a92316ec0d700392a92316ed3a0dc0d700392cfea4885bb5680d7003cae4b3fa92786ed5a7003cae4b3fa92316895a7003cae4b3fb9ea48c4a17003cae4b3fa92316eccb7
  | 7, 9, 8 => 0x3cadff3fbc2a48c5bb7003cae4b3fa915a284787003cae4b3fa92176ed5a700392d82a48c5bb568377003cae4b3fa9231568a57003cae4b3f946316ec5a7003cae4b3fa92316ed45700392cfee7a92316ec0d7003cae4b5ca92316ecc97003cae4b3f6ed3a1e05a7f2b3fa92608c5bb568788003cae4b3aa92316ed5a7003cae4b3fa92316ed507003c5e4b3fa92316ed5a700392d833f8c5bb5685a7003cae4b3fa92316ed057
  | 7, 9, 9 => 0x3cae4b3fbc2a46ec717003cae4b3f825bb5685a7003cae4b3fa9231568537f2b92cfea48c5bb454138003cae4b3f8c59b1684e7003cae4b3fa9231695157f2b92d8f3fbc2a4825bb8003cae4b3fc0a3166d5a7003cae4b3fbc2a46ec787003cae4aa46ed3a1e0377003cae4b3fa9231594a17f2b92df73fa92096ed3a800392cfea48c5bb4e8c37003cae4b3fa923166cc97003cae4b3fa915a284717003cae4b3facaa48c5bb7
  | 7, 9, 10 => 0x3e8e4b3fa52316b95a7003cae4b3fbc2a48c5aa7003cae4b3fbcaa48c5bb7003cae4aa48c5bb5682c7003cacfe316ed15168247f2b92cfea48c5bb568178003cae4b3fa92316ed567f2b92df73fa92316ed308003cae8f3fa9231454a17003cadbb3fa92096ed157f2b92cfef0a92316ec6f8f2b92cfea48c5bb568d18003cae4b36a92316ed5a7003cae4b3fae6316ed5a7003cae4b3fa92316ed347003cae4aa4946316ec377
  | 7, 9, 11 => 0x3cacfedba92316ec247003ede4b2fa9231568a1700392cfea48c5bb5940d7f2b92df73fc223166d5a800392cfea46ed5a1c40d7003caa92316ed150dc247003cae4b3fb9ea46ec78700392cfea46ed5a1e00d7003cae4b3fb5ea48c5bb7003cacfea48c5b2568247003cae4b3fbc2868c5bb7003cae4b3f8c5ea6ec5a7003cae4b3fb62a48c5bb7f2b92cfea496a316ec788f2b92cfea48c5bb454d78003cae4aa4825bb568377
  | 7, 9, 12 => 0xf2b92cfefea9231568a18003cae4b3fa924e8c5bb7f2b92cfea48c5bb4e87d8003cae4b3fa92316b15a7003a3cfea48c5bb4540d700392cfea48c5aa5680d7003cae4b3fa92316ed777003ede4b2fbc2a48c5bb7003cae4aa48c5ea6ec377f2b92cfea48f6096ed5a8003cae4b3fa92316ecc67003caeef3fa361d6ed5a7003d1e4b3fa92316ecc37003cae4b3fa92316ed637f2b92cfea48c5ea6ec8e800392cff2fa920966d5a7
  | 7, 9, 13 => 0x3cae4b3fa91bb594787003cae4b3fbc2a48b1bb7f2b92cfea48c59b568138003cae4b3fbba9f8c5bb7003cae4b3fa923179dbb7003cae4b3fa922c568a17003cae4b3fad6a4825bb7003cae4aa48c5bb35c377003e0e4b3fa92096ed5a7003cae4b3fb12a4825bb7003cae4b3fa92315ec927003cae4b3fa92316ec687003cae4b3f8c5bb568987f2b92cfea4825bb568208f2b92df73fa92316ed398003cae4b3f8c5bb35c5a7
  | 7, 9, 14 => 0xf2b92cfea48c5bb568918f2b3fa92096ed5a454c98f2b92cfea48c5bb568bb8003cadf73fa92096ed157003cacfea4875bb568247003e9e4b3fb86a48c5bb7003cae4b3fa92317c4ed7003cae8f3fa91bb454787003cae4b3fa91aa568787003cacfe3166d5a168247003cae4b3fa92096ed247003cacfea48c5bb4d8247003cae4aa48c5bb568ae7f2b92df73fa92026ed5a8003cacfea4825ee6ed5a7003cae4b3fbfaa48c53a7
  | 7, 9, 15 => 0x3cae4b3fbeea48c55a7003cae4b3fa92316ed687003cacfea46ed5a454837003cae4b3fa9231324a87003cae4b3fb9aa48c5bb7003cae4b42a92316ed5a7003cae4b3fa92156ed5a7003cae4b3fb1aa48c5bb7e4b7dcbea48c5bb66d5a8003cae4b3fa92056ed3a7003cae4b3ea92316ed5a7003ede4b2fa91bb568787003cae4b5ccff098c55a700392cfea48b1bb5680d7003cae4b3fc22316195a7003caa923166d5a0dc247
  | 7, 10, 0 => 0x3cae4b3fa92616ecf37003cae4b6ea91fe6ed3a7003e3e4b3fa6a256ed5a7f2b92cff2fbc2a4825bb8003cacfea4896096ed157f2b92cfea48c5bb568d48003cae4b3fa923176dbb7003cadab3fa92096ed157003cae4b3fa92316ed3e7003e8e4b3fa52316ecc97003d7e4b3fa923166d3a700392d833fa92316ed157003cae4b3fa927c6ecc97003cae4b3fa922b6ed5a7
  | 8, 0, 0 => 0x3cae4b3fa9231825bb4ea000f2b92cff2f8c5bb5685a8003cae4b3fa92316ed94326000f2b92cfea4926316ed5a8003cae4b1ea92316ed5a0de000f97cae4b3fa92316ed5a800000f2b92cfea48c5bb2f5c00f2b3fa92316ed71568248003cae4b57cfea48c5f46ee000fb7cae4b3fbc2a48c5bb800000f2b92cfea4825bb455c00fb7cae4b3fa9231568a18003cae4b3fc7a316ed5a16a000f2b92cfea48c59b569028003cae4b3fb6ea48c5bb456000f2b92cfea49b2316ed5a8
  | 8, 0, 1 => 0xf2baccfea48c594569c00f2b92d1f3fa9231568a18003cae4b3fc26a48c59b56a000f8fcacfea48c5bb568248003cae4b3f8c5f46ed5a16a000f2b92df73fa92056ed5a8f2b92df775cfea48c5bb56a400f2ba4e4b3fa92316ed5a8003cae4b3fbc2a4a52316ee000f2b3fa92316ed5a0901d8003cae4b2fa92316ed5a0de000f2b92cfea4a5231568a18003cae4b63cfea48c5bb456000fb792cfea48c5bb5680d800000fcb86cfea48c5bb569c00f2b92cfea48c5bb568b58
  | 8, 0, 2 => 0x3daf2b92cfea48c5bb56a000f2b92cfea48c5bb6013a8f73cae4b3fa92316ed5a326400003cae4b3fa927d6015a700000f2b86cfea4825bb569c00f2b92cfea48c5bb5690c8003cae4b3f8c5bb5685a13a3cae4b7dcfea48c5bb66d5a900000f2b92cfe9f8c5bb569c00f2b92cfea48c5bb568c98003edf2b92cfea46ed5a1e2000f2b92aaaa48c5bb56837800000f2b92cfea48259b569c00e4b3fa92948c5bb5680d8003cae4aa48c5f46ed5a0de000f2b92cfea48c5bb4545a8
  | 8, 0, 3 => 0xf2b92df73fa9231825bb56a400fcbcae4b3fa9231568a18003cae4b3fa92317d1bb3b6000f2b57cfea48c5bb56824800000f2b3fa9231825bb455fcae4b3fa92848c5bb568a19003cacfea48c5bb56824072000f2b92cfea48c5bb5d55a8f2b92cff28a92316ed5a326400f2b92cfe316ed5a1e05a8003caefb92cfea48c5bb56a000f2b92cfea4a51bb568788003cae4b63cfea48c59b56a000f2b92cfea48c5bb454f38f2b92cfea48c5bb568f5392400f2bc6e4b3fa92316ed5a8
  | 8, 0, 4 => 0x3cad133fa92316ed5a092000f2b92cfea4a12316ed3a8003cae4b3fa92316ed5a3e2000003cae4b3fa6a316ed5a7003cae4b3fa92316ed8656a000f2b92cfea48c5bb5689b8003cae4b3fc6aa48c5bb56a000f37cae4aa48c5bb56837800000f2b92cfea48c5ae569c00f2b92cfea4a36316ed5a800000f2b92cfecfa92316edc00fcbcae4b3fbc2a48c5bb8003cae4b3fa923166d5a16a000e4b3fa92316ed5a034088003cae4aa48c5bb568780de000f2bbbe4b3fa92316ed308
  | 8, 0, 5 => 0x3cae4b3fa92316ed5a3ee000f2b92cfea48c5bb6455a8003cacfea48c5bb568f5092000e4b86cfea48c5bb5680d8003cae4b3fa92316ed7c56a000f2b92cff2fa92316ed158003d7f2b92cfea4825bb56a000f2b92a92316ed5a0dc2f8003caeef92cfea48c5bb56a000f2bc4e4b3fa92316ed5a8003cae4b3fa926e8c5bb56a000f2bb3e4b3fa92316ecc98003f2e4b3fa92316ed5a036000f2b92e1b3fbc2a48c5bb8003cae4b3fc7aa48c5bb456000f2b92e1b3fa9231568a18
  | 8, 0, 6 => 0x3cae4b3fa92315ed5a286000f2b92cfea48c5bb6355a8003e3f2b92a92316ed5a0de000f2b92d4f3fa92316ed158f2b92cfea49f6316ed5a326400f2b92cfea48c55a4e8a18003cae4b3fa92096ed5a036000f5f92cfea48c5bb5693a8003cae4b3fa92798c5bb56a000f2b92cfea48c5f46ed158003f2f2b92cfea46ed5a1e2000f8fcae4b3f8c5bb5685a800000f2b3fa92316ed71091c00f2b92cfea48c5fe6ed3a8003cae4b8fcfea48c5bb56a000f2b92cfed3a928d8c5bb8
  | 8, 0, 7 => 0xf2b92cfea48c5c6569c00f2b92cff2fa923166d5a8003cae4b3fb9ea48c5bb4ea000e4b3fa92316ed5a4e80d8003cae6b92cfea48c55a286000f2bc3cfea48c5bb568248003caeb392cfea4865bb56a000f2b92cfea48c6056ed5a8003cacfea48c5bb568ed0923caecf92cfea48c5bb568139003cacfea48c5c76ed5a092000f2b92cfea48c5bb6d95a8003cae4b86cfea46ed5a1e2000f2b92cff1ea923166d5a8003cae4b3fa92316ed5a3f2000f2b92cfef0a92316ed3a8
  | 8, 0, 8 => 0x3f2f2b92cfea48b1bb56a000f2b92cfea48c5f466d5a8003cae4b57cfe316ed5a16a000f73cae4b3fa92316ecc98003cae4b3fa92316ed151e2000f2ba6e4b3fa92316ed5a8f2b92cfea48c5bb66d5a326400f2b95e4aa48c5bb568378003cae4b3fa92316ed3a406000003cae4b3f8c5bb1684e700000f2b92cff028c5bb569c00f2b92cfea48c59b6315a800000f2b92cfea48c5bb325c00f2b3faa6a48c5bb568248003cae4b3fa923d6ed5a092000f2b92cfea4825bb6515a8
  | 8, 0, 9 => 0x3caeb392cfea48c5bb4ea000f2bb9e4b3fa92316ed5a8003cae4b3fa92317e15a286000f5bcae4b3fa92316ed158003cae4b7da92848c5bb56a000f2b3fa92316ed5a454248f2b92cfea48c6096ed5a326400f2b92cfea48c5bb455108003cae4b3fa92316ed5a0fa000f2b92cff28a92316ecc98003cae4b3fa92518c5bb56a000f2b92d5ea48c5bb568378003cacfea48c5bb56837092000f2b92cfea46ed5a4e8788003cae4b6ea92317f9bb56a000f2b92cff1ea91f86ed5a8
  | 8, 0, 10 => 0x3cae4b5dcfea48c5bb56a000f2b92a92316ed5a0dc328003cae4b3fa92316ed5a35e000e4b3fa92317e1bb5680d8003cae8f3fa92316ed5a092000f2bbbcfea4a36316ed5a8003cae4b62cfea48c59b56a000003cacfe316ed5a168247003cae4b3fa92316ed5a20e000f2b92cfea48c59b568788003cae4b3f8c5bb568f516a000fa7cae4b3fbc2a48c5bb8003cae4b3fa92316ed5a04e000f2b92cfea48c5ea6ed5a8003cae4b3fc6ea48c5bb56a000f2b92cfef0a92317e1bb8
  | 8, 0, 11 => 0x3caf0f92cfe316ed5a16a000f4fcae4b3fa92316ed5a8003cacfea48c5bb56824082000f8bcae4b3fa92096ed5a8003cae4b3f8c5bb568ed16a000f2b92cfea48c5bb454fa8003cae4b3fa92316ed5a3e6000f2b92cfef0a92316eca18f2b92cfea48c5bb6015a326400f2b3fa923d8c5bb568248003cae4b3fa92316ed5a08a000003caa92316ed5a0dc247003cae4b3fa92668c5bb56a000fa3cae4b3fa92316ed3a8003e3f2b92cfea48c5bb456000f2b92a92316ed5a3d4378
  | 8, 0, 12 => 0x3cae4b3fa92316ed5a40a000fdbcae4b3fa92316ed5a8003cae4b3fbc2a48c5bb626000f2b92dbb3fa9231568a18003cae8b92cfea48c5bb56a000f2bc3e4aa48c5bb568378003cae4b3fa92316ed3a092000e4b3fa92316ed5a03407800392cfea48c5bb568a1036000f2b92a92316ed5a3b4378003cae4b3fa927d8c5bb326000003cae4b3fa92314e8a17003caecf92cfea4825bb56a000003d7e4b3fa92316ed3a7003cae4b3fa92316eda656a000f2b92cfea47e1bb568788
  | 8, 0, 13 => 0x3cae4b3f8c5bb5691516a000f2b92cfea48c5f06ed5a8003cae4b3fa92316ed8f56a000f2b3fa92316ed5a0901e800000e4b60cfea48c5bb569fe8f2b92df73fa92316ed5a9003cae4b3fa92316ed9b326000e4b6ecfea48c5bb5680d8003cae4b3fa91bb568a11e2000f2b92cfe316ed5a168378003cae8392cfea48c5bb56a3cae4b3fa92848c5bb568c99003cae4b57cfea48c5bb45600000392cfea48c5bb4e80d7003e3f2b92cfea48c59b56a000f2b92dbb3fbc2a48c5bb8
  | 8, 0, 14 => 0x3cae4b3fa9231825bb326000f2b92cfea48c5bb454f58003caeb792cfea48c5bb56a000f2b92df73fa9231568a18003cae4b3fa92318a5bb56a000003cae4b3fa92096ed5a7003cae4b3fa92316ed5a0a2000f2b92dbb3fa91bb568788003cae4b3fb6ea48c5bb56a000f2b92a92316ed5a454378f2b92cfea48c5bb56878036400f2b92cfea48c5bb568098f2b92cfea48c5fe6ed5a326400003cae4b3fa92518c5bb7003cae4b3fc26a48c5bb56a000003cae4b3fa91bb4e8787
  | 8, 0, 15 => 0x3cae4b3fb2aa48c5bb56a000f2bb3cfea48c6096ed5a8003cae4b3fa929d8c5bb56a000f2b99e4b3fa91bb568788003cae8f92a92316ed5a0de3cae4b3fca309a92316ed5a9003caf1f92cfea48c5bb56a000003cae4b3fa92317a9bb700000f2b928c5bb5685a0ddfcae4b3fbc2a48c5bb568c99003dcf2b92cfea4825bb56a000f2b92df73fbc2a48c5bb8003cae4b3fa92316ed5a14a000003cacfea48c5bb454247003cae4b57cfea48c59b56a000f2ba3e4b3f8c5bb5685a8
  | 8, 1, 0 => 0x3cae4b3fbc2a48c6256ee000f2b92cfea48c5bb5685a8003cae4b6dcfea48c5bb56a000f2b92cfea48c625568a18003caf0f92cfea48c5bb456000f2b92cfea48c5bb5680a8003cae4b3fa92316ed153b6000f2b92cfea46ed5a1e06a8003cae4b3fa92318a1bb56a000003cae4b3fa92316ecd77003cae4b3fa92316ed5a4da000f2b92cff28a92096ed5a800392df73fa92316ed5a0363cae4b7dde33fa92316ed5a9003cae4b63cfea48c5bb56a3caeef92cfea4a12316ed5a9
  | 8, 1, 1 => 0x3cae4b3fa92316ed150de000fcbcae4b3fa92316d95a8003cae4b3fc12a48c5bb56a000f2b92cfea48c5bb568f38003e8f2b92cfe948c5bb56a000f2b92cfea48c5bb5690e800392cfea48c6256ed5a036000f2bb2e4b3fa92316ed5a8003f3f2b92cfea48c5bb56a000f2b9be4b3fa92316ed5a8003cae4b7dcfea46ed5a1e2000003cacfea48c59b568247003cae4b3fa923166d5a3d6000f2b92cfef0b3ea48c5bb8003cae4b3fa92316ed80326000f3fcae4b3fa92316ed5a8
  | 8, 1, 2 => 0x3cae4b3fa92317f9bb326000f2ba3e4b3fa92316ed158003f1f2b92cfea48c5bb56a000003cae4b3f8c5bb4545a7003cae4b3fc7aa48c5bb56a000f2b92cfe316ed5a168578fa3cae4b3fa92316ed5a326400fb7cae4b3fa92316ed3a8003cae4b3fa927d825bb56a000f2b92cfea4895bb568788003caf0f92cfea48c59b56a000fcbcae4b3fa92316ed558003cae4b3fa92848c5bb326000f2b92cfea4826086ed5a8003cae4b3fa923166d5a3b63caeb392cfea48c5bb568c99
  | 8, 1, 3 => 0x3cae4b3fa927d6ed8056a000f2b92cfea48c6216ed5a8003cae4b3fa923166d5a4563cae4b3fa92316ed5a324249003cae4b3fbc2a48c5bb326000f2b92cfea48c5bb6315a8003cae4b3fa92096ed9b56a000f2b92cfea48c55a324a18003cae4b3fa92948c5bb4ea000f5fcacfea48c5bb568248003cae4b3fcbea48c5bb56a000003cae4b3fb6ea48c5bb7003caeb33fa92316ed9456a000003cae4aa48c5bb454377003cae4b3fa923166d5a0de000003cae4b3fa92316c95a7
  | 8, 1, 4 => 0x3cae4b3fa9231781bb56a000003cae4b3fa92316ed36700392cfea48c5bb568c9036000fa3cae4b3fa92316b95a8003cacfea48c5bb56824036000f8fcae4b3fa92256ed5a8003cae4b3fa92316ed5a01a000f2b92cfea48c5bb4e8f48003cae4b3fa92316ed5a526000f2b92cfea496a316ed5a8003cae4b53cfea48c5bb56a000f2b92cfeaaa92316ed5a800000f2bbbcfea4825bb569c00f2b92cfea48c5bb568768003cae4b3fa92317d1bb56a000fabcae4b3fa92316ed5a8
  | 8, 1, 5 => 0x3cae4b3fb8aa48c5bb56a000f2b92cfef0a928d8c5bb8003cae4b3fa92316195a286000f2b92cfea48c55a2849b8003cacfea48c5bb6515a092000f2b92cfea4a3631568a18003cae4b3fa92318a9bb56a000f2b92d433fa92316ed5a8fb7cae4b7dcfea48c5bb56a400003cae4aa48c59b568377003cae4b3fa92316ed5a13a000003cae4b3fa921d6ed5a7003cae8f92cfea48c59b56a000f2b92cfea48c5bb4e8ec8003e4f2b92cfea48c5bb56a000003cae4b3f8c59b5685a7
  | 8, 1, 6 => 0x3cae4b2fca2a48c5bb56a000f2bbbe4b3fbc2a48c5bb800392cfea4a36316ed5a036000f2b92cfeaba92316ed5a8003cdf2b92cfea48c5bb56a000f2bbbe4b3fa9231568a18003cef2b92cfe316ed5a16a000f2b92d8b3fa92316ed5a8003f2f2b92cfea48c5bb4ea000f2b92cfea48c5bb568718f2b92d8f3fa9231825bb56a400f2b92cff1da92316ed5a8003cae4b3fa92316ed5a1e2000f2b92cfef0a92316ed868003cae4b3fa92316edae56a000f2b92cfea46ed5a324788
  | 8, 1, 7 => 0x3cae4b3fa92316ed7156a000f5bcae4b3fa92316ed5a8003bbe4b3fa92316ed5a036000f2b92cfea48c5bb568ff8003cae4b3fa92316ed5a0be000f2b9ee4b3fa92316ed5a8003cae4b3fa92316ed5a442000fcbcae4b3aa92316ed5a8003cae4b3faa2a48c5bb56a000f2b92cfea4825bb6015a8003cae4b3fa92316ed5a3c6000f2b92e1b3fa92316ed3a8003caeb392cfea48c5bb326000f2b92cfea48c5bb5694d800392cfea48c5bb6195a0363caeef92cfea48c5bb568249
  | 8, 1, 8 => 0x3cae4b3fa92316ed5a076000f2b92cfef0a92316ecfc8003cae4b3fa92318b1bb56a000f2b92df73fa12316ed5a8003cae4b3fbdea48c5bb56a000f2b92cfef0a92316ed8d8003cae4b3fa9231568fc286000f2b92cfea46ed86568788003e8f2b92cfea48c5bb326000f2b92cfea4922316ed5a8003d7f2b92cfe316ed5a16a000f2b92cfea48c58d568a18003cae4b3fa928d6ed5a1e2000f2b92e373fa92316ed5a8003cae4b3f8c5bb5d95a16a000f2b92cfea48c5f56ed5a8
  | 8, 1, 9 => 0x3cae4b3fa9231719bb56a000003cae4b3fc79f86ed5a700392cfea48c5bb568fc036000f2b92cfea48c5bb568e18003cae4b3f8c5bb5685a036000e4b3fa92316ed8d5680d8003cae4b3fa92316ed5a2e2000003cacfea4982316ed5a7003cae4b3fa9284825bb56a000f2bbbe4b3fa91bb568788003e3f2b92cfea48c5bb56a000f2b92cfea48c5bb455008003cae4b3fa923166d8556a000f2b92a92316ed5a0dc338003d7f2b92a92316ed5a0de000f2b92cff33a92316ed5a8
  | 8, 1, 10 => 0x3caecf3fa92316ed5a09200000392cfea48c5c65680d7003cae4b3fb86a48c5bb56a000003cae4b3fa92316ed497f2b92e1b7dcfea48c5bb56a400f2b92cfea48c5bb5686d800000f2b92cfea496a316edc00f2b92dc33fa92316ed5a800000f2b92cfea48c59b455c00f2b92a92316ed5a0dc0d8003cae4b3fa92316ed5a3ea000f2b92cfea48c5bb324248003cae4b3fa92317cdbb56a000f2b92cfea4825bb5f95a800000f2b92cfea48c4c9285ff2f2b92df73fa92316ed5a9
  | 8, 1, 11 => 0x3cae4aa48c5bb6515a0de000f2b92cfea48c5bb5681c8003e8e4b3fa92948c5bb56a000f2b92cfea48c5bb568c3800000f2b92cfea48c5bb139c00f2b92e073fa92316ed5a800000f2b92df6848c5bb569c00f2b92cfea46ed5a3f078800000f2b92cfea48c5e06edc00f2b92cfe316ed945685a8f2b92cfea49f6316ed5a1e240000392cfea48c5bb3240d7003cae4b3fa92316ed5a392000f2b95e4b3fa92316ed5a8003cae4b3fa91bb6355a1e2000f2b92cfea4825fe6ed5a8
  | 8, 1, 12 => 0x3caf0b92cfea48c5bb56a000f2b92cfea499a31568a18f2b92cfea4a52316ed5a326400f2b92cfea48c5bb568658003cae4b3fa92317e1bb4ea3cae4b7dcfea48c5bb5693a9003cae4b44cfea48c5bb56a000003cae4b3fa91bb32478700000f2b92cfee2a92316edc00f2b92cfea48c5d86ed5a800000f2bbbcfe8d8c5bb569c00f2b92cfea48c5d76ed5a8fb7cae4b3fa92316ed5a326400f2b92d5f3fa92316ed5a8003cae4b3fbc2a4825bb56a000f2b92cfea4996316ed5a8
  | 8, 1, 13 => 0x3eff2b92cfea48c5bb56a3cae4b3fa9231825bb56878900392cfea499a316ed5a036000003cae4b3fa92316ed717f2bc9e4b7dcfea48c5bb56a400003cacfea48c5bb568247003cae4b3fa92316ed5a3d6000f2b92cfea48c5bb568328003d7f2b92cfea48c5bb456000f2b96e4b3f8c5bb5685a800000f2b92cfea48c5bb441c00f2b92cfeada92316ed5a8003caeeb92cfea48c5bb56a000f2b92cff0fa92316ed5a800000f2b92cfea48c5bb535c00f2b92cfef0a92668c5bb8
  | 8, 1, 14 => 0x3cae4b3fa92316ed5a3b6000f2b92cfea48c5c76ed5a8003cae4b3fbc2a48c5bb40a000f2b3fca2a48c5bb568248f2b92cff2fa92848c5bb56a400f2b92cfea48c55a408a18003caeb392cfea4825bb56a000f2b92d473fa92316ed5a8003cae4b3fa92316ed15036000f2b92cfeb5a92316ed5a8003cae4b3fa92778c5bb56a000f2b92cfea48c5e36ed5a8003cae4b3fb12a48c5bb56a000f2b92cfea48c5bb4e8a18003cae4b3fa923166d9356a000f73cacfea48c5bb568248
  | 8, 1, 15 => 0x3cae4b3fa92316ed94456000f2b92cfea48c5bb568638003caecf92a92316ed5a0de000e4b3fa92316ed5a4080d8003f2f2b92cfe9f8c5bb56a000f2b92cfea48c5bb5683b8003cae4b3faa6a48c5bb56a3cae4b3fa92317d1bb5688a9003cae4b6ecfea48c5bb4ea000f5fcae4b3fa923166d5a8fcbcae4b3fa92316ed5a326400f2bb3e4b3f8c5bb5685a8003cae4b3fa92666ed5a1e2000f2bc3e4b3fa92316ed5a8003cae4b8acfea48c5bb56a000f2b92cfea48c5bb569248
  | 8, 2, 0 => 0x3d8f2b92cfea48c5bb56a000003cae4b3fa92316ecc37003cae4b3fa91bb569021e2000003cae4b3fa9209568a17003caeaf92cfea48c59b56a000f2bb4e4b3fa92316ed5a8003cae4b3fa923166d5a036000f2b92cff09bc2a48c5bb8003cae4b3fa92316ed5a0de000f2b92cff09a9231568a1800000f2b92cfea49f19b569c00f2b92cfea4a62316ed5a800000f2b92cfee1a92316edfcae4b86cfea48c5bb568c99003cae4b3faeea48c5bb56a000fa3cae4b3fa92096ed5a8
  | 8, 2, 1 => 0x3cae4b7dcfea48c5bb4ea00000392cfea4825bb5680d7003cae4b63cfea48c55a286000f2b3fa927d8c5bb568248003cae4b3fa923166d9456a000f2b92db33fa92316ed5a800392cfea48c5bb5680d0263cae4b3fa92848c5bb568789003cae4b3fa92316ed5a456000e4b3fc26a48c5bb5680d8003cae4b3fa92317c5bb56a3cae4b7dcfea48c5bb568a19003cae4b3fa92096ed5a092000fb7cae4b3fa92316ecc9800000f2b92cfef0a92096edc00f2b92cfea48c5bb5680f8
  | 8, 2, 2 => 0x3cae4b59cfea48c5bb56a000f2b92cfef0a92316ec5a8f2b92cfea48c5d16ed5a326400e4b63cfea48c5bb5680d8f2b92cfea48c5fe6ed5a1e2400f2b92cfea48c55a2845a800000f2b92a92316ed5a0ddc00f2b92cff09a91bb568788003dcf2b92cfe316ed5a16a000f2bc3e4b28a92316ed5a8003cae8f92cfea48c5bb56a000f2b92cbea48c5fe6ed5a8003cae4b3fa92948c5bb326000003cae4b3f8c5bb5685a7003cae4b63cfef0a92316ee3cae4b3fa92316ed5a4e8c99
  | 8, 2, 3 => 0x3cae4b3fa9231895bb4ea000e4b3fa92316ed5a0340a8003cae4b3fa92316ed5a082000f2b92cff08a923166d5a8003cae4b3fa92316ed5a21a000f57cae4b3fa92316ed5a8003cae4b3fa52317e1bb56a000f2b92cfea48c5d66ed5a8003cacfea48c5bb66d5a092000f2b92cff288c5bb5685a8003caea392cfea48c5bb56a000f2b92e273fa92316ed5a8003cae4b3fa923d8c5bb56a3d1f2b92cfea48c5bb568c9900000e4b3fcbea48c59b569c00f73cae4aa48c5bb568378
  | 8, 2, 4 => 0xf2b92cff2fa92838c5bb56a400f2b92deb3fa92316ed5a8003cae4b3fbc2316ed5a3f2000fcbcae4b3fa92316ecc98003cae4b3fa91bb5687816a000f2b3fa9231825bb56824800000f2b92cfea48c5bb491c00f2b92cfea499e316ed5a8003cae4b3fa92316ed5a546000f2b92cfea48c5bb5683d8003cae4b63cfea46ed5a1e2000003cae4b3fad6a48c5bb7003caecf92cfea48c5bb456000003cae4b3fb12a48c5bb7003cae4b28a92316ed5a0de000e4b3fa92316ed5a1680d8
  | 8, 2, 5 => 0x3cae4b3fa92316edb256a000f2b92cfea4825fc6ed5a8003cae4b3fa92628c5bb456000f2bb3e4b3fa923166d5a8003cae4b3fa92316ed8556a000f2b92cff15a92316ed5a8003cae4b3fa92666ed5a3d6000f2b92cfea48c5bb5681e8003cae4b86cfea48c5bb326000f2b92cff1ebc2a48c5bb8003cae4b3fc7aa48c55a286000f2b92cfea4986096ed5a8003cae4b3f8c5bb5685a15a3cae4b3fa92317e1bb568c99003cae4b3fa9231865bb56a000f3fcae4b3fa91bb568788
  | 8, 2, 6 => 0x3cae4b3fa92317d15a286000f2b92cfea48c5bb56897800000f2b92cfea48c5bb455c00f2b92cfea48c5bb568578003cae4aa49f6316ed5a0de3cae4b3fa92316ed5a324a19003cacfea48c5bb6015a092000f2b92cfea496a317f9bb8003eef2b92cfea48c5bb56a000f2b92d1b3fa92316ed5a8003caea792cfea48c5bb56a000e4b3fc7aa48c5bb5680d8003cae4b3fcbef0a92316ee000f2b92d733fa92316ed5a8003cae4b3f9f6316ed5a16a000f2b92cff2fa9231568a18
  | 8, 2, 7 => 0x3cae4b3fa92316ed8b56a000fb7cae4b3fa92096ed5a8003cae4b3fa92316ed5a402000f2b92cff28a92316ed158f2b92dbb3fa92316ed5a326400e4b3fa92317d1bb5680d8003cae4b3f8c5bb66d5a16a000f2b92cfea48c5bb568ea8003cae4b3fc7aa46ed5a1e2000f2b92cfea48c5bb568ac8003cae4b3fa92316ed3a326000f2b92cfea48c5bb568998003caed792cfea48c5bb56a000e4b3fcbea48c5bb5680d8003dcf2b92cfea48c5bb456000f2b92cfef0a92317d1bb8
  | 8, 2, 8 => 0x3cae4b3fa9231801bb56a000f2b92df73fa52316ed5a8003cae4aa48c5c86ed5a0de000f2b92a92316ed5a0dc308f2b92cfea48c5bb568c92f6400f47cae4b3fa92316ecc98003cae4b3fa92528c5bb56a000003cae4b5ca92316ed5a7003cae4b4acfea48c5bb56a000f2b92cff2fa91bb568788003cae4b3fa92728c5bb56a000f2b92cfea48c5d16ecc9800392cfea48c5bb5680d01a3cae4b3fa92468c5bb568c99003cacfea4a12316ed5a092000f2b92a92316ed9b568378
  | 8, 2, 9 => 0x3cacfea48c5fe6ed5a092000f2b92cfea48c5bb6193a8003cae4b3fa92316ed5a2ce000f2b92cfea4a36316ed3a8003cae4b3fa91bb568781da000f2b92cfea49d6316ed5a8003dcf2b92cfea48c59b56a000f2b92cfe31825bb5685a8003cae4b88cfea48c5bb56a000f2b92cfea4a52096ed5a8003cae4b3fa91f46ed5a1e23cae4b3fa92316ed5a1e0249003cae4b3fbc2a48c5bb1e2000f2b92d8f3fa92316ed0b800000f2b92cfea48c59b569c00f2b92cfea48c55a284788
  | 8, 2, 10 => 0x3cae4b3fa928f8c5bb56a000f2b92cfea48c5bb64d5a8f2bbbe4b6ecfea48c5bb56a400f2b92cfea48c5f86ecc9800000f2b92cfef08c5bb3f1c00f2b3fbc2a48c5bb568248f2b92df73fa92316ed5a326400f3bcae4b3fa92316ed5a8003caeef92cfea48c5bb4ea000f2b92cff28a923166d5a8003e7f2b92cfea48c5bb56a000f2b92cfea48c5bb5e15a800392cfea48c5bb56878036000003cae4b3fa92316ed517f2bc3e4b3fa92848c5bb56a400f2b92a9231825bb568378
  | 8, 2, 11 => 0x3cae4b3fa92316ed8d4ea000f8fcae4b3fbc2a48c5bb8003cae4b3faaea46ed5a1e2000f2b92a92316ed80568378003e3f2b92cfea48c55a286000003cae4b3fa92666ecf57003cae4b3fa926a8c5bb56a000f2b92cfea46ed5a1e0718003f2e4b86cfea48c5bb56a000f2b92cfe316ed805685a8003cae4b3fa927d8c5bb456000f2b92cfea48c5bb4e8fb8003cae4b3fa92316ed5a17a000f2b92cfea49ee316ed5a8003cae4b3fa92316ed8456a000e4b3faa2a48c5bb5680d8
  | 8, 2, 12 => 0xf2b92cfea48c55a2a1c00f2b92cfea48c5bb66d158003e3e4b3fa92316ed5a036000f2b92cfea4825f66ed5a8003cae4b3fa92316ecc9286000f2b92cfea48c5bb568338003cae4b3fa92648c5bb56a3cae4b3fa9231895bb568c99003d7f2b92cfea48c5bb56a3cae4b3fa92848c5bb569159003caeb392cfea48c59456a000fcbcae4b3fa92096ed5a8003cae4b5ecfea48c5bb56a000f2b92cfea48c5bb4e8fc8003cae4b3fa92316ed7656a000f2b92cff09a92316195a8
  | 8, 2, 13 => 0xf2bbbe4b7dcfea48c5bb56a400fb7cae4b3fa92316c95a8003cae4b3fa92316ed5a036000f2b92cfea48c5bb568628003d2f2b92cfea48c5bb56a000f2b92cfea49f63166d5a8003cae4b3fbc2e1a92316ee000e4b3fa9231719bb5680d800000fa392cfe948c5bb569fcae4b3fa92316ed5a324b29003cae4aa48c5bb568370c6000003cae4b3fa927c6ed5a7003cae4b3fa12316ed5a16a000f2b92cfea48c5bb5689a8003cae4b86cfea4825bb56a000f2b92cfea48c6156ed5a8
  | 8, 2, 14 => 0x3cae4b3fa92316ecc92f6000f2b92cfe317f9bb5685a8003e8f2b92cfea48c5bb536000f2b92cfea48c6096ed158003cae4b57cfef0a92316ee000f2b92cfea491a316ecc98003e3f2b92cfea46ed5a1e2000f2b92d5f3fa9231568a18003caeb33fa92316ed5a092000f2b92dbb3fa92316ecc98003caeaf92cfea48c5bb56a000f2b92cfebda92316ed5a8003cae4b81cfef0a92316ee000f43cae4b3fa92316ed5a8003cae4b3fa92316ed5a112000f2b92a92848c5bb568378
  | 8, 2, 15 => 0x3cae4b76cfea48c5bb56a000f2b92cfea46ed5a1e06d8003cae4b3fbc2316ed5a16a000f2b92cfea48c5bb56930800392d5f3fa92316ed5a036000f2b92a92317f9bb568378f2b92cfea48c5bb568c92d6400fa3cacfea48c5bb568248003cae4b54cfea48c5bb56a000f2b92cfea48c5bb568aa8f2b92cff2fa92948c5bb56a400f2b92cfea4825bb5693a8003cae4b3fb12a4a12316ee000f2b92cfea48c5bb6515a8003cae4b3fa92316ed5a342000f8fcae4b3fa92316a95a8
  | 8, 3, 0 => 0x3cae4b3fa92668c5bb4ea000f2b92df73fa92316ecc98003cae4b57cfea46ed5a1e2000f2b92cfef0a92316ecf58003cae4b3fa92316ed80456000003cacfea48c55a284247003cae4b3fa923189dbb56a000f2b92cfea48c55a3d4a18003cae4b3fc3ef0a92316ee000fb7cae4b2fa92316ed5a8f2b92cfea48c5fe6ed5a21a400f2b92cfeada9231568a18003cae4af0a92316ed5a0de000f2b92d5b3fa92316ed5a8003cae4b63cfea48c58d56a000f2b94e4b3fa92316ed5a8
  | 8, 3, 1 => 0xf8f92cfea4895bb569c00f2b96e4b3fa92316ed5a800392cfea48c5bb568f5036000f2b92cfea48c5bb6415a8003cae4b3fa92316ed8a56a000f2b92cfea48c5bb568898003cae4b3fa927d8c58056a000f2b92cfea48ce316ed5a8003cae1b3fa9231825bb56a000f2b92cfe94a36316ed5a8003cae4b3fa92316ed71092000f2b92cff11a92316ed5a8003cae4b3fbd2a48c5bb56a000f2b92cff08a92316ed5a8003cae4b3fa92318259b56a000003cacfef0a92316ec247
  | 8, 3, 2 => 0x3cae4b3fa92316ed3a40a000f2b92cfea4825f86ed5a8003cae4b3fa9231895bb326000f2b92cfed3a92316ed5a8003cae4b3fa92848c5bb456000003cae4b63a92316355a7003cae8b92cfea48c5bb4ea3caf0f92cfea48c5bb568249003caf0f92cfef0a92316ee000f2bc3e4b3fa92216ed5a800000f2b3fa92096ed5a455c00f2b92cfef0a92316eced8003caf0f92cfea48c55a286000f2b92cfea4946317e1bb8003cae4b3fa9231568ed2860000033fa92316ed5a0900d7
  | 8, 3, 3 => 0x3caecf92cfea48c5bb56a000f2bace4aa48c5bb568378003cae4b3fa92316ecc92ca000f8bcae4b3fa92316ed5a8003cae4b3f8c5bb5685a156000f2b92cfea48c59b568a88003cae4b3fa92316ed5a002000f2b92cfea48c6016ed5a8003c3e4b3fa92316ed5a0363cae4b3fa92316ed86568c9900392cfea48c5bb568ed036000f2bace4b3f8c5bb5685a800000f2b3fa91bb56878091fcae4b3fa928d8c5bb568c99003cae4b3fa923166d8056a000f2b92cfea46ed5a3d4788
  | 8, 3, 4 => 0x3cae4b3fa92848c59b56a000f2b92cfea48c55a454a18003caf0f92cfea46ed5a1e2000f2b92cff09a92316ed3a8003cae4b3fa91bb568ed1e2000f2b92cfea48c5bb568278003cae4b3fa92096ed5a286000f2b92cfea48c5ef6ed5a8003e8f2b92cfe316ed5a16a000f2b92cfea48c5fe6ed158003cae4b3fbc2a48c5bb0de3cae4b3fa92316ed9b5680d900000f2b92cfea48c5bb111fcaeef92cfea48c5bb568c99003cae4b3fa9231568a10de000f2b92cfea49f1bb66d5a8
  | 8, 3, 5 => 0xf2b92cfef08c5bb169c00f2ba3e4b3fa9231568a18003cae4b6ecfea4825bb56a3cae4b3fa92316ed5a3f0c9900000f2b92cfea48c5bb4c1c00f2bace4b3fa92316ed24800000f2b92cfe31568a1169fcae4b3fa92316ed8d568c99003cae4b3fa92317c99b56a000f2b92cfea48c5bb324b5800000f2b92cfea4825bb4e9c00f77cae4b3fa92316ed5a800000f2b92cfea48c5bb341c00f2b92cfef0a92316ed15800392cfea48c5bb56837036000fa3cae4aa48c5bb568378
  | 8, 3, 6 => 0xe4b3f8c5bb5685a035c00f2b92a92316ed5a0dc248003cae4b63cfea48c5bb4ea000f2b92cfea48c5fe66d5a800000f2b92bc2a48c5bb0ddc00f2b92a923f8c5bb568378003cae4b3fc8ea48c5bb56a000f2b92cfea46ed5a1e037800000f2b92a9231568a10ddc00f2b92cff2ca92316ed5a8003cae4b4fcfea48c5bb56a000f2b92cfea498a316ed5a8003cae8f92cfef0a92316ee000fd7cae4b3fa92316ed5a8003cae4b3f8c5bb5685a092000e4b3fa92316ed5a4540d8
  | 8, 3, 7 => 0x3caeb392cfea48c5bb456000f2b92cff28a92316ed5a8003cae8f92cfea46ed5a1e2000f2b92cfee2a92948c5bb8003cae4b3fa91fe7e1bb56a000003cae4b3f6ed5a1e05a7003dcf2b92cfea48c5bb56a000f2b92cfea48c5bb4e85a8003cae4b3fbc2a48c59b56a00000392a92316ed5a0dc0d7003e1f2b92cfea48c5bb56a000f2b92cfea46ed5a45478800000f2b92cfea48c5bb569c00f2b92cfea490a316ed5a8003a3e4b3fa92316ed5a036000e4b3fcbea48c5bb66d5a8
  | 8, 3, 8 => 0x3cae4b3fa92316ed5a256000fa3cae4b3fa92316ed158003cae4b3fa92316ed86326000f2b92cfea4a36316ecc98003cae4b3fa923166d7f56a000f2b92d4b3fa92316ed5a8003cae4b63cff09a923156a000f2b92cfea48c5bb5692a8003cacfea48c5bb56824086000003cae4b3fb4ea48c5bb7003edf2b3fa92316ed5a092000f2b92cfea48c5bb56815800000f2b92a91bb568780ddc00f2b92daf3fa92316ed5a8003cae4b7dcfea4825bb56a00000000f2b3fa92096ed156
  | 8, 3, 9 => 0x3cae4b3fa9231568a125e000003cae4b3fa9231454a17003cae7792cfea48c5bb56a000f2bace4b3fa923166d5a8003cae4b3fa92316ed5a1823cae4b7dcfea48c5bb5685a9003cae4b3fc7aa48c5bb4ea000f2b92cfea48c5bb568568003cae4b3fa92317edbb56a000f2b92cfea4896096ed5a8f2b92cfea499a316ed5a326400f2b92dab3fa92096ed5a8003cae4b3fa92316ed5a1f6000f2bbbe4b3fa92316ecc98003cae4b3fa92316ed5a032000f2b3fa92948c5bb568248
  | 8, 3, 10 => 0x3cae4b3fa92638c5bb56a000f2b92cfea4a06316ed5a8003cae4b3fa92316ed8d326000f8fcae2b3fa92316ed5a8003cae4b3fa927d8c5bb56a000f2bb3e4b3fa92316ed2a8f2b92cfea48c5f86ed5a1e2400f8fcae4b35a92316ed5a8003cae4b6ecfea47f9bb56a000f2b92cfea48c55a284998003cae4b3fcbea48c5bb4ea000f2b92cfea48c5bb45424800000f2b92cfefea9231569c00f2b92cfea48c6086ed5a8003cae4b3fa92868c5bb56a3cae4b3fa92848c5bb6515a9
  | 8, 3, 11 => 0x3cae4b3fa92316ed9756a3cae4b3fca2a49f6316ed5a9003cae4b3fa92316ed9856a000fcbcacfea48c5bb568248003cae4b3fa92316ed153ae3cae4b3fa92316ed5a408c99003f0f2b92cfea48c5bb56a000003cae4b3fa92056ed5a7003cae4b75cfea48c5bb56a000f2ba1e4b3fa92316ed5a8003cae4b3fa92317d1bb4ea000f2b92df763a92316ed5a800000e4b3fa92316ed15035c00f2b92cfea48c5bb3f0c98003e8f2b92cfea48c59b56a000f2b92cff028c5bb6355a8
  | 8, 3, 12 => 0xf2b92cff09a92316ed5a326400f2b92d173f8c5bb5685a8fc7cae4b7dcfea48c5bb56a400f2b92cfea48c5c86ed5a8003cae1b3fa92316ed5a092000f2b92cfea48c5bb56830800000f2b92dbaa47f9bb569c00f2b92d0f3fa92316ed5a8003edf2b92cfe316ed5a16a000f2b92cfea48c59b568248003cae4b86cfea48c5bb442000003cae4b3fbc2a48c59b7003cae4b3fa92316ed9b56a000003cae4b3fa91bb454787003cae4b3f8c5ca6ed5a16a000f2b92d1b3fa91bb568788
  | 8, 3, 13 => 0xf2b92cfea466d5a1e1c00f2b92cfea48c5bb4e9108003cae4aa4a52316ed5a0de000f2b92cfea494e316ed5a8003cae4b3fa92316ed5a1ba000f2b92cfea48c6096ed5a8003cae4b3fa52316ed5a16a000003cae4b3fa92316ed2a7003cae4b3fa92096ed5a326000f2b9ce4b3fa92316ed5a8f2b92dbb3fa92316ed5a1e2400f2bbce4b3fa92316ed5a8f2b92df73fcbea48c5bb56a40000392cfea48c59b5680d7003cae4b3fa92316ed3a1e2000fb7cae4aa48c5bb568378
  | 8, 3, 14 => 0x3cae4b7dcbea48c5bb56a000f2b92cff2da92316ed5a800000f2b3fa923d6ed5a091fcae4b3fa92316ed5a3245a9003cae4b3fa92316ed5a006000f2b92cfea46ed78568788003d7f2b92cfea48c55a286000f2b92cfea499a316ecc98003cae4b3fa92316ed5a00a000f2b92cfea48c5e26ed5a8f2b92de73fcbea48c5bb56a400f2b92cfea48c5bb568fe8f2b92d8f3fa92316ed5a326400f2b3fa92316ed5a4e824800000f2b92cfea46ed5a20dc00003cae4b3fc26316195a7
  | 8, 3, 15 => 0x3cae4b3fa9231568a1036000f2bbbe4b3fa92096ed5a8003d7e4b3fa92316ed5a036000f2b92cfea48c5cc6ed5a8f2b9be4b3fa92316ed5a3267cae4b7dcfea48c5bb568789003cae4b3fa92316ed5a2a2000f2b92cfea48c55a2849a8003cae4b3fa923174dbb56a000f2b92cfea48c5bb60d5a8003cae4b3fa92096ed8656a000f2b92cff1aa92096ed5a8003e3f2b92cfea48c5bb4ea000f2b92cfea48c5bb6015a8003cae4b3fa928d825bb56a000f5fcae4b3fbc2a48c5bb8
  | 8, 4, 0 => 0x3cae4b61cfea48c5bb56a000fb7cae4b3fa92316ed158003cae4b3fa92316ed5a22a000f2b92cfea4a12316ed5a8003cae4b86cfe316ed5a16a000f2b92cff1ca92316ed5a8003cae4b3fa92316ed5a0c6000f2fcacfea48c5bb568248003f2f2b92a92316ed5a0de000f2b92cfea48c5bb408c98003cae4b3fbc2bda92316ee000f2b92cfef0a92316ec448003cae4b3fbc2a48c5bb036000f43cae4b3fa9231568a18003cae4b3fa92317cdbb4ea000fcbcae4b3f8c5bb5685a8
  | 8, 4, 1 => 0x3cae4b3fa92948c5bb456000f2b92cfea48c5ea6ed8d8f2b92cff1ea92316ed5a326400f2b92cfea4825bb568fc8003cae4b57cfea48c5bb4ea000f2b92cfea48c5f26ed5a8003cae4b3fa92316ed7e56a000f2b92cfea4996316ed3a8003cae4b3fbc2a48c5bb652000f2b92cfea4825bb6355a8003ecf2b92cfea48c5bb56a000f2b92e1aa48c5bb568378003cacfea48c5f86ed5a092000f2b92cfea48c594568a18003d7f2b92cfea46ed5a1e2000f2b92d973fa92316ed5a8
  | 8, 4, 2 => 0x3cae4aa48c5bb5693a0de3cae4b3fa9231825bb66d5a9003edf2b92cfea48c59b56a000f2b3fa92316ed5a28424800000f2b92cfea4825bb325c00f2baee4b3fa92316ed5a8003cae4b3f8c5bb5693a16a000f2b92cfea48c5bb5f55a8f2b92cff2fa92316ed5a326400f2b92cfea48c5bb5940d8003cae4b3fa92317f9bb56a000f2bbfe4b3fa92316ed5a800392cfea48c5bb6515a036000f2b92cfea46ed5a1e00d8003cae4b3fc26a48c5bb3263cae4b3fca2a4a12316ed5a9
  | 8, 4, 3 => 0x392cfea48ce316ed5a036000f2b92cfea4a523166d5a8003cadbb3fa92316ed5a092000f2b92cfee7a92316ed5a8003edf2b92cfea48c5bb546000f2b92d8f3fa92316ecc9800000f2b3fa92316ed3a091c00f2bbbcfea48c6096ed5a8003cae4b3fa92316ed3a3d6000f2b92a92316ed5a0dc348003cae4b3fa91bb6515a1e23cae4b3fa92317d1bb568c9900000f2bb3cfea4825bb569c00e5392cfea48c5bb5680d8003cae4b3fccaa48c5bb56a000f2b92cfef0a92316ed5a8
  | 8, 4, 4 => 0x3cae4b3fa92316ed6556a3cae4b3fa92316ed5a324789003cae6f92cfea48c5bb326000f2b92cfea4825bb568838003caf0f92cfea48c5bb4ea000f2b92cfea48c5bb4e8ed8003f2f2b92cfea48c5bb456000f2b92cfea48c5bb5fd5a8003cae4b3fbfaa4a123156a000f2b92cfea48c5bb3245a8003cae4b63a92316ed8d56a000f2b92cff17a92316ed5a8003cae4b3fa92316ed5a406000f2b92cff19a92316ed5a8003cae4b3fa92608c5bb56a000f2b92cfea48c61d6ed5a8
  | 8, 4, 5 => 0x3cadf73fa92316ed5a0923cae8f92cfea48c5bb568189003cae4b3fa92316ed3a0de000ecf92cfea48c5bb5680d8003cae4b3fa92316ed5a156000f2b92a92317e1bb568378003caeb392cfea48c5bb56a000f2b92cfe317e1bb5685a8003cae4b3fa9266825bb56a000f2bb3e4b3fbc2a48c5bb8003cae8f3fa92316ed5a456000f2b92cfea48c59b568ec8003cae4b86cfea48c5bb456000003dce4b3fa923166d5a7003caecf92cfea48c55a286000f2baae4b3fa92316ed5a8
  | 8, 4, 6 => 0x3cae4b3fc8ef0a92316ee3e3f2b92cfea48c5bb568c99003cae4aa48c5bb568a10de000f2bb3e4b3fa91bb568788003cae4b3fa92317e9bb56a000f2b92e1b3fa923166d5a8003cae4b3fa92096ed5a40a000f2b92cff1ea92316ecc98003cae4b3fa92316ed3a456000f2b92cfe316ed5a2845a8003cae4b3fa92838c5bb56a000fa3cae4b3fa92316ed5a8003f2f2b86cfea48c5bb56a000f2bbbe4b3fa921d6ed5a8003caeef92cfe8d8c5bb56a000fcbcae4b3fa923166d5a8
  | 8, 4, 7 => 0x3cae4b3fa92316ed5a092000003cae4b3fbc2a48c5bb700000f2b92a92316ed3a0ddc00003cae4b3fa92216ed5a7003cae4b6ecfe316ed5a16a000f2b92cfea48fe316ed5a8003cae4b3fc7a317e1bb56a000003cae4b3fa9231568a17003cae4b3fa92428c55a286000f2ba3e4b3fa92316ed3a8003cacfea48c6256ed5a092000003cae4b3f8c5bb4e85a7f2b92cfea48c5bb568c92e2400f2b92cff2fa92316ecc98f2b92cfea4a1231825bb56a7caf0f92df73fa92316ed5a9
  | 8, 4, 8 => 0x3cae4b3fa92316ed5a2c6000003cae4b3fb9ea48c5bb7003cae4b3fa923166d5a4ea00000392cfea48c5bb5680d7003cae4b78cfea48c5bb56a000f2b92cfea4a46316ed5a8003cae4b3fc1aa48c5bb56a000f2b92cff09a92096ed5a8003cae4b6ea92316ed5a0de000f2b92cfea4a32316ed5a8003dcf2b92cfef0a92316ee000f2b92cfea48c5bb568048003caebf92cfea48c5bb56a000f2b92cfea48c5f46ecc98003dcf2b92cfea48c55a286000f2b92df73fc26316ed5a8
  | 8, 4, 9 => 0x392cff28a92316ed5a036000f2b92cfea48c5bb5680e8003cae4b3fa92317e1bb4563cae4b7dcfea48c5bb569159f2b92d5f3fa92316ed5a326400f2b92cfea48c5bb5690b8003e3f2b92cfe9a8c5bb56a000f2b92cfe316ed5a168548f2b92cfea48c5bb568c930e400f2b92cfea48c5bb568eb800392d8f60cfea48c5bb56a3cae4b3fca2a48c5bb568249003cae4b3fca2f0a92316ee000f7392cfea48c5bb5680d8003ede4b3fcbea48c5bb56a000f2b92cff28a9231568a18
  | 8, 4, 10 => 0x3dbf2b92cfea48c5bb56a000003cae8f3fa92316ed157003d9f2b92cfea48c5bb56a000003cae4b3fa92316a95a7003cae4b7dcfe316ed5a16a000f2b92cfe418c5bb5685a8003caf0792cfea48c5bb56a000f73cae4b3fa91bb568788003cae4b67cfea48c5bb56a000f2b92cfea48c55a284958003cae4b3fa92316ed5a1be000003cae4b3fa92316ed657003cae4b3fa92316ecc91e2000003cae4b3fa91bb568717003cae4b63cfea4825bb56a000003cae4b3fa91bb568787
  | 8, 4, 11 => 0x3cae4b3fa92316ed5a3ca000f2b92cfefea92316ed5a8003cacfea48c5bb568c9092000e4b3fa92316ed5a0340c8f2b92cfea48c5bb568f5326400f2b92cfea48c5bb454a18003cae4b3fa92316ed5a3a2000f2b92cff28a91bb56878800000fb792cbea48c5bb569c00f2b9fe4b3fa92316ed5a8003cae4b3fa92316ed5a24a000f2b92cfea48c5e06ed868003cae4b7da92316ed5a0de000f2b92cfea4825bb5685a8003cae4b3fc62a48c5bb56a000f2b92cfea4a26316ed5a8
  | 8, 4, 12 => 0x3cae4b3fa92317f1bb56a3cae4b3fa92316ed5a3b4c99003e3f2b92cfea48c5bb326000f2ba3e4b3fa92156ed5a8003cae4b6ecfea48c5bb456000f2b92cfea4a4a316ed5a8003cae4aa48c6256ed5a0de000f2b92cfea48c5ec6ed5a8f2b92cfeb5a92316ed5a326400003cae4b3fa922c6ed5a7003cae4b3fa92618c5bb56a000f2b92cfef0a927d8c5bb8003cae4b3f8c6256ed5a16a000f2b92cfea4825bb568f38003cae4b3fa927d8c55a286000f2b92cfea48c5f866d5a8
  | 8, 4, 13 => 0x3caeef3fa92316ed5a092000003cae4b3fa923166d3a7003cae4b3fa927d6ed5a1e23cae4b3fa92316ed5a4e8d09f2b92cff2fc26a48c5bb56a400f2b92cff1ea92096ed5a8003cae4b3fbc2a48c5bb66e000f2b3fa92316ed86568248003cacfea4a36316ed5a092000f2b92cfea48c59b568a18003cae4b3fa92316ed5a0aa3cae4b3fa92668c5bb568789003cae4b3fa92317d15a3b6000f2b92cfea48c5bb324b88f2bc3e4b3fa92316ed5a326400e4b3fa927d8c5bb5680d8
  | 8, 4, 14 => 0x3cae4b3fa92316ed5a086000fb7cae4b3fa92316ed5a8003cae4b57cfea48c5bb326000f2b92cfea48c609568a1800000f2b92cfea48c5bb42dc00f2b92cfea48c5bb324c38003caef392cfef0a92316ee000e4b43cfea48c5bb5680d8003cae4b6ecfea48c59b56a000f2b92cfea48c5ca6ed5a8003cae4b3fa92317b9bb56a000f2b92cfea48c5bb568e9800392cfea48c5bb66d5a036000f2b92cff2fa92096ed5a8f2b92cfea48c5bb568c90de400f2b92cfea49f23166d5a8
  | 8, 4, 15 => 0x3cae4b3f8c5bb568c916a000f2b3fa92316ed5a3f024800392cfea48c6096ed5a036000f2b3fa9266982316ed5a8003cacfea48c5bb6355a092000f2b92cff098c5bb6195a8003cae4b3fa91bb66d5a1e2000f2b92cff05a92316ed5a8003cae4b45cfea48c5bb56a000f2b92cff38a92316ed5a8f2b92cfea48c5bb56915326400f2b92cfea4825f46ed5a8003cae4b7dcfea48c5bb4563cae4b3fa9231825bb568249003cae4b3fbc2a48c6096ee000f2b92cff07a92316ed5a8
  | 8, 5, 0 => 0xf2b3fa92316ecc9091c00f2b92cfef0a92316ed808003cae4b3fa92316ecf5326000f2b92cfea48c5bb569558003cae4b3fa92316015a286000f2b92cfea48c6256ed158003e3f2b92cfea49f5bb56a000f2b92d1f3fa92316ed5a8003cae4b3fa92316ed9956a000fd3cae4b3fa92316ed5a8003cae4aa48c5bb568c90de000f2b92d7f3fa92316ed5a8f2ba3e4b3fa92316ed5a326400f2b92d573fa92316ed5a8003cae4b3fcaea48c5bb56a000f2b92cfea4a52316ed5a8
  | 8, 5, 1 => 0x3cae4b3fa36316ed5a16a000f2b92cfea48c5bb568088003cae4b3fad6a48c5bb326000e4b3fa92316ed805680d8003cae4aa48c5bb5d55a0de000f2b92e133fa92316ed5a8003cae4b3fa92316ed5a3b2000f5fcae4b3fa92316ed3a8003cae4b3fa91bb568781ba000f2b92df73fa923166d5a8003d7f2b92cfea48c5a656a000f2b92dd33fa92316ed5a8003cae4b3fa92316ed5a3d2000f2b92cfea4825bb568788003cae4b3fa92878c5bb56a000f2b92cfebaa92316ed5a8
  | 8, 5, 2 => 0x3cae4b3fa91bb6015a1e2000f2b92cfea48c62566d5a8003f2f2b92cfea48c5bb56a000f2bbbe4b3f8c5bb5685a8003cae4b3fbc2a4a12316ee000f2b92a92316ed8656837800000f2b92cfea48c5f43b5c00f2b92cfea48c5bb4e80d8003caf0f92cfea48c5bb326000f2b92cfea4a1231568a18003cae4aa4a36316ed5a0de000f2b92cfea4a0a316ed5a8003cae4b3fa92978c5bb56a000f2b92cfea48c5bb3b4c98003cae4b3f8c5bb6195a16a000f2b92cfea4a7e316ed5a8
  | 8, 5, 3 => 0x3cae4b3fa929a8c5bb56a000f2b92cfea49c2316ed5a8003cae4b3fa92316ecc90de000f2b92cfea48c5fe568a18003cae4b3fcd6a48c5bb56a000f2b92cfea48c5bb6513a8003e3f2b92cfea4825bb56a000f2b92cfea48c5bb4e8d08003cae4b86cfea48c5bb56a000f2b92cfea4731bb568788003cae4b60cfea48c5bb56a000e4b3fa92848c5bb5680d8003caeef92a92316ed5a0de000f2b92cfea48c5f66ed5a800000f2b92cfea48c55a26dfcae4b3fa92668c5bb568659
  | 8, 5, 4 => 0x3cae4b68cfea48c5bb56a000f9bcae4b3fa92316ed5a8003cae4aa48c5bb568fc0de000fafcae4b3fa92316ed5a800392cfea48c5fe6ed5a036000f2b92d5b3fa92316ed3a8003cae4b3fa92316ed15326000f2b92a92316ed8d568378003cae4b3fa92846ed5a1e2000f2b92cfef0a9231568a18003cae4b3f8c5bb568fc16a000f2b92cfe316ed8d5685a8003cacfea48c5bb5682408a000f2b92cfef0a92317f9bb8003cae4b3fc0ea48c5bb56a000f2b3fa92668c5bb568248
  | 8, 5, 5 => 0x3cae4b3fc9aa48c5bb56a000f2b92d5f3fa92096ed5a800000f2b92cd6a48c5bb569c00f2bb7e4b3fa92316ed5a8003cae4b57a92316ed5a40a000f2b3fa92316ed5a408248003cae4b3fa92316ed5a39e000f2b92cfea48c5bb56834800000f2b92cfea48c5b6569fcae4b3fc7aa48c5bb568789003cae8f92cfea48c5bb326000e4b3fbc2a48c5bb5680d8003cae4b3fa92316ed7b56a000003cae4b3f8c5bb3245a7003cae4b3fa92316ed5a4ea000f2b92ddf3fa92316ed5a8
  | 8, 5, 6 => 0x3cae4b3fbc2a46ed5a1e2000f2b92cfea48c59b568c98f2b92df73fa92316ed9456a400f2b92cfea4a36316ed158003caf2792cfea48c5bb56a000f2b92cfea48c5bb569458003d1f2b92cfea48c5bb56a000003cae4b3fa92316ed557f2b92d2b3fa92316ed5a326400003cae4b3fa923d6ed5a7003cae4b3fa9231745bb56a000f2b9ae4b3fa92316ed5a8003cae4b3fa91fe6ed5a1e2000f2b92cfea48c5bb56805800000f2b92a92316ecc90ddc00003cae2b3fa92316ed5a7
  | 8, 5, 7 => 0x3cae4b3fa92316ec5a13a3cae4b3fa92316ed5a454d79003caeef92cfea48c5bb456000f2b92cff02a92316ed5a8003cacff09a92316ed5a092000f53cae4b3fa92316ed5a8003cae4b57cfea499a316ee3cae4b3fa92316ed5a324b39003cae4b3fa92316ed5a0b6000f2b92cfea48c5bb6595a8003caec392cfea48c5bb56a000f7392cfea48c5bb66d5a8003caf0f3fca2a48c5bb56a000f2b92cfea48c5f76ed5a8003cae4b3fa92316ed86456000f2bb1e4b3fa92316ed5a8
  | 8, 5, 8 => 0x3cae4b3fa9277825bb56a000eb392cfea48c5bb5680d8003cae4b3fa92316ed8256a000f2b92d72a48c5bb6195a8003cae4b3fa92317e1bb56a000f2b92cfe668c5bb5685a800000f2b92cfea4865bb569c00f2bb8e4b3fa92316ed5a800000f2b3fa92096ed5a091c00f2bb3e4b3fa92316ed3a8003cae4b3fa92096ed5a3d6000f2bace4b3fbc2a48c5bb8003cbf2b92cfea48c5bb56a000e4b3fa92316ed655680d8003cae4b69cfea48c5bb56a000f2bace4b3fa9231568a18
  | 8, 5, 9 => 0x3caf0392cfea48c5bb56a000003caf0f28a92316ed5a7003cae4b3fa92096ed5a3b6000f2b92d5f3fa92316ed028003cae4b3fa92316ed5a062000f2b92cfea48c5bb454fc8003cad8f3fa92316ed5a092000f2b92a92668c5bb568378003e8f2b92cfef0a92316ee000f2b92cfea48c59b6195a8003cae4b3fa92316ed8d456000f2b92cff27a92316ed5a8003cae4b3fa92316ed5a0fe000fa7cae4b3fa92316ed5a8003e8f2b92cfea48c55a286000f2b92cfea4a363166d5a8
  | 8, 5, 10 => 0x3cae4b3fbc2a48c5bb092000f2b92cfe316ed5a4085a8003cae4b3fa9231568a1092000003cae4b3fbc2a48c4a17003cae4b3fa92316ed5a01e000f7fcae4b3fa92316ed5a8003cae4b3fa92316ed5a2863d7f2b92cfea48c5bb568c99003caeb392cfea46ed5a1e2000f2b3fa92316ed5a168248003e8e4b3fa92316ed5a036000f2b92cff3aa92316ed5a8003caeef92cfea48c59b56a000f2bc3e4b3fa92096ed5a8003cae4b3fa92668c5bb3d6000f2b92cfef0a92317e9bb8
  | 8, 5, 11 => 0x392cfea48c5bb56824036000f2b92cfea48c5bb56829800000e4b3fbc2a48c5bb035fcae4b3fa92316ed5a3240d9003cae4b3fa923166d8d56a000fa3cae4b3fa91bb568788003cae4b3fa927c8c5bb56a00000392cfea48c55a2840d700000f2b92cfea48c5bb4e9c00f2b92e173fa92316ed5a8003cae4b3fa92096ed5a0de000f2b92cfea4a42316ed5a8003cae4b3fa92668c5bb3b6000f2b92a92316ed5a40837800000f2b92cfea48c5a6569c00f2b92cfea48c5fd6ed5a8
  | 8, 5, 12 => 0x3cae4b3fa92316ed5a2be000003cae4b3fa915a284787003cae4b3fca2a48c5bb4ea000f2b92cfea48c5bb568bd800000f2b92cfea48c5bb515c00f2b92cff098c5bb5685a8003cae4b4acfea48c5bb326000003cae4b3aa92316ed5a7003cae4b3fa92468c5bb56a000f2b92cfea4825bb569158003cae4b4ecfea48c5bb56a000f2b92dbb3fa92316ed5a800000f2b92d5ea48c5bb409c00f73cae4b3fa92316ed3a8003cae4b3fa92316ed8956a000f2b92cfea48c59b568fc8
  | 8, 5, 13 => 0x3cae4b3fa92316ecc92ce000f2b92cfea48c5bb6a95a8003cae4b3f8c5bb5685a14a000f2b92cfea48c5bb568548003cae4b3fa92316ed5a00e000f2ba3e4b3fa92096ed5a8003cacff1ea92316ed5a092000f2b92cfea48c5bb408ed800000f2b92cfe096ed5a169c00f2b92c26a48c5bb568378003cae4b3fa91bb56878092000003cae4b3fbc2a46ec787003dcf2b92cfea48c5bb516000003cae4b3fa923166cc97f2b92cfea48c5bb6515a326400f2b99e4b3fa92316ed5a8
  | 8, 5, 14 => 0x3cae4b3fa927a8c5bb56a000f2b92cff2aa92316ed5a8f2b92e1b3fa92848c5bb56a400f2b3fa92317d1bb568248003cae4b63a92316ed5a0de000f2b92df73fa92316ed5a8003cae4b3fa92418c5bb56a000f2b92d8f3f8c5bb5685a8003cacff2fa92316ed5a09200000392cfea48c5bb5940d7003cae4b3fa92668c5bb45600000392cfea46ed5a1e00d7003cae4b3fa9231568a124a000f2b92cfea48c5bb5686a8003cae4b3fa92316ed1535e000003cae4aa4825bb568377
  | 8, 5, 15 => 0xf2b92cfea4855bb569c00f2b92cfecfa92316ed5a8003e3f2b92cfea48c5bb526000f2b92cfea48c6256ed5a8003d7f2b92cfea48c5bb326000f2b3fa9231825bb569158003cae4b6acfea48c5bb56a000f2b92cfea499a3166d5a8003cae4b79cfea48c5bb56a000fdfcae4b3fa92316ed5a8003cae4b3fa927d8c5bb4ea3cae4b7dcff28a92316ed5a9003cae4b3fa92316ed1540a000f2b92a92316ed5a168378003e3e4b3fa9231895bb56a000f2b92cfea46ed5a1e06f8
  | 8, 6, 0 => 0x3cae4b3fc26a48c5bb456000f2b92cfea48c5bb66d3a8003cae4b3fa925c8c5bb56a000f2b92cfea48c5bb3240d8f2bb7e4b3fa92848c5bb56a7caecf92cfea48c5bb568c99003cae4b3fa92317c1bb456000f2b92cfea48c5bb568b28003cae4b3fa92317195a036000f2b92cfea48c5bb568dd8003caf0f92cfea48c5bb4da000f2b3fa92316ed5a1e0248
  | 9, 0, 0 => 0xf2b92cfea48c5f46ed5a8f2b92cff2fa92316ed5a8f2b92cff1ea92316ed5a8f2b92cfea48c5bb5685a8f2b92d8f3fa92316ed5a8003cae4b3fa92096ed5a7f2b92cff09a92316ed5a8f2b92cfea48c5bb569028f2b92cfea499a316ed5a8003cae4b3fa92316ecc97f2b92cfea48c5bb568fc8f2b92cfea48c5bb6355a8f2bbbe4b3fa92316ed5a8f2b92cfea48c5bb6195a8f2b92cfea4a36316ed5a8f2b92cfea48c5bb568c98
  | 9, 0, 1 => 0xf2b92cfea48c5bb5680d8f5fcae4b3fa92316ed5a8003cae4b3fa923166d5a7003cae4b3fa92316ed157003cae4aa48c5bb568377f2ba3e4b3fa92316ed5a8003cae4b3f8c5bb5685a7f2b92cfea48c5bb569158f2b92cfea48c5bb568378f2bc3e4b3fa92316ed5a8f2b92cfea48c5bb568ed8003cacfea48c5bb568247f2b92cfea48c5bb568f58f2b92d5f3fa92316ed5a8f8fcae4b3fa92316ed5a8f2b92cfea48c5bb568788
  | 9, 0, 2 => 0x3cae4b3fbc2a48c5bb7003cae4b3fa9231568a17fa3cae4b3fa92316ed5a8f2bace4b3fa92316ed5a8f2b92cfef0a92316ed5a8f2b92cfea48c5fe6ed5a8f2b92cfea4a12316ed5a8f2b92cfea48c5bb6015a8f2b92cfea48c6096ed5a8f2b92cfea48c5bb66d5a8f2b92cfea49f6316ed5a8f2b92cff28a92316ed5a8f73cae4b3fa92316ed5a8003cae4b3fa92316ed5a7f2bb3e4b3fa92316ed5a8f2b92cfea48c5bb6515a8
  | 9, 0, 3 => 0xf2b92cfea48c6256ed5a8f2b92df73fa92316ed5a8f2b92dbb3fa92316ed5a8003cae4b3fa92316ed3a7f2b92cfea48c5bb568a18f2b92cfea48c5f86ed5a8f2b92cfea48c5bb5693a8f2b92e1b3fa92316ed5a8fcbcae4b3fa92316ed5a8f2b92cfea4a52316ed5a8fb7cae4b3fa92316ed5a8003cae4b3fa91bb56878700392cfea48c5bb5680d7f2b92cfea48c5bb568248
  | 10, 0, 0 => 0x3cae4b3fa92316ed5a7
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3c3c79f0f8679f980000000000001999b2e6732b2b280000000000000333268cc66a6a6a000000000000007870c1e0f30c0c00000000000003ffffe0080781818000000000000001fc0ffc003fc0000000000000000001fffe00001fe000000000000000000000fffffff
  | 0, 1 => 0x1ffc00ffc00000000007f80000000001ffffe0000000000003fc0000000000000ffffffffffffffe00000000000007fffffff000000000000000000003ffff9f0ffffff980000000000001fffc0003ffffc000000000000000ff01f801ffe01fe0000000000000000003feff0fcfc
  | 0, 2 => 0x38c7318c000000000000000000001c60000000000000cd4d400000007ffffc00000000001e618180000000f81e0ffffffc0100f030300000007c0f07c0000000007818180000003e0783e0000000000000000000001f000000000000001e06000000000180601800000000050101
  | 0, 3 => 0x1ff3fcff000000007fd7f7f000000fc1f87c000000003fc3f3f000000000003ff00000001e19e7e60000038e719ce00000000ccacaca0000003fc7f1fc000000019f9b9b8000001c6398c66664d198cd4d4d4000000e31cc6300000001ffffffe000000718e631800000003353535
  | 0, 4 => 0x1ffffffffffffffffffffff800000fffffffffffffffc0000000000007ffffffffffff803ffffffe000003fffffff80000000fffffff000001fffffffc00000007f87e7e000000fffffffe000000000000000000007ff0000000000001ffffe00000000007fe0000000000fff00ff
  | 0, 5 => 0xe07060038ce7000065cc800006500fc7c1c6398c60000d198cd4d4d407e3e0001cc63000068cc000006a1ffffc007ffff80000fff000000c0fc7c6003ff003ffffffffffffff87e3e3001ff8000000307800000303f00f80003c1f0001f8020000006007ffc00001ff800003ff0000000
  | 0, 6 => 0xffffe003ffffc0007fff800007f87ffff001ffffe0003fffc00000003ffff800fffff000007fc00001f81ffffc007ffff8000000000000000ffffe000000000007fff800000007e000001ff8000003f00000003fc00ff0000fc3e0000007fc00001f800707000001ff8000f3e100000f3
  | 0, 7 => 0xf007c7ffc00000003800f000060078001f03e0003e01fc00040000c003ffffffffffff0001ffffffffffe1fffffff800000000fffffffff000ffffe003fffffffffffffffffff87ffff001ffffffffc0003ffffc003ffff800ffffffffffffe01e07fe1ffffc007ffff8000fffffffffff
  | 0, 8 => 0xf038f838c0018ffffffffffffffff81c7c1c6000c66664d198cd4d4d7c0e3e0e30006300fe07fe001fe01e071f07180031801900660003500f038f838c0018c00000000000000781c7c00000000006401980000003ff1f1fffffc00000e183c0001819e07fffff801ff800703ff0000c00
  | 0, 9 => 0x707c7000e7333365cce656565000383e380073801980e640032800001c1f1c0039c000000000000000000e0c0000000006603990000000f1f8f838c7318c00c9a330001a9af81c7cfffffffe0064019bfffffffc0e3e0e31cc63003200cc66a6a6be071f3ff801ff80190066000ff00
  | 0, 10 => 0xf03fffffc00ffc00000000000000781fff0000000001fc0ffc0000003c00007ff0000000fe0000001fe00007f83f0001f0000003fe000fc0000383800000ffc03c79f080079f9801c1c000007fe01e00f84003cc00381c1f1ce339c00cd97320019594000e0f8e719ce00660399ccacaca
  | 0, 11 => 0xf03ffe003ff00003f81fffff807ff81fffffe007fffffffffffffffffc0ffffff003ffff01f801ffe01ffe07fffff801ffffffffff00fff03f03fffffc00ffc03f81ffffffffff81fffffe007fe01fc0ffc003fc03c0ffffff003ff00fe07fe0000001e07fffff801ff800003fe000fc00
  | 0, 12 => 0xf1c039fffffffcccc9a007fffffff8e01c006018066664d198cd4d4d7c700e00300c033332680000a0203ff800c0f81e007ffffc0100f0303ffc00607c0f0003c3860000180007ffffffffffffe01fffffc003ffffff0007ffffc0000fff800001ffffe07ffffffffff807f03fffffffff
  | 0, 13 => 0xf0000007c00003fff8000007818007e00000007801fe03f00003c000c0000e0000001ff0f1e00201806061c0e0f8e019ce6666cb9900aca020e07060738ce7333365cc805016507000303806039999b2004028080bc7e3e0e300c63333268cc00a6a03e3f1f0018e631999934660050135
  | 0, 14 => 0xffc03e07c0f07fffffe0080000007fe01f03e0783e000000000000003ff00f81f00000fffff80201e0601ff807c0001e007ffffc0100f0003ffc03e0000007fffffe008060181ffe01f03806039fffff004028080bff00f80000000fffff8020000001ff80000f81e007ffffc0000f0303
  | 0, 15 => 0xffc03fffc0ffffffffe00807ff81ffe01f03fffffffffff00403c0fffff00f81f03c1ffffffffffffffffff807c0f81e0f800003feff0fcfcffc03e07c0f07fffffe3399f9b9bffe01f03e0783ffffff07c3fc3c3fff00f81f03c1ffffff803fffffffff807c0f81e0ffffffc0100f0303
  | 1, 0 => 0xfff8fe3fc0f1ffffffe338079b81ffffff03fffffffffffffc03c0fffc0ff001ffc3e0fffe07fc01e07f9fffffc0f81fffffffffff00f0303ffc03fffffffffffffe00fffffffffe01ffc1f87c1fffff007fc3f3f3ff00f8ff1fc7ffffff80267e6e6fff807fffffe0ffffffc010ff0f0f
  | 1, 1 => 0xf1f8f838c7318c0cc82330189a8278fc7c1c6398c60604d1980c410d7c70300e31cc630302080c66a6a6be38180718e600199934663353535f1c0c038c730003c3860f079860678e0601c639800060410180c41013ffffffff03ffffffffffe01ffe061fff83f001ff07f80fffe00ffc03
  | 1, 2 => 0xfc000003ff0003c0060007980060003e0fc1f800000000ffbfc3f3f0001f07e0fc0000000003c1e018181c0e0f8e719ce06660b990c2ca080e0707c738ce7030365cc8610465070383e39c6000181820603082023ff03f8ff1fc1ffffff80e07e0e0fe381f0718e601999934060350505
  | 1, 3 => 0xffc7c7fffff0003c3800007986007fe3e3fffff8001e0030003cc0033ff1f1fffffc000000003c1e01819ff8f8fffffe00060608180c20808ffc7c7fffff000000000000000007fe3e3000000001e1c30780000003c00007ff000000f0e00001e618001f8000007fe000780fc000f300ff
  | 1, 4 => 0xffc7c7fffff003c3c79f0f8679f9ffe3e3fffff8007e7cf1f8fdcf4f7ff1f1fffffc00fffff83e1fe1e1fff8f8fffffe0007ff0fff0f3ff0cffc7c7fffff0003c3ffff879867fffe3e3fffff8001e1c307bfffffffff1f1fffffc000f0e183c1e61819ff8f8fffffe0007870c1e0000000
  | 1, 5 => 0xfffffffffffffc3ff87ff879ff86780000ffe000001ffc00003cffc003fe0e000fffff0ff01fc21e7e619fffffffffffff8787ffff0f30cfff03839ffc00ffc3c3f9f08798679ffe3e3fffffffe1e1c307bfffffffff1f1800003ff0f0e183de19e7e7ff8f8fffffe007ffffffffffffff
  | 1, 6 => 0x1f8c038073180cc01a3319a9a1a80fc1c000398c66660d180cd4c4d4070000001cc003300680066a006a0071f0700e0319818306633435350038c03807018000000331981a1a001c1c000000c66060c180c10c4c7ff1fffffffc1ffffff83e1fe1e1e000ff3f07e00ff878f01f0fc0f0f
  | 1, 7 => 0xf1f8f80000018cccc9a331821898f8fc7c00000001fffffffc0000003c7e3e00000000333268cc0000001e3f1f00000000000000000000000f1c00038c73000ccc9a0019a9a9af81c601c6380c066640198cd4d4d3c0e0e0e300063333260c066a6a63e000007180000199900003353500
  | 1, 8 => 0xf1f8f838c7318cccc800019a9a8078fc7c1c6398c66600d000cd400d7c7e3e0e31cc63000000cc6606869e3f1f0718e631981830603043131f1f8f838c7318c0000000000000078fc7c1c6000006664d198cd4d403c7e3e0001cc00333268cc66a006be3f1f0700e030199934663303434
  | 1, 9 => 0xf1f8f838c7318f33365cce65656578fc7c1c6398c67e7cf1f8fdcf4f7c7e3e0e31cc63fffff8ce67e6e6fe3f1f0718e63199ff37ff335ff35f1f8f838c7318ccccffff99a9afff8fc7c1c6398c66664d19bfffffffc7e3e0e31cc63333268cc66a6a6be3f1f0718e631999934660000000
  | 1, 10 => 0xf1f8f9fffffffcccc9a337fffffff8fc7cfffffffe000000000000003c7e3e71ce339c333268cd9959595e3f1f3ffffe31999934663f73d3df1f8f83fc7f1fcccc9a3319f9b9bf8fc7cffe39ffe6664d198cd7fcd7c7e3e0e3fffff333268cc66a6bffe3f1f0718e631fffffffffffffff
  | 1, 11 => 0xf1ffffffc7318cccf9a3f19a9e9af8fc7f1fe398fe67fcd19ccd4dcd7fffff8e3fffff3333fffe66a6bfffc0e0c71f19ce1999cb9933535cafffffe38fff18cccc9e3f19a9a9efffc7f1c63f8fe6667f19ccd4d4dfc7fff8e31cfff33326ffe66a6a6be3f1f3ffffffffffffffffffffff
  | 1, 12 => 0xfffffffffff18cfcf9e3f1fb9e9e871f9fe39c60c67878e1e0f18e4e7ffe3f8ff1fc7fffffffffffffffffff1fc7f8fe3ffffffc6733f37370e38c63f07c1f3333643399d1b1b7ffc7f1fe3f8c67e7cf198cdcd4d7c7ffffff1cfff33fe6ffe66bfe6a038e0f8e0e7ce19e63799335ca35
  | 1, 13 => 0xe00060700ce7333365c0e056161000383e3800739819b0e670232b08000000000039cc0c18703811858400000000001ce0000000000000000000000000000303061c08000000000000000000018180000302308000000000000000c0018001810018400000000001c000000380c00c0c0
  | 1, 14 => 0xf1c739c0f83e0cccc9bcc662e4e4800383e39c073801980e673032b20001c0700e0380000007319819190000e0380701c00000000000000000007000000000000001cc0000000000000e000000000000003303200000000000e0000000000019800191e38180718e7ce61e1c787c39c6c6
  | 1, 15 => 0xe0701c038ce0330065cc6656465070000001c673999832e0732b0b2bf8e3e0e3e3063cc3390cd9946b941c000000718006600c800cca00ca0e00000038c00000000000000000070000000000019803200000000000000000000000cc0000019940000000e0380701ce6060c399cc8caca
  | 2, 0 => 0x1c700000333361c0e65650000000000000739999b0e070230b080000000000000cccd8702000000003f1f38e0e631e6663466ccaca35000707c7000e7333301cce656500000000e38000019998000332b28000000071c000000000000000000000000000000000666600000000000
  | 2, 1 => 0xe0001c738ce7333365c0e656565070000e39c6001999b200332b2b28001c071ce039ccccd87339959594000e038e701c066660398ccacac8000001c7000e7333361c0e656561000000e38007399998000332b28000000071c0039cc0c1870381185840000038e001ce000000000000000
  | 2, 2 => 0xe070600000003fffffff800000007038300000001999b2e6732b2b28381c180000000cccd973200000001c0e0c00000006666000000000000e070600000003300640000000000703830000000000000e600000000381c180000000c0c1870200000001c0e0c0000000000000000000000
  | 2, 3 => 0xe07060000000333365cce04006107038300000701999b2e670030300381c18e31cc63cccd973266a6a6a1c0e0f8e718006666cb990c208080e07060700c07333365cc8050101070383e3800739999b2e640032800381c1800e339ccccd973200001941c0e0c00000007ffffffffffffff
  | 2, 4 => 0xe0707c0380e0000000000000000070383e0000001999b2e673032000381c1800e0000cccd973398001901c0e0c00001ce6666cb99c08c2c20e070600000e7333365cc80000000703830000073981830e070230b08381c18000039c0000000000000001c0e0c00000006666cb99c08c200
  | 2, 5 => 0xe07060038c00333365cc8000000070383001c6001980320033280328381c1800e30000000000000000001c0e0c00000006666cb99cca00000e0707c0380e7333365cce646565070383e01c0701999b2e673032320381c1f00e0380cccd973200000001c0e0f80701c000000398cc0c8c8
  | 2, 6 => 0xe0707c7000e7333365cce656561070383e3800001999b2e6732b2800381c1f1c00000cccd973200000001c0e0f8e0000066660000ccaca000e0707c700000000000000000000070383e01c6701999b2e6732b2328381c1800e339ccccd973399585941c0e0c00718006666cb99cca00ca
  | 2, 7 => 0xe0707c738ce70303040c0610404070383e39c6739999b20040280808381c1f1ce339c00cc073200194001c0e0f8e719ce0000cb9900000ca0e0707c738ce7000000006656565070383e39c6738000000000000000381c1f1ce3000cccd973399595941c0e0f8e701c06666cb99ccacac8
  | 2, 8 => 0xe0707c738ce7000000006606400070383e39c6738000000033000320381c1f1ce339cc0c1870381185841c0e0f8e719ce6060c38100000000e0707c738ce7303000006046100070383e39c6739800300030200308381c1f1ce339c0000070180181801c0e0f8e719ce199934663353535
  | 2, 9 => 0xe0707c738ce7330065cc6656465070383e39c673999832e0732b0b28381c1f1ce339ccc01900199401941c0e0f8e719ce6600c80000000000e0707c738ce7330000006650000070383e39c673981830e673232b28381c1f1ce339c0000073198191901c0e0f8e719ce000003980000000
  | 2, 10 => 0xe0707c738ce7333365cce606464070383e39c6739999b2e670230b08381c1f1ce339ccccd973200000001c0e0f8e719ce6666c800ccacaca0e0707c738ce7333301cc6656564070383e39c6739999b0e0732b2b08381c1f1ce339ccccc000199594001c0e0f8e719ce666600000000000
  | 2, 11 => 0xe0707c738ce733f3e7cfe7de767070383e39c6739fffffe6733f2f2c381c1f1ce339cccff97ff995ff941c0e0f8e719ce6666ffffccacaff0e0707c738ce7333365ccfffffff870383e39c6739999b2e6732b2b28381c1f1ce339ccccd973399594001c0e0f8e719ce6666cb99cca00ca
  | 2, 12 => 0xe0707fff8cfff33365cce657fe5070383e39fffff999b2e6732b2bfc381c1f1ce339cffffffffffffffe1c0e0f8e719ce7fffffffccacaca0e0707c738ce73fffe5ccfffffe5070383e39c6739ff9bfe67fff2bfc381c1f1ce339ccccd97ffff5fdfc1c0e0f8e719ce7e7efbf9fcefbfb
  | 2, 13 => 0xe0707fffffffc00000007ffffff870383fffffffe000000000000000381c1fffe339ccccd9733fffff941c0e0f8e7ffce6666cb99fffcaff0e0707ff3fcff333365ccffd7f7f070383e39c67ff999b2e67f3befec381c1ffffff9ccccd97339f79d9c1c0e0f8ff1fcfe666cb99ccfcbcb
  | 2, 14 => 0xfc707c738fe73ff37fcce67e565ff1ffffffc67ff99ff2fff32bff283fffff1cfffffcccdffff99595fe1f8e0f8e7ffce6666ff99ccacaff0fc7c7c73ffe7333367cfe656567070383ffffffffffffffffffffffc381c1ffffffffcccd9733ffffffe1c0e0ffffffffe666cb99ccacaca
  | 2, 15 => 0x380000000f8000000000000000001c000000000000000f800000000000000000000000000001e01e000000000000000000000000f0000f0ffc7c7fffffe733f3e7cfe7de76707e383e39fff399f9b3e673ef2b38381f1ffcff39ccccd973f9f59d9dff8e7f8ff1fcfffffff99ccfcbcb
  | 3, 0 => 0xffffe003fffffc007ffff86007f80000000000001e003c003c3003cc000000000000000000000000000000000000000007800f000000000000000000000003c0000007860000001c00000007f981830f87c23cbcbffe0181f03fe00f0e1fc1e07e1e000700000001f0000003e0f00f0f0
  | 3, 1 => 0xe73c3c61c0f8679e107e3e3001ff801e1e0307bc33cc300000000000000f0f00001e19e600000000000000000000000000000000000000000003c3c00000000000001c00000007c1e003cf83c33c3cc000000000039cf0c1e703e1985e7e00f8fff800007807f01ef0c0cf3
  | 3, 2 => 0x383800000f83c3c79f0f807878001c1c00000739e1e3cf870230b0800e0e7ffffc00f0f1e7c21e6181800707000000007878f3e10000000003838000000000000000000000000000000000739e1e3ce07c33cfcc0000000000000f0f1e001e19e7e600700000001f0787803e0f0cf3f0
  | 3, 3 => 0x383800000fffc3c78008060181801c1c000007fe01e00f84003cc0000e0e000003ff0001e7c200001e600707000001ff80000000f0cf3f300383800000ffc00000000000000001c1c00000001e1e3cf87c33cfcc00e0e00000000f0f1e7c3e19e60000707000000007878f3e1f0c00f3
  | 3, 4 => 0x383800000ffc00000007800078001c1c000007ff81830e070230b0800e0e000003ffc0c18702000000000707000001ffe0600000c08c20000383800000fff00060006040061001c1c000007fe00000e03003030000e0e000003ff303060c0608626200707000001ff87870c1e0f30c0c
  | 3, 5 => 0x383800000fffc3079c0f866179801c1c000007ffe003c003c3003cc00e0e000003fff001e000000000000707000001fff8000000f0c000000383800000fff03061f0f847979001c1c000007fe00000f83c03c3c000e0e000003ff000007c0000000000707000001ff80000000f00f000
  | 3, 6 => 0x383800000fffc3c79f0e046161001c1c000007ffe1e3cf84000000000e0e000003fff0f1e001e19e7e600707000001fff87803e0f0cf3f000383800000fffc3c61c0f8679e1001c1c000007ffe1e00003c33cc0000e0e000003fff0f00000000000000707000001fff800f3e0f0cf0f3
  | 3, 7 => 0x383800000fffffffff0f87f9f9801c1c000007ffe1ffcfffc33ffcc00e0e000003fff0f1ffffe19e7fe00707000001fff878f3e1fffffff00383800000fffc3c79f0f8679f9801c1c000007ffe1e3cf87c33cc0000e0e000003fff0f1e7c3e1801e600707000001fff878f3e1f00f0f0
  | 3, 8 => 0x3839ffffffffc3c79f0fffffff801c1c000007ffffffffffffffffc00e0e000003ffffffffffe19e7e600707000001fffffff3e1ffffff300383800000fffffc7ff0ffff9ff801c1c000007ffe1e3cfffff3fffc00e0e000003fffcfdf7f3f9df7f600707000001fff9f9f7e7f3df7f7
  | 3, 9 => 0xf1f8f838c7318fcfcfbf399a9a9af8fc7c1c6398c7e7e4d19bcf7dcd7c7e3e0e31cc63f333e8cde7a6beffff07c0f81fffffffffe1f0ff3f3fff83e07c0ffffffffe008078181f81fffffe007ffe1ffcfffc33ffcfc0ffffff003fff0fe07ffe19fe001ffffc007fffff878fffff0cf3ff
  | 3, 10 => 0x3f39c0380fffc3c79fcfe67dfd871f83e39c67f9999b2fe7f2bebe8381c1f1ce339ccccd9733f95f5941c0e0f8e719ce6666cb99fcacafa003f01c0380f8000001fc7e07c7c78fc7c1c639ffffffffffffffffffc7e3e0e31cffff3f3efcfe7befefe3f1f0718e7ff999934663353535
  | 3, 11 => 0xe0707c738ce73c0078007860079870383e39c6739999b2e6732b2b28381c1f1ce339c0000000000000001c0e0c00000007e66fb99f0c00f30e0707c738ce73f337dcce65656507038300000001f99bee640000000381c1f1ce339cfccd9733f9d95941c000000718007e00f800fce00fb
  | 3, 12 => 0xe0707c738ce700000000000000007038300000001f9fb2e67c33cc00381c1f1ce339cfcfd973399595941c0e0c00000007e7ecb990000000000001c7000003f3f00007e77d80071c1c001c67fff9e3ef87f3bcfec00e0e000003fffcf1e7c3f9de7e61c0e0f8e719ce7e66fb99fcecafb
  | 3, 13 => 0xe3f3fc738ce73f3f7dfce656565071f9f00000001f9fbefe40000000381c1f1ce339cfcfdf733f9df7f60070738e001fffe7ef3e1fcefbf300383800000ffff3f79f0f8679f9870383e39c6739f9fb2e67f3bef28381c1f1ce339cf0f00001e19e6001c0e0f8e719ce6666cb99ccacaca
  | 3, 14 => 0x3f00000000000000000000000000000000000000000000000000000000000000000001fe000001c7e7f8e719fffe7efbf9fcefbfb0e3f3fc738cfffc3c79f0f8679f9871f9fe39c67ff999b2e6732b2b2838fcff1ce33ff0000000000000001c7e7c00001fffe7efbf9f0cf3f3
  | 3, 15 => 0xfc03ff800f07c0007e00ff87e01800000fc00000000000003fc3f000000007e0000000000000000000000000000000000000000000000000003800003f0f8000001f07f8787e000380e01f870000000e63fc323f3c000f81ffc01f00fe0003fe007f8000000007e00000000000ff000fc
  | 4, 0 => 0x3801f83f0f8000001f07f87e7e000380fc1f870000000e63fc3f3f0000007e0fc00000000001fe1f9f8000003f00000000000000ff0fc00000000003f000000000007f8007e0000000000000000000000000000000e007e0003e0000007c1fe1f9e0000e03f0701c000000398ff0fcc8
  | 4, 1 => 0x3fc03807018000001ff1981a1a001fe0fc1f800000000ff83c0303000ff001f03c1f000007fc01e0606007f83f0001f0000003fe000fc00003fc0003f0f8000001ff000007e001fe00000000000000ffbfc3f3f000ff000000000000007fc0000000007f800000000000000000000000
  | 4, 2 => 0x3fc00000000000001ff7807800001fe00000000000000ffbc0003c000ff0700e0380000007fd9819190007f8380701c0000003fe0000000003fc1c000000000001ff6606400001fe0001c000000000ffb300032000ff000000380000007fd8018180007f80718e631800003fe3353535
  | 4, 3 => 0x3fc0003f0f8000001ff7f8787e001fe0e01f870000000ffbfc323f000ff0000fc000000007fdfe001f8007f80007e000000003fe0000000003fc00000000000001ff7f80000001fe0e01c07c000000ffbf03e3e000ff0000003e0000007fde01e1e0007f8000001f0000003fe0000000
  | 4, 4 => 0x3fc1f83f0f8000001cc6606464001fe0fc1f87c1fffff00403c0c0c00ff07e0fc3e0000000000000000007f83f07e000000003feff0fcfc003fc1f8000f8000001ff7f87e78001fe0fc1c070000000ffbfc3f32000ff07e000000000007fdfe1f800007f83f000000000003fe0000000
  | 4, 5 => 0x3fc1f83f0f8000001ff7f8007e001fe0fc1f87c000000ffbc03c3c000ff07e0fc3e0000007fd9819190007f83f07e1f0000003fe0000000003fc1f83f0f8000000007f87e7e001fe0fc1f87c000000003fc3f00000ff07e0fc3e000000001fe001f8007f83f07e1f0000003e0f00f0f0
  | 4, 6 => 0x3fc1f8ff3f8c00001ff7fafefe801fe0ffffffc000000ffbfcff3f000ff07fffc3ff000007fdfe1fff8007f83f07ffff800003feff0fcff003fc1f83f0f83ffffffffffffff801fe0fc1f87c000000ffbffffffc00ff07e0fc3e0000007fdfe1f9f8007f83f07e1f0000003feff0fc00
  | 4, 7 => 0xffffff83ffffc0007fffff87e7f801ffffc1f87fe00000ffffc3f3f000ff07fffffff000007fdffffffe007f83fffffff800003feff0fcfc003fc1ffff0f8000001ff7fffffe001fe0fc1fffc000000ffbffff3fc00ff07e0fc3ff000007fdff9fffe007f83fe7f9fe000003feffafefe
  | 4, 8 => 0x3fc1f83f0ff000001ff7f87e7e78fffcfc7f9fc66664dffbfd7f7f7c7ffe0e31cc6333326ffc66a6a6be3f1f3f18e63199993466ff5fd35f1f8f838ff318cccc9a337fa9afeffffe3ffffffc01e1c3ffbfcff3f3c0fffffffc3ff00fe07fffe1fff9e07ffc0000000007f03ff0000000
  | 4, 9 => 0xe0707c73fce7333365cce656565070383e39fe738000000000000000381c1800fc000cccd9733fe001f81c0e0f8e719ce6666cb99ccacaca0e07060000000333365cc8000000070383e39c6739999b2e67feb2b2838000000ff000cc019001ff401fc007f83f07e1fe6060c3ffff8fefe
  | 4, 10 => 0xe0707ff38ce7000000000000000070383fc000001999b2e67fc3f000381c1f1ce339ccccd973399595941c0e0c00000006666cb990000000000001ff00000333300007fd7f00071fe0fc1fe7c198032ffbfebf3f8381c1f1cff39ccccd9733ff595fc1c0e0f8e7f9ce00000000ff000fc
  | 4, 11 => 0xe3fc60000000000001ff0000000070383ff9fe739999b2e67febfbf8381c180000000cccd97320000000007f83fe7e1f0666603feffafefc003fc1ff3f0f8000001ff7f87e7e070383ff9c6739999b2e67febfb28381c1ffce339c00000001fe1f8001c0e0ffe719ce6666cb99ccacaca
  | 4, 12 => 0x3f0003c0078007fe007f871fe3ff9fe7f9999b2ffffebfbf838ff1ffcff3fc000007fdfe1f9f81c7f8ffe7f9fe6666cb99ccacaca0e3fc7ff3fcff000000000000000071fe3fc1f87c1999b2ffffc3f3f038ff1f1ce339ccccd97ff99595941c7f8c00000006666cbff0000000
  | 4, 13 => 0x383800000fffc3c79f0f8679f9800000fc000001e1e00003ff3fc000000000000000f0f00001e19e600007f83f07e1f07800f3feffcfcff003fc1f83f0f8000001ff7f87e7e001c1c001f87ffe1e3cf87ff3cffc00e0e000003fff0f1e7c3e19e7e600707000001fff878f3e1ffcf3f3
  | 4, 14 => 0x3ff800000fffc3c79fff8679f9801ffc000007fe00000ff8000000000ffe00000000f0f1e7fe0000000007ff00000000000003fe0000000000001f83f000000000007f87e7e001fe0fc1f87c1e1e00ffbff3fff000ff07e0fc3e0000007fdfe1f9f8007073f0001fff878f3e1ffcfff3
  | 4, 15 => 0xe0707ff38ce73f3f65ccfff7fe5070383e39fe739f99bee67ffb2bfc00ffe7e0fc3fff0f1e7ffff9fffe007ff3f07e1ff800003feff0fcfc003ff9f83f0fffc3c79f0f8679f9801ffcfc1f87fe00000000000000000ffe7e0fc3e0f0f1e7fffe1f9f8007ff3f07e1f0000003feff0fcfc
  | 5, 0 => 0x3fc078007ff8079870000001c6001fe032003ffc032800fff800003ffff0007ffffe000000000000000007f800000fff0000000000000000000000000000000000000000000001fe000000000000038fffffcff3fffcfdf7ffffdfffe1c7ffc00000007e7efbff0000000
  | 5, 1 => 0xfc0000038c003fc07e00665006507e000ffe007fffe03f000003fc003f00000000000ff01f80000000001f80000000000000000000000000000000003f0003fc078007ff807f80000000000001fe03c003ffc03cc00000000fc000ff000001ffe01f800000000000007f800000fff0000
  | 5, 2 => 0xfc000003ff0033006400665006507e000001ff80001fc0ffc003fc003f000000ffc000001f80000001fe1f8000007fe000000000000000000fc00000000003fc07e007ff807987e00000000001fe03f003ffc00003f000000fc000ff01f801fe001f81f800000000007f80fc00f0c00f3
  | 5, 3 => 0xfc000003ff003fc07e00000000007e000001ff801fe000003ffc03f03f000000ffc00ff000001ffe00001f8000007fe007800f000ffc00ff0fc000003ff00330064007fd007f07e000001ff80000000003fc003f03f000000ffc000000000000000001f8000007fe007800f000f0c00f3
  | 5, 4 => 0xfc000003ff003ffffe007ffffff87e000001ff801fffff007ffc0ffc3f000000ffc00ff01f801ffffffe1f8000007fe007f80fc00fff00ff0fc000003ff003fc07e007ff800007e000001ff801fe03f003fc003f03f000000ffc00ff01f801e1801e61f8000007fe007f80fc00cca00ca
  | 5, 5 => 0xfff8f800000003fccfe33000000078fc7c1c6398c7fe64d19bffcd4d7ff1f1fffffc00ff0ff83dffe19ffff8f8fffffe007f870c1efff0c0cffc03e07fff07fffffe00fff81ff87ffff001ffffffe03ffffffc03fc3f0007fffffffff01f801ffffffe1f8000007fe007ffffffffffffff
  | 5, 6 => 0xfff8f9fffffffffccfe337fffffffffc7c1c7ff8c7fffffffffffffffffe3e0e3ffc63ff33f8cdffe6bfffff1f071ffe31ff80fc00fff00fffff8f838fff18cccc9a3319a9a9afffc7c1c7ff8c6000000000000003ffe3e000ffc00ff33f8cdffe01fffff1f0718e631ff99fc663353535
  | 5, 7 => 0xe0707c738ce73ff365cce65656507038300000001ff9b2e6400000000000071c00000ffcc0001fff940000000000000007fe60000fff00000fc701c03ffe03fc07fcc7ffe47f87e000001fff39ff83fe07fff0bfc3f000000ffc00ffc1f801fff85fffff1fc7fffe3ffffffc67fff37ff
  | 5, 8 => 0xe0707c738ce73ff37dccfffe57d800000e3800739ff9bce07fff2bcc0000000000000ffcde703ffe01e61c0e0f8e719ce7fe6cb99fffcaca0e0707c738ce73fc000007ff8000070383e39c6739999b2e6732b2b28381c1f1ce339c0000000000000001c0e0c00000007fe6cb99fff0000
  | 5, 9 => 0xfc70600000003ff37fcc800000007e38300000001fe03f00000000003f1c180000000cccd973200000001f8e0c00000000000000000000000fc001c73ffe73ff37fc0fffe57f87e000e39ff801ff9bf003fff2bfc3f000000ffc00ffcdf801ffe01fe1c0e0f8e7f9ce7fe6cb99fffcafe
  | 5, 10 => 0xfc707c73fce73ff37fccffd657f07e383e01f8701ff9bfe67fc323f03f1c1f1ce339cffcdff33f9d95f61f8e0c00001ce7fe6ff99f0cc2f30fc707c738ce73ff37fcce65656507e383e39c6739fe03f00000000003f1c1f1ce339ccccd973399595941f8e0f8e719ce000000000000000
  | 5, 11 => 0xfc707c738ce73ff37fccfffe56507e383e3800001ff9bfe67fff28003f1c1f00fff80ffcdff33fff91fe1f8e0c007ffce7fe6ff99fffc2ff0fc706003ff003ff37fccfff807f87e383001ff801fe03f003ffc03fc3f1c1800ffc00cccd973200000001f8e0c007fe00000000000000000
  | 5, 12 => 0xfc707c73ffe73fc07e007ff807f87e383e39fff39999b2e67feb2bf83f1c1f1cfff9c00000731fe191f81f8e0f8e7ffce7e66fb99fcecafb0fc707c73ffe73c3079c0f86617987e383e39fff39999b2e6732b2b283f1c1f1cfff9c0000000000000001f8e0f8e7fe007fe6ff99fffcaff
  | 5, 13 => 0xfc707c73ffe73ff37fccfff807f87e383e39fff39ff9bfe6732b2b283f1c1f1cfff9cffcdff3200000001f8e0f8e7ffce7fe6fc00fffcaff0fc707c73ffe73ff365ccfffe56507e383e39fff39ff980003fff28003f1c1f1cfff9cff01ff31fff91fe1f8e0f8e7ffce7fe0ff81fffc2ff
  | 5, 14 => 0x3ffc00007fff98000000000000001fe000003ffc000000000000000000000000000000001ff000007fff07f80ffe0ffff0ff0fc000003ff003fc07e007fff87f87e383ffffffffff9bfe67ffffffc3f1c1f1cfff9cffffffffffffffe1f8e0f8e7ffce7fe6ff99fffcaff
  | 5, 15 => 0x383800000fffffc79f0ffff9f9801c1c000007ffffe3cf87fffcfcc00e0e000003ffff000001ffe000000707000001fff878f3e1f0cf3f300383800000ffc00000000000000001c1c00000001ffe3cf87ffc000000e0e000003fffff1e7c3e19e7e600707000000007ff8f3e10000000
  | 6, 0 => 0xff838003fffffc3c79f0f8679f987fc1c001ffffe0000000000000003fe0e000ffc00fff1ffc3ffe01fe1ff07000001fffff8ffe1f0cf3f30ff83800000003ffc7ff0800000007e000001ff801ffe3f003fffcffc3f000000ffc00ff01f801ffe01fe1f8000007fe007ff8fc00fff00ff
  | 6, 1 => 0xfff3fc73ffffffff7ffcffffdff87ff9fe39ffffe0000000000000003f1c1f1cfff9cfffdff33ffff7fe1f8e0f8e7ffce00000000000000000383800000ffffff79f0ffff9f9870383e39c6739fffb2e67fffef283fe0e000ffffffff1ffc3fffe7fe1ff070007ffffff80fc00fff00ff
  | 6, 2 => 0xfc001f83ff003fc07e007fffe7f87e000001ff801fe03f003ffc03fc00ff07e0fc3e0ff0007fdffff9f8007f83f07e1f0000003feff0fcfc003fc000000003fc001ff7ff8000001fe00000000000000ff80000000000007e000000ff000001ffff80000000000000007f800000fff0000
  | 6, 3 => 0xe0707ff38ce73ff365ccfffff6507ffe0fc1fffc1fe03fffbffff3fc3fff07e0fffe0ff01f801ffe01fe1fff83f07fff0000003feff0fcfc0fffc1f83fff800000000000000007ffe0001ff801fe03fffbffc03fc3fff07e0fc3e0ff01fffdfe1f9f81fff8000000007f80fffe0000000
  | 6, 4 => 0xf00000000000000000000000000007fffcfc1fffffffe3ffffffffffc3f000000ffc00fff1f801fffe7fe00707000001fffff8f3e1ffff3f30fffc7ff3ffff3ff37ffffffff7f87ffe300000001ff9bfffc00000003f1c1ffcfff9cffcdff33ffffdfe1f8e0c00000007fe6ff990000000
  | 6, 5 => 0xf00001ffc000000000000000000078000000000001fffc0003fffcc03c000000000000fffe0001ffe0001e00003f0000007fff0000ff0fc00f0000000000003fff80007867980780000e3800001fffc000332b2803c0000000ffffffffe000000001ffe0000000000007fff00000000000
  | 6, 6 => 0xf00001ffc00003c3c00007fe7f80780000ffe0000199980003febf803c00007ff0000000000001fe1f801e00003ff80000000000000000000f00001ffc00003c3c00007867980780000ffe000019998000332b2803c00007ff0000000fe0000001fe01e00003ff800000000ffff00000ff
  | 6, 7 => 0xf00001ffc00003fff80007ffff80780000ffe00001fffc0003ffc0003c00007ff00000fffe0001fe1f801e00003ff800007fff0000f0cf300f00001ffc00003fff80006656500780000ffe00001fffc00000000003c00007ff00000ff000001ffff801e00003ff800007f800000fff0000
  | 6, 8 => 0xffc7c7fffff003fff860f7ffff867fe01fffe0783ffffff007ffffc0fc0ffffff003fffffe07ffffffe01e00003fffffffffff0000ffffffff00001ffc00003fffffffffffffff80000ffe00001fffff003fffffffc00007ff00000fffff803ffffe07e00003ff800007fff0000fffffff
  | 6, 9 => 0xf00701fff80e03fff81cc7ffffe4780000ffe00739ffff0e07fffff0bc00007ff00000ffff8001fffff85e3f1f3fffffffffff3466ffffffff1f8f9ffc7318ffffffffffffffff8fc7cffe398c7fffcd19bffffcd7c7e3e7ff1cc63333268cc66a6a6be3f1f0718e631ffff34663353535
  | 6, 10 => 0xfe0707fff8ce73fffe5ccfffffe57f0383fffc6739fffc0003ffffc03f81c1fffe339ccccd97339959595fc0e0ffff19ce000000000000000fe0707ffc00003fffe5ccfffff807f0383e39c6739ffff2e6732b2b2bf81c180000000ffff97320000001fc0003fff18007fffc800fffffca
  | 6, 11 => 0xf03839ffc00003ffff9f0fffff80781c1c000007ffffffcf87c33cfcfc0e0e00000000ffffe7c20000001e00003ff800007ffff000ffffff3f00001ffc00003fff80007ffff80780000ffe00001ffffc003ffffc03c0e007ff003e0fffe07c1fffffe1e00003ff800007fff0000ffffff0
  | 6, 12 => 0xf00001ffff0003fff80007fffffe780000ffe00001fffc0003ffffc03f8fcffffe33fffffff7f3ffffff7fc7e7ffff19ff800000000000000f03839ffc00fffffff9f0ffffff9f81c1cffe007fffffc0003ffffc03c0e0e7ff003fff0f1e7c3e19e7e7e07073ff801ff800000000000000
  | 6, 13 => 0xfe3fc600000003fffe5ff8000000781fe0ffff87c1fffc0ffbffffff3c0ff07fffc3e0fffe0001ffffe01e07f83fffe1f0000003feff0fcfcf03fc1ffff0f8000000000000000781fe0ffe00001fffc0ffbffffc03c0ff07e0fc3e0fffe07fdfe1f9f9e07f8000000007fff03fe0000000
  | 6, 14 => 0xffc001ffc00003ffffe007ffff807fe000001ff801fffff003ffc03ffff00000000000fffff8000000001e07ff3fffe1fffffff3ffffffffff03ff9ffff0ffc00000000000000781ffcffe007ffffffcffffffffcfc0ffe00000000ffffe7fe0000001fc7f8fffff9fe7fffcbffffffffe
  | 6, 15 => 0xffc70600000003fffffcc80000007fe01ffffff83ffffff007fffffffff0007ffffc00fffff801fffffffff8003ffffe007ffffc00fff00ffffc001fffff003ffffe0000000007fe000fffff801fffc0003ffffc03ff0007ffffc00ff01f801ffe01ffff8003ffffe00000000000000000
  | 7, 0 => 0xfffffe0000000000000007ffffffffffff00000000000000000000003ffff07fffffe0fffffffdffffffffff073fffffffffffffe1ffffffffff839fffffffc000000000000007ffc1c00000001ffffff840000003ff1c1ffffff9cffffff33fffffffff8e0ffffffce000000000000000
  | 7, 1 => 0xfffffe00000003fff800000000007fffff00000001fe03fff80000003fffff80000000ff01f8000000001fffffc00000007878f3ff0000000fffffe0000000333365ff80000007fffff0000000000000ff80000003fffff80000000f0f1e7c20000001fffffc00000006666cb990000000
  | 7, 2 => 0xfffffe00c0300ffffffff8028080ffffffffe007fffffffffc003fc03fffff800ffffffffffffe00001fffffffc00000007fffffffffffffffffffe00000003fffffff8078181ffffff00000001fffffffc0000003fffff80000000fffff8000000001fffffc00000007fff03fe0000000
  | 7, 3 => 0xffffffc7000003fffffffe6565007fffff001c6001ffffffff328032bffffff00e0380ffffffff9819191fffffc00001ce7fffffffc08c2c2fffffe38c7318ffffffff99a9a9afffffffffff801fffffffc3cc3033fffff81f03c1ffffffffe01e0607fffffc0001e007fffffff00f0003
  | 7, 4 => 0xfffffe00000003fffffff80000007fffff00000001ffffffffc3003cffffff80000000fffffffe0000001fffffc00001f07ffffffff00f0f0ffffffc738ce73fffffffe6565657fffffe39c6739fffffffc0000003ffffff1ce339ccccd97339959595ffffff8e719ce000000000000000
  | 7, 5 => 0xfffffff8000003fffffffff87e007fffff001f8001fffffffffc003f3ffffff1ce33fffffffffff9df7f7fffffc00001fffffffffff0cf3f3fffffe00000ffffffffff80000007fffff000007ffe1e3cf87c33cfcffffff800003ff000000000000001fffffc00000007ffffffff0cf300
  | 7, 6 => 0xfffffe00000003ffffffffff80007fffff00000001fffffffc0000003ffffffe0fc3ffffffffffff9fffffffffffe7f9fe7fffffffffafefefffffff83f0f83fffffffff87e7e7ffffffc1f87c1fffffffc0000003ffffffe0fc3e0000007fdfe1f9f9fffffff07e1f0000000000000000
  | 7, 7 => 0xfffffff83fff83fffffffffffe7fffffff001ffffffffffffffffcffffffff800fffff000000000000001ffffff8e7ffce7ffffffffffcafffffffe003ff003ffffffffff807fffffff001ff801fffffffc0000003fffff800ffc00ff01f801ffe01fffffffc007fe00000000000000000
  | 7, 8 => 0xffffffffff0f83fffffffffffffe7fffffffe007fffffffffffffffcfffffffff003ff000000000000001fffffffff19ce7ffffffffffffcaffffffffc00003ffffffffffff807fffffffe00001fffffffc0000003ffffffff00000fffe0001ffffe01ffffffff80000000000000000000
  | 7, 9 => 0xffffffffffffffffffe008078181fffffffffffffe01fc0ffc003fc03fffffffffffff0001fffe00001fffffffffffffff80000c1e000000cfffffffffffffc00000007fffffffffffffffffffe000000000000003ffffffffffc00fffffffffffffffffffffffffe00000000000000000
  | 7, 10 => 0xffffffffffffff33365cce6565657fffffffffffff999b2e640000003fffffffffffffcccc00019959401fffffffffffffe600c800cca00cafffffffffffffc00001cc66064647fffffffffffff81830e070230b0bfffffffffffff333268cc66a6a6bfffffffffffff87870c1e0f30c0c
  | 7, 11 => 0xfffffffffffffc00000007f8007e7ffffffffffffe000000000000003ffffffffffffffcfdf7f3f9df7f7ffffffffffffff878f3e1f0cf3f3ffffffffffffffc3c79f080000007fffffffffffffe1e00003c33cc03ffffffffffffff001e001e1801e7fffffffffffff800003e0f00f0f0
  | 7, 12 => 0xfffffffffffffffc07e0000000007ffffffffffffffe000003ffc0003ffffffffffffff0f1e7ffff9fffffffffffffffffe666cbffffafefefffffffffffffc00001ff7f87e7e7ffffffffffffe00000ff80000003fffffffffffff00000001fe1f801fffffffffffff800000000000000
  | 7, 13 => 0xffffffffffffffffff9f0ffffff9ffffffffffffffffff2e67fffff2bffffffffffffffffe0001ffffe01fffffffffffffffff00000000000fffffffffffffffc07fff7fffe7fffffffffffffffffe3ff87fffcffffffffffffffffffcdff33fff95fffffffffffffffff80fc00fff00ff
  | 7, 14 => 0xffffffffffffffffffffffffff807fffffffffffffffffffffffc03ffffffffffffffffffffffffe1f9f9ffffffffffffffffffffff0cf3f3fffffffffffffffffffffe6565657ffffffffffffffffffffc0000003ffffffffffffffffff801ffffffffffffffffffffffff03feffffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x141428f02802828000000000000008889266110121200000000000000111228cc2202828000000000000002830c1e0500c0c00000000000000000000000000000000000000000000ac0550001700000000000000000000b95400000b80000000000000000000000000000
  | 0, 1 => 0x49400528000000000051800000000004a94a00000000000028c00000000000005556bbfcaa0b8b800000000000002aab5dfe5505c5c00000000000001555a8fa2a82e2800000000000000aaac0551541700000000000000005500b954aa000b800000000000002aab5dfe5505c5c
  | 0, 2 => 0x18c3318c000000011290908000000c6110840000000089484000000024a4a8000000000014600000000000781e078000000000f030300000003c0f03c0000000007818180000001e0781e0000000003c0c0c0000000f0280a0000000001e06000000000180601800000000050101
  | 0, 3 => 0xdb1bc7b0000000055551510000006c0d83c000000002a82828000000125255ef00000001419474600000186318c60000000088a82820000001bc3f1bc000000011791918000000c6198c622245198cd4d4d4000000630cc630000000044a42420000003186631800000002252121
  | 0, 4 => 0xdbdbf7bd555aeff7ffffff8000006dedfbdeaaad77fbffffffc0000036f6fdef0000000155f4746000001b7b7ef780000000aafa3a3000000dbdbf7bc0000000557d1d18000006dedfbde00000002abe8e8c0000036f4a94a0000000155f46000000012537e5280000000aaf00a3
  | 0, 5 => 0x60b0a00284a50000654480000650068280c6398c60000d08889484d4034140001442100006844000006a091694004810800000e0b000000c04824000240001555aeff2a82e2e0241200012000000003028000003009006800014150001400200000060012140000108000002010000000
  | 0, 6 => 0x6db5a002d5ad40007f55800007f836dad0016ad6a0003faac00003fc1b6d6800b56b50001fd5600001fe0db6b4005ab5a8000a20100000a306db5a002408400007f55800002e0369280016a94a0003f2a800003fc126d0000b42a00000bd5400001f804b2340012b5a8000f2a100000f3
  | 0, 7 => 0x50048524000000003800a000060018001702a00034015000040000c001b6d6b6ffffff0001fd5755f47fe0db6b5b7ed5ad0000feabaafa35c06db5a002d5ad5555ffffaa82e7f836dad0016ad6aaaae8d55541728c1b6d6800b56b50001fd5600001fe0db6b4005ab5a8000feab00000ff
  | 0, 8 => 0x6020a02840010955daeff2a83eae3010501420008422645198440d451808280a100042007602a8000fa00c0414050800210019004400035006020a0284001080080000000108030105010000000006401100005001521b149090000000e183c0001818a01b1e4800108000702150000c00
  | 0, 9 => 0x100d0f45000c6113325cca206524080687a280063001980c44003280040343d1400318008804020010400201a1e080010800660311000480060f0f02845118c00c9a330001a9ab010507dedfbde00640112abede8d808280e30cc630032008844a6a42c04140d2800a500190044000b700
  | 0, 10 => 0x702daf6d400d6802a010080051803816d79200042001fc0d540017001c09295b50014a00fe02a8001fe00805b02d0001a0002b0354000fc0022793a49495ffc03c79f080079f990149524a006b401e00d04003cc00583c3d14a139c00cd97320019594201a1f8e319ce0066031188aca82
  | 0, 11 => 0x702dafb69bfad403f81aad57ae51b816d7b6a006b4abfd7ffd543fd71c0b6bdb50035a55a8bd56aa146b8e05b5eda801ad007f0355000ff00702daf6d400d6803f81aa8007f803816d7b6a006b401fc0d54003fc01c0b6bdb50035a00fe06aa001fe00e05b5eda801ad007f0355000ff00
  | 0, 12 => 0xa14030dbdbf7bc8881000557d1d1d0a018006018066664d19845454568500c00300c032220400000a02033200080d014000504000000300009900040680a000282000000180003b7fffb6b6affe01fffffc003fffddbdbd5b5b55ef00fffbfc001fffee05b5fffb7fff807f0355aafffa3
  | 0, 13 => 0xb9002407c0a02aaaa0000007818045a0080140780b5402800003c000c8900e8050141fa0a140020180606341a1e8e0198e4466831100aca021e0b0e0728ca72222654480501650d00070380603911120004028080b8582c0a300c432232408800a6a0343a0e0018a611911034220050135
  | 0, 14 => 0xbb403e07c0f07eaaa50008078181dda01f03e0783f5552800403c0c0eed00f81f0281aaaa9400201e060176807c0d01e0ad554a00100f0003bb403e0540507eaaa50008060181dda01f0380603955528004028080aed00f81000010aaa9400200000017680680f81e07d554a00000f0303
  | 0, 15 => 0xbb403e4fc0f57eaaa5000807d181dda01f03e4f97f5552800403c0e8eed00f81f03c1ffffffbfeabebebf76807c0f81e0ffffffdff55f5f5fbb403e07c0f07eeeeda3388f8b8bdda01f03e0783f5f5eb07c17c3c3eed00f81f03c1faaa9400201e060776807c0f81e0fd554a00100f0303
  | 1, 0 => 0xfb60be2fc0f17eaaed0228079b81dfedbf03f6fd7f5553faac03c0ffef66d901fb6aaaaaa8bd5401e07f976927c0f81f0fd554a20100f0303bb403edfdbf7feaaa5000d57d1d1dda01f6e0d83e155528006a828282ed00f87f0fc7faaa9400245e464776807d2fa5e0fd554a0010af0303
  | 1, 1 => 0xe1a0e038c621080cc82230189a8260e868184398420604d0980c410d7060300e31cc630302080c46a4a4b830180610c400098914661311414c180c0308620001c1860f038860660c06018431000060410180c41013edb6fdbf03f5faaff46aa01ffe0796db22d501fa2d52ba35400ffc03
  | 1, 2 => 0x8d824092b6a0003c006050798006224360d81b0000aaad77f97c17171121b06c0d80000506183c1e01818381e1f8e6118c06660b190c2ca081e0f0f8638ca50303654c86104650e0302c3184000181820603082023ef03f8df1bc1fabab480e07e0e0fc381e0618c601919124060350505
  | 1, 3 => 0xdd86c5b6b6a0003c3800a07986006ec362db5b50001e1030283cc0033761b16dada8000f0e183c1e61819bb0d8b6d6d400070608180e30808dd86c5b6b6a000282000005180006ec362921200001e1c30781403033641216da4a8000f0e00281e618011fa4a1257fe528780fcaa0f300ff
  | 1, 4 => 0xdd86c5b6b6a00169628f02d1a8286ec362db5b50003e3c71f87cc7073761b16dada8000f0e183c1e61819bb0d8b6d6d40007af0d5e0f35c0cdd86c5b6b6a0003c3ae5f079862e6ec362db5b50001e1c30783cc3033761b16dada8000f0e183c1e61819bb0d8b6d6d40007870c1e0f30c0c
  | 1, 5 => 0xfdafeffff6ad683ff87af879ff867c9252ffe952941ffc05503cffc02b6adab6fdab5a0ff01e961e7e619bfbfbf6d7ff5a8787febf0f30cffdb5d9fb69bfad43c3f95a8798679eec362fffffbde1e1c307abfebebf761b15b5b55ef0f0e183d4b95f5fbb0d8b6d6d4002faf5dfe5f35c5c
  | 1, 6 => 0xc1f0d038873184cc49a3319a9a1ad0f8380c6398c66660d188cd4c4d6074140421cc213300684466a006ac1e1e0708e23198993466334353540b0c0380701804448a331981a1a103818042088c66060c180c10c4c7ff1bfedfdbc1fafaf583e1fe1e1ecd8df762eca0fd2d3ac1f0fc0f0f
  | 1, 7 => 0xe1f0f02845118cccc9a3318a1a9af0f87810020000eeedf7f9541717387c3c08010000333268cc2202829c3e1e04008000111020000000000e1f0f038c7318cccc9a3319a9a9af0d8701c6390c466645198cd4d4d385c2c0e30cc63333260c866a6a63c241407184421199900443353500
  | 1, 8 => 0xe1f0f038c7318cccc902219a9a90f0f8781c6398c66640d088cd484d787c3c0e31cc63333268cc66a6a6bc3e1e0718e631991830603253131e1f0f038c7318c88810001129090f0f8781c6310846664d198cd4d45387c3c0c21cc21333268cc66a286bc3e1e0700e030199934663303434
  | 1, 9 => 0xe1f0f038c7318d99934cc332b4b4f0f8781c6398c66e6cf1f8dd4f4f787c3c0e31cc63333268cc66a6a6bc3e1e0718e63199bb35763357d35e1f0f038c7318ccccbe7719a9abef0f8781c6398c66664d198cd4d4d787c3c0e31cc63333268cc66a6a6bc3e1e0718e631999934663353535
  | 1, 10 => 0xe1f0f0fbdff7bcccc9a335dfdbdbf0f8787deffbde44408002abe8e8f87c3c38c7318c333268cd3352d2dc3e1e175af631999934663b73535e1f0f03bc7f1bcccc9a3319f9b9bf0f8783ce39ad66664d198cd6dcd787c3c0e33dce7333268cc66a6b6fc3e1e0718e631bbbb7dfe7757d7d
  | 1, 11 => 0xf1f4f53cc7318cccf9a3b19a9e9af8f87f1ee398f66774d19ccd4dcd79fefe8e3bdef73333fdde66a6bffce575471d4d6b1999cacd33535cae5f2f038e7318cccc9e3719a9a9ef1f87d1c63b8ee6666d19ccd4d4df87e7e8e31ce7333326cce66a6a6bc3e1e1f7bfef7bbbb7dfefffffff
  | 1, 12 => 0xfdf6f5bef7b18cfcf9e3f1fb9e9e9e3b1ac738c8c67878e1e0f18e4e7efc3f8ff1fc7ffffffbfeefefefff7e1fc7f8fe3fddddb46733f37375ab0ce3f07c1f2666ca3399d1b1b7cf87a1f63d8c67674d198cdcd4d7c7f7fdf71cf7b33fe6eee66bfe6b23babeab0e79c99e63733335ca35
  | 1, 13 => 0x1a090e4708ce7323261c0e056161090687a2842739819b0e470232b08082429042139cc0c18703811858404121482109ce40408201808828202090a0000084303061c0a002020000000208002118180040302308000800000021084c0018101810018400120080101c020204380c00c0c0
  | 1, 14 => 0xa54f31c0f83e0d99935cc662e4e48a0787e29c073089992e673032b20103c0700e0380444497319819190081e0380701c0000002008808080040f010020080111125cc2202424000200e008020088880443303200010080200e0080440091119800191871394e31cdce61e1c787c39c6c6
  | 1, 15 => 0xe0f01c238ce1331165cc6656465070585619c673999832e2732b0b29b88a82a9e30c6cc3391999946b941c040104718426600c888cca00ca0e02008238c21220040004450041070100001000019803222110001202000020842000cc00000199400000c1e1782709ce6262cb99cc8caca
  | 2, 0 => 0x1a0d0fc7108c6333361c8e6565200d0687a2842739999b0e471232b0868343c1000210cccd8722880908031a8ab8e2b294e6663532ccaca35180d0fc7108c633330188e6565000c0202e38842119998044332b28006010171c4210888880001115040030080a0800000666601104404800
  | 2, 1 => 0x1e0f0fc738ce7333365cce6565650f0302e39c6319999b266332b2b28783c3f1ce339ccccd97339959594381e0b8e711c466664b98ccacac81a0d0fc718ce7333361c8e6565610d0687e38c6739999a0c4732b2a0868343f1c6339cc8c987039158584341a1f8e319ce4444820188a8282
  | 2, 2 => 0x1e0f0f04200843777efffaa82e2e0f078782100421999b2e651012120783c3c1080210cccd973288090903c1e1e08401086666831144048001e0f0f042008433226544a2000240f078782100421999b2e651012120783c3c1080210c8c9870280080803c1e1e0840108444482010000000
  | 2, 3 => 0x1e0f0f04284a5333365cce2424650f0787a2140721999b2e671032320783c3c738ce73cccd9732ccad2d23c1e1f0c611086666cb994c248481e0f0f0720c87333365cca2525250f0787a2900631999b2e651032920783c3c10a1294cccd973288091943c1e1e08401086eefdfff5505c5c
  | 2, 4 => 0x1e0f0fc4380e422224100c4040400f0787e2180621999b2e673032120783c3e10e0290cccd973398091903c1e1e8a509ce6666cb99c48caca1e0f0f45284e7333365cce2465650f0787a294273991930e070230b08783c3d14a139c8889040301105043c1e1e8a4018c6666cb99c48ca48
  | 2, 5 => 0x1e0f0f8638ca5333365cce6524650f0787c31c652999132a273280328783c3e18e32948889040311401043c1e1f0c611086666cb99cca48481e0f0fc5384e7333365cce6465650f0787e21c0721999b2e673032320783c3f10e0390cccd973398191903c1e1f88701c86666cb99cc0c8c8
  | 2, 6 => 0x1e0f0fc738ce7333365cce6565650f0787e3984631999b2e6732b2920783c3f1cc2318cccd973399594903c1e1f8e6118c66668311ccaca001e0f0fc7308c622224100c4541000f0787e31c6729999b2e6732b2328783c3f1ce339ccccd973399595943c1e1f0c7194a6666cb99cca48ca
  | 2, 7 => 0x1e0f0fc738ce72323450cc6545450f0787e39c67391112080622a0a08783c3f1ce339c88cd062311595043c1e1f8e719ce4444ca8988a82ca1e0f0fc738ce722224100c4541410f0787e39c67391112080622a0a08783c3f1ce339ccccd973399595943c1e1f8e711cc6666cb99ccacac8
  | 2, 8 => 0x1e0f0fc738ce733334188e6565410f0787e39c673999132a2732a0b28783c3f1ce339cc8c9870391585843c1e1f8e719ce6464c381c8ac2c21e0f0fc738ce732324180e4561410f0787e39c673991130a0722a0b08783c3f1ce339cc8c9870391585843c1e1f8e719ce4ccd966799a9696
  | 2, 9 => 0x1e0f0fc738ce7333365cce6565650f0787e39c673999932e2732b0b28783c3f1ce339ccc89951399505943c1e1f8e719ce6644ca89cca82ca1e0f0fc738ce733224100e6541410f0787e39c6739999b2e6732b2b28783c3f1ce339ccccd973399595943c1e1f8e719ce6666cb99ccacaca
  | 2, 10 => 0x1e0f0fc738ce7333365cce6565650f0787e39c6739999b2e6732b2b28783c3f1ce339ccccd973399595943c1e1f8e719ce6666cb99ccacaca1e0f0fc738ce7333365cce6565650f0787e39c6739999b0e4732b2b08783c3f1ce339ccccd062399595043c1e1f8e719ce66668311ccaca82
  | 2, 11 => 0x1e0f0fc738ce73373e7cfe6d67670f0787e39c6739999b2e6732b2b28783c3f1ce339cccdf97bb995bd943c1e1f8e719ce6666dfbbccacade1e0f0fc738ce7333365cce6565650f0787e39c6739999b2e6732b2b28783c3f1ce339ccccd973399595943c1e1f8e719ce6666cb99ccacaca
  | 2, 12 => 0x1e0f0fcf78cf7b33365cce6575e50f0787e39cef7b999b2e6732b2bac783c3f1ce339cdddfbfffbb5bdbc3c1e1f8e719ce6eefdfffddadede1e0f0fc738ce73777e5eeeed6f650f0787e39c6739bb9b7eef76b2b78783c3f1ce339cdddfbfffbb5bdbc3c1e1f8e719ce6e6edbf9dcadada
  | 2, 13 => 0x1e0f0fdffbfffe2224100d57d1d18f0787effdffff11120806abe8e8c783c3f7febbdecccd9733ddfd7943c1e1faf77fdee666cb99eefcaeb1e0f0fdf3bcff333365ccf7575750f0787e7bcefff999b2e67b3bafac783c3f5eebb9ccccd97339d795943c1e1f8ff1fcfe666cb99ccfcbcb
  | 2, 14 => 0x9f4f1fc7b8fe77bb375cce67e565bf17d7f7bc67bd99ff2f7732bff287b7d7f1cf77bdcccdff7799595fe3dbebf8e7bbdee666ffbbccacaff1e8f4fc73cce7333367cde6565670f0787effdffffbbbf7fffffffffc783c3f7feffffcccd9733ddfd7d63c1e1fbff7fffe666cb99eefebeb
  | 2, 15 => 0x390048090f8000001005005050001c8000000400a0a14f814014140008001200014050500281e01e0000020000012050280050a0f0000f0df8fcff7beee733f3e7cfe7de7674fc7a7ebdf77399f9b3e6f3ef2b397a3f3fdcfb39ccdcf9f3f9f59d9d7e9e7f8ff1fcff776eb99ccfcbcb
  | 3, 0 => 0x6db5a002d5ad7c007f55f86007f8128080004a94be003c283c3003cc09404000254a5a0014001418014604a02000000007800f0a0500005000000000000003c0000007860000011c852484a7f9a1a34f87c23cbca64e4113a26be05a58a7c1e07e1e000720090121f0282853e0f00f0f0
  | 3, 1 => 0x22292a49484f7bc3c61e0f8679e112513024b20295e1e0352bc33cc30808081250014af0f00281e19e60040404092800a550500000a0ca30020202000000003c3c00a02802800013c882404afcbe0a3cf83c33c3cc09646904257bdf0c1e743e1985e6a4a92a4812a52f807f0b4f0c0cf3
  | 3, 2 => 0x22793a48090fc3c3c79f0f807878113c9d20842739e1e3cf874234b4889e4ea4a4aa10f0f1e7c2b46a0a044f27400001087878f3e1500505022793a0000084282851008000000113c9d24a4afffe1e3cf87c33cfcc89c0c125255eff0f1e3c1e19e7e640724092921f5787853e0f0cf3f0
  | 3, 3 => 0x22793a49495ffe8285100d0651d1913c9d24a4afff41e28d06833ce8c89e4e925257ffa0a1e54341947e644f2749292bffd050a201a0ca3a322793a49495ffe8285100d0651d1913c9d24a4afffe1e3cf87c33cfcc89e4e9250035af0f1e7c3e19e6a044f2740012b5af878f3e1f0c50f3
  | 3, 4 => 0x22793a49495fffc287950f8651f9913c9d24a4afffc1c38e078338f8c89e4e925257ffe0e1c703c19c7c644f2749292bfff070a301e0ce3a322793a49495fff8287140f0651f1913c9d24a4afffc1c38e078338f8c89e4e925257ffb0b164c3619676644f2749292bffd2d3ae1fa5cafaf
  | 3, 5 => 0x22793a49495fffc3879d0f8671f9913c9d24a4afffe143ca87c328fcc89e4e925257fff0a1e543e1947e644f2749292bfff850a201f0ca3a322793a49495fffc3c79f0f8679f9913c9d24a4afffe1e3cf87c33cfcc89e4e925257fff0f1e7c3e19e7e644f2749292bfff878a341f0cf3a3
  | 3, 6 => 0x22793a49495fffc3c79f0f8679f9913c9d24a4afffe1e3cf87c33cfcc89e4e925257fff0f1e7c3e19e7e644f2749292bfff878f3e1f0cf3f322793a49495fffc3c71e0f8679f1913c9d24a4afffe1e28d07c33ce8c89e4e925257fff0f14683e19e74644f2749292bfff878f3e1f0cf3f3
  | 3, 7 => 0x22793a49495fffc3c79f0f8679f9913c9d24a4afffe1efcfd7c33ffcc89e4e925257fff0f1ffd7e19e7fe44f2749292bfff878f3e1f0cf3f322793a49495fffc3c79f0f8679f9913c9d24a4afffe1e3cf87c33cfcc89e4e925257fff0f1e7c3e19e7e644f2749292bfff878f3e1f0cf3f3
  | 3, 8 => 0x22793adbdbffffc3c79f0fd7f9f9913c9d24a4afffebefffffd73fffc89e4e925257fff5f7ffffeb9fffe44f2749292bfffafbf3f5f5cfff322793a49495fffd7c7ff5fae79ff913c9d24a4afffebefffffd73fffc89e4e925257fff4f5f7f3e99f7f644f2749292bfff8f9f7e7f1cf7f7
  | 3, 9 => 0xe3f9fa38c739cfcfcfbf3b9ababaf0f8783ce39ad7e7e4d59bcf7dcd78fc3c0e33dce7f333e9cde7a6bef76f27c9f93ffffd7cf3e1f0ff3f3bb793e4fc9fffeaaa5100d07d1d1b93edfb6a4afffe1ffcfd7c33ffcdc0b6bdb50035af0fe06abe19fe004df6f492dabfff878ffebf0cf3ff
  | 3, 10 => 0x267f3bc9795fffd3d7dfcfe67dfd8f1f87e79ce7f9b9bb6fe7f2bebe878bc3f3ce33dcdcdd97b3f95f5943c3e1f8e739de6e66dbb9fcacafa043f01c8390f815152dfc7e07c7c71fcfd3ce7bfffefefffffdf7ffff8fe7e9e73dffff3f3efcfe7befefc7f3f4f39efffd9d9b667b3db7b7
  | 3, 11 => 0x1e5f1fc739def7e227950fc741798f2f8fe39cef7bd99bae67b3b2bac797c7f1ce77bda889440351d05463cbe3e0852b5afe66fbb9f4c48fb1e5f1fc738ce73f337ddcee5656d0f2f8f82100421f99beee55012160783c3f1ce339cfccd9733f9d95941ca4210473a52fe00f8a8fce00fb
  | 3, 12 => 0x3e2f2fcf78cf7aa2a4100d4751c11f1797a6b006b5f9fb2f67d33ed20f8bcbf1ce339cfcfd97b3b95b5947c5e5e08401087e7ecbd95405848382425cf50852bf3f00a87e77d80173d9d65bceffff9e3efa7f3bcfeca9e4eb2d677fffcf1e7c3f9de7e63cbe3f8e73bdefe66fbb9fcecafb
  | 3, 13 => 0x3e7f3fc738ce73f3f7dfcee56d6d1f3f9f82100421f9fbefe55016160f9fcff3de77fffcfdf7f3f9df7f674fa7f9eb3bfffe7ef3f1fcefbf33a7d3f4d495ffff3f79f8fa67df99f1797e7bc67bdf9fb2f67f3bef28f8bcbf3de33def8f90683f1de7047c5e5f9ef19ef7676cb99eceebca
  | 3, 14 => 0x49240903f02800000000550005002492000120000aa0172a95400170000002404800055000001fe000007cfe7f9ef3bfffe7efbf9fcefbfb3e7f3fcf79dfffe3e79f0fc779f99f3f9fe7bcefffd9dbae67b3bafacf9fcff3de77ffa8a9440351d47467cfe7e9ad2bfffe7efbf9f4cfbfb
  | 3, 15 => 0x42649bf8125555555d0aaff87e01a01240fc090280aaac0553fc3f001009207e04814000000001541400080490240000002aab01545505c0004bb40d83f0f815542ff57f8787e024fa0e81f8740aa897eebfc323f0d249ba55fc0ba55a8b957fe007f8092481207e0502a805caaff000fc
  | 4, 0 => 0x44bfc1f83f0f81555afff7f87e7e225fe0fc1f87c0aaad7ffbfc3f3f112db07e0fc1e05556bbfdfe1f9f8896d83f06c0a02aab5dfeff0fc5c44b6c1b03f0281555aeff7f82e7e225b6090120000aaad77f9541717100f607e06c3e05556a7e9fe1f9e0885f03f0741e02aab4bdcff0fcc8
  | 4, 1 => 0x44bfc138270981555afff3b83e3e225fe0d81b0400aaad7ff97c1717112ff048f93e0f5556bffcabebebe897f82d0481a02aab5ffe550fc5c44bfc1202d0a81555afff2a82e7e225fe090120400aaad7ff9541717112ff0480902005556bffcaa0b8b8897f824048100000002000000000
  | 4, 2 => 0x44bfc168240d01555afff7a87e2e225fe090168540aaad7ffbd4173f112ff0780f03805556bffdba1b9b8897f83c0781c02aab5ffedd0dcdc44bfc1e0340c01555afff6e86e2e225fe0d01e0500aaad7ffb741737112ff0580b03805556bffdaa1b9b8897f8271ce731aaab5ffe7757d7d
  | 4, 3 => 0x44bfc1f83f0f81555afff7f87e7e225fe0f81f8740aaad7ffbfc373f112ff06c0fc2a05556bffdfe0b9f8897f83607e1502aab5ffeff05cfc44bfc1b0360801555afff7f82e2e225fe0f41e87c0aaad7ffbf43f3f112ff05a0b43e05556bffdea1f9f8897f82d05a1f02aab5ffef50fcfc
  | 4, 4 => 0x44bfc1f83f0f8111125cc7707474225fe0fc1f87c000000802a82828112ff07e0fc3e0000004015414140897f83f07e1f02aab5ffeff0fcfc44bfc1f83f0f81555afff7f87e7e225fe0fc1f0780aaad7ffbfc3f37112ff07e0d83405556bffdfe1f8b8897f83f06c1a02aab5ffeff0fc5c
  | 4, 5 => 0x44bfc1f83f0f81555afff7f87e7e225fe0fc1f87c0aaad7ffbfc3f3f112ff07e0fc3e05556bffdfe1f9f8897f83f07e1f02aab5ffeff0fcfc44bfc1f83f0f81555afff7f87e7e225fe0fc1f87c0aaac0d53fc3f28112ff07e0fc3e05500bd55fe141f8897f83f07e1f0282853e0fa0f0f0
  | 4, 6 => 0x44bfc1f8ff3f8d555afff7fafefea25fe0fd5fd7c0aaad7ffbfcff3f112ff07e5fc3ea5556bffdfe1fff8897f83f07ebf2aaab5ffeff0fcff44bfc1f83f0f81555afff7f87e7e225fe0fc1f87c0aaad7ffbfc3f3f112ff07e0fc3e05556bffdfe1f9f8897f83f07e1f02aab5ffeff0fcfc
  | 4, 7 => 0x46ffdbf83f5fd5555ffffff87e7fa25fe5fc1f87e0aaad7ffffc3f3f112ff07effffef5556bffdffffffe897f83f7ffff7aaab5ffefffffff44bfc1fbffafa9555afff7fffffe225fe0fd5fffcaaaad7ffbffff3fd12ff07e5fd7ef5556bffdff9fffe897f83f67f9f62aab5ffeffafefe
  | 4, 8 => 0x46bfcbf93f4ff3575efffffc7f7f72fff8fc7f9fc6eeedfffbfd7f7f797ffc4e39ce637776fffceeafafbc3e9e3f1ae6b1bbbb3576ff5fd35e5f2f0b8ff338ddccbe777fa9afeeedfe2ff5fd7c0bebd7ffbfcff3f1d2ffbff5fc3fa55febffffe1fff8e97fde48481082aff5fff5505c5c
  | 4, 9 => 0x1e9f4fd73fcef333365ccf7565750f4fa7eb9fe77911120806aaa0a887a7d3e50fc2b0ddcdbf77fe091f83d3e9f8e799ce6ee6dfbbddacade1e9f4f042408437736fddaa8242e0f0787eb9d6739bb9b2e67feb2b283a490248ff0a4dd01b955ff401fc8d7f97f27e9fe6aebdfffff8fefe
  | 4, 10 => 0x5e2f8fff3acf722224100d5551412f17c7fe1906a1bbbf2f77fc3f12178be3f9ce339cdddf97bbbb5bd94bc5f1e48401086eefcbdd5505c48582485ff12852377780aa7fd7f00275fe0fd1fe7c9baaf7ffbfebf3f87a7d3f5cff3bcddcdbf77ff595fc3d3e9fae7f9de6ec4deabffa82fe
  | 4, 11 => 0x5ebfcf24240843777efffaa82e2e2f5fe7ff9fe7f9bbbf7ffffebfbf97aff3c9090210dddfbffeaa0b8b8b97f8bfe7f1f46eef5ffeffafefc5cbfc5ff3f8fa3777afff7fd7f7e2f17c7ff9d67b9bbbf2f77febfb2978be3ffceb3dcdddf06abff5fd04bc5f1ffe759ee6666cb99eeaeaca
  | 4, 12 => 0x6d250903f5297d407e557fe007faf5fe7ff9fe7f9bbbf7ffffebfbf97aff3ffcff3fcdddfbfffff5fdfcbd7f9ffe7f9fe6666cb99eeaeaea5ebfcfff3fcff22224100d5551512f5fe7fe1f87e1bbbf7ffffc3f3f17aff3f9cf339cdddfbfffbb5bdbcbd7f9e48481086eefdfff5505c5c
  | 4, 13 => 0x627dbb69495fffd7df9fafae7ff9b01250fca90295ebec0553ff3fc01809285a50014af5f602a9eb9fe008dffa3f07ebf2faabfffeffcfcff46ffd1f83f5f97d55ffff7fe7e7f937dbd6cbfafffebe3ffafff3cffc9bede925b57fff5f1ffd7eb9e7fe44f275b2b6bfffaf8f3e1ffcf3f3
  | 4, 14 => 0x66fffb696d5fffd7dfffffae7fffb37ffdb4b6afffebefffffd73fffd9bffec8090210f5f7fffeaa0b8b8cdfff640481087afbffff5505c5c66f6f1f97f57bfd7dfeff7fe7fffb25ff0fcbf87d5ebed7ffbff3fff192ff87e5fc3eaf5f6bffdff9fff8c4fb77f2b6bfffafbf3f5ffcfff3
  | 4, 15 => 0x7e2fafff7acf7bf7fe5eefff7fe50f6fafeb9fef7bfb9bfeefffb2bfd9bffefe5fd7fff5f7ffffff9fffecdfff7f2febfffafbffffffcffff66fffbf97f5fffc3c79f0fd679f9b37ffdfcbfafff41428806ab28e8d9bffefe0fc3f0f5f7fffffe1f9f8cdfff7f07e1f87afbffffff0fcfc
  | 5, 0 => 0x8b5010929bf297fc078507ff8079c78100495d7109fe032223ffc032a24242a4a4aa10ff000403ffe000112000125254007f800000fff00008900009292a002a800000557800044800000000001fe0000015400001fbfffffdff7fffdffffffffdfffefdfffe48481087effffff5505c5c
  | 5, 1 => 0x8fd250823cc213fc07e556ed006f47e92824b20295fe03f2a95428d723f49400090000ff01f954aa000b91fa4a000480005500a00000000008fd25092bff297fc07e557ff807fc7e928495ff94bfe03f2abffc03fe3649024afe8a0ff00b955ffe01f91b2481256d4007f805caafff005c
  | 5, 2 => 0x8fd25092bff297b8074447778075c7e928495ff94b54ae8552abd728e3f49424affca5aa01f95555e01ff1fa4a1257fe52d500a000aaf00a38fd25092bff297fc07e557ff807fc7e928495b5001fe03f2abffc01723f494240fc0a0ff01f955fe001f91fa4a0005aa52ff80fcaaf5c00ff
  | 5, 3 => 0x8fd25092bff297fc07e557ff807fc7e928495ff94bfe03f2abffc03fe3f49424affca5ff014001ffe01471fa4a1257fe52ff80fcaafff00ff8fd25092bff297fc07e557ff807fc7e928495ff94bfe03f2abffc03fe3f49424affca5ff01f955ffe01ff1fa4a1257fe52fd00f0a0faf00f3
  | 5, 4 => 0x8fd25092bff297fd5feff7ffae7fc7e928495ff94bfe03f2abffc03fe3f49424affca5ff01f955ffe01ff1fa4a1257fe52ff80fcaafff00ff8fd25092bff297fc07e557ff807fc7e928495ff94bfe03f2abffc03fe3f49424affca5ff01f955ffe01ff1fa4a1257fe52ff80fcaafff00ff
  | 5, 5 => 0xeff2f020240003fccfe772a80a2e74f8785d6bd8c7fe64d19bffcd4d77f5b56daffca5ff0ff97dffe19ffbb0d8b6d6d4007f870c1efff0c0cbfd27e97fff2fffea7e55fff81ffc7edad495ffd6bfe03faafffc03fe3f49436fffdefff01f955fff47ff1fa4a1257fe52ffabfdfefff5cff
  | 5, 6 => 0xeff2f0fbfff7bffccfe777ffdbfff7f9785d7ff9cffeeff7fbffdf7ffbfcbc2ebffce7ff33f9ddffe6bffdfe5e175ffe73ff90fcaafff21ffeff2f0bafff39eeccda335df9adbf7f9785d7ff9cf54428002abc868fbfcbc2caffca5ff33f9ddffe29ffdfe5e071ce631ff99fcee775357d
  | 5, 7 => 0x9f0f0fc738ce73ff365cceed65654f878782100421ff9b2e6554121226410175e4a908ffcc0221fff940132080b2d254007fe60110fff48008fdf51d2bffe97fd17fdd7ffe47fc7edad69dfff7bff83feaffff0bfe3f49434effdadffc1fb55fff85ffffe5fd7fffe7fffddfceffff37ff
  | 5, 8 => 0x9f5f1fd7bbfef7ff37ddcfffe57dcdae8febcdff7bff9bcec7fff2bce6d747e5a6feb5ffcde763ffe91e73e1e1faf75dce7fe6cb99fffcaca9f0f0fd7baee73fe24100fffc1414f8787ebdd7739dd9b2e67bbf2b2a7c3c3f5eebb9caa89040355f05053e1e1f2d655087fe6cb99fff4848
  | 5, 9 => 0x9fdf5f04240843ff37fddaa8242e4fefaf82120421ff13faad54001727f7d7c1090210eecdd73288090913fbebe08481085544a20100000009fdf5fd7bffef7ff37fddfffe57fcfeb2aebdffb5bff9bf6ebfff2bfe7f59565affca5ffcdfb75ffe91ff3f3e9faf7fdde7fe6dfbbfffcafe
  | 5, 10 => 0x9fdf5fd73fcef3ff37fddffd657f4fefafea1f8761ff9bfeeffc323f27f7d7f1cf77bdffcdff77fbd95ff3fbebe8a5abdeffe6ffbbf5ccaff9fdf5fc73cce73ff37fddeed656f4fefafe39e6739ff13faaf76a0b7a7f7d7f1cf339ceecdd73399595953fbebf8e799ce5544a20188a8282
  | 5, 11 => 0x9fdf5fd7beee73ff37fddfffe56f4fefafebdb5631ff9bfeeffff29727f7d7f5afffb5ffcdff77fff91ff3fbebfaf7ffdeffe6ffbbfffcaff9fdf5f96bffad7ff37fddfffa47fcfefafcb5ffd6bff13faafffc03fe7f7d7e5affeb5eecdd733dde91d73fbebf2d7ff5ad544a201aaf00a3
  | 5, 12 => 0x9fdf5fd7bffef7fe27f55fffc17fcfefafebdfff7bff9bfeeffff2bfe7f7d7f5efffbdffcdff77fff95ff3fbebfaf7ffdeff66fbb9fefcafb9fdf5fd7bffef7eb279d0fd7e179cfefafebdfff7bdd9bae67bbf2bae7f7d7f5efffbdaa89440355f05473fbebfaf7ffdeffe6ffbbfffcaff
  | 5, 13 => 0x9fdf5fd7bffef7ff37fddfffe57fcfefafebdfff7bff9bfeeffff2bfe7f7d7f5efffbdffcdff77fff95ff3fbebfaf7ffdeffe6ffbbfffcaff9fdf5fd7bffef7ff375ccfffe575cfefafebdfff7bff9a8c47fff2a8e7f7d7f5efffbdffcdff77fff95ff3fbebfaf7ffdeffe4ffabfffc2ff
  | 5, 14 => 0xa92020dbd2a52bffc00a07fff9805490106de95295ff400003ffe8c02a480836f4a94aaaa0000155f46011ff6a1b57fff2ffa8ffeaffff0ff8ff250dabff797fd47ef57fff87fcfefafefffffffff9bfeeffffaffe7f7d7f5efffbdffdffffffffbdff3fbebfaf7ffdeffe6ffbbfffcaff
  | 5, 15 => 0xaffb7adbffffffffc7ff5ffff9ffd5bc9d6dedffffffe3cf87fffcfceade4eb6f6ffffffa14403fff474756f275b7b7ffffd78f3e1faff3f3ab793adbdbfffeaa85100d57d1d1d5bc9d49495421ffe3cf87ffd4142ade4e925257fffff1e7c3eb9e7e756f27400001087ff8f3e15505050
  | 6, 0 => 0xaffb7adbffffffebc79f0fd7f9f9d7fdbd6dffffff55428806abe8e8ebfedea4affeb5fff1ffd7ffea1ff5ff6f492dabfffff8ffebf5cf3ffaffb7a00240843ffc7ff5aa8282e57f9386dfffbdfffe3f7abfffcffebfc9c36fffdefffa1f955fff47ff5fe4e1257fe52fff8fdeafff50ff
  | 6, 1 => 0xbfff7fdffffffffff7ffdffffdffdfffbfefffffff55528806abe8e8efffdff7fffffffffdfff7ffff7ff7ffeffbffffffd554a201aafa3a3bb7d3fdfdbfffffff79f8ffffdf9df9797effd77bdfffb2f67fffef2abfedeb6fffffffff1ffd7fffe7ff5ff6f5b7fffffffd0feabfffa3ff
  | 6, 2 => 0xcff6d1fabff797fd5feff7fffe7fe7fb68d95ff94bfeaff7fbffd73ff36ff07eafebe0ff56bffdffff9f99b7f83f57f5f07fab5ffeffffcfccdbfc1b2b6a803fd5afff7ffae2e66dfe0d95b5401fead7ffbffd7173249207ea4a940ff5602a9ffff80192490365254007fab0154fff5c00
  | 6, 3 => 0xdf2f8fffbaef73ff7e5eefffff6567ffe8fd5fffcbfeaffffbffff3ff3fff47eafffe5ff01fd55fff41ff9fffa3f57fff2ffabfffeffffcffcfffd1fabfff96a805100557d051e7ffe8d95ffd4bfeaffffbffd73ff3fff47e0fc3e0ff57fffdfe1f9f99fffa240481007fabfffe5505c5c
  | 6, 4 => 0xf924a524000002aaa0000000000077fffdfdffffffffeffffffffffffbfdbc7efffdeffff7fbfdfffffffd6fb77f7b7ffffffbf3f5ffffff3dfffdfffbffff7ff7fffffffff7fefffef92120421ffbffffd54171737fff7ffeffffdffdfffffffffdffbfffbe48481087fefffff5505c5c
  | 6, 5 => 0xf924a5ffd2a52aaaa0000557d1807c9252ffe95295fffc0553ffffc03e49296da4a800fffe02a9ffeb801f2494bf8240a07fff0154ff0fc00f924a56d40052bfff80aa7ae7f807c9252f3884211fffc055376b7803e4929490254a5fffe02a8aa0b947f2494a48000007fff01545505c00
  | 6, 6 => 0xf924a5ffd2a52bfff80aa7ffff807c9252ffe95295fffc0553ffffc03e49297ff4a94afffe02a9ffffe01f2494bffa54a57fff0154fffff00f924a5ffd2a52bebe00a07d7f9807c9252ffe95295ddd80443bbfac03e49297ff4a94aaafe02a955ffe01f2494bffa54a555545caaaafa35c
  | 6, 7 => 0xf924a5ffd2a52bfff80aa7ffff807c9252ffe95295fffc0553ffffc03e49297ff4a94afffe02a9ffffe01f2494bffa54a57fff0154fffff00f924a5ffd2a52bfff80aa7ffff807c9252ffe95295fffc0553ffffc03e49297ff4a94afffe02a9ffffe01f2494bffa54a57fd40000fffa300
  | 6, 8 => 0xfda6e5fff6a52bfff86af7ffff867db25fffe97abffffe8557ffffc0fe4b6bfff4ab5afffe06abffffe01f2494bffb7ef7ffff0154fffffa3f924a5ffd2a52bfffaeff7ffffae7c9252ffe95295fffd77fbffffd73e49297ff4a94afffe02a9ffffe01f2494bffa54a57fff0154fffff00
  | 6, 9 => 0xfd2fa5fffaaf2bfffa5ee7ffffe47d96d7ffed77bdffff0f57fffff0bec9297ff6b9ceffff83a9fffff85f3e9ebffbfef7ffff3576fffffb7f9f4f5ffd7b5affffbeff7ffffbefcfa7affebdad7fffcd5dbffffcd7e7d3d7ff5ed6bbbba68cd77f6e6bf3e9ea798e631ffff35767757d35
  | 6, 10 => 0xff2faffffaef7bfffe5eefffffe57f97d7fffd77bdfffe0d57ffffe0bfcbebfffebbdeeeed9733ddfd795fe5f5ffff5def55548201aafa382ff2faffff2ad6bfffe5eefffffa47f97d7f39c6739ffff2f7776b7b2bfcbebc9080210ffff97baaa0b891fe4d4bfff5ce77fffc9dcfffffca
  | 6, 11 => 0xfb7dbfffd2ad6bffff9fafffffa87dbedfb6a4afffffffcfd7d73ffcfedf6fc9000210ffffe7eaaa0b8a1f6e96bffb7ef7fffff1f4ffffff3fb74b5ffdbf7bffffd0aa7ffffd1fdba5affe95295ffffc7d3ffffd43e4f697ff6ebeafffea7e9fffffe1f2694bffb74f57fff51f4ffffff0
  | 6, 12 => 0xfdb6e5ffffa7abfffaeff7fffffe7edb72fffb5295fffd77fbffffd73fdfeffffefffffffff7fbffffff7feff7ffff7fffd554a201aafa3a3fb7dbfffdbffffffff9faffffff9fdbedfffedfffffffe8d57ffffe8fedf6ffff6fffffaf9e7c3f5fe7e7f6fb7fffb7fffd554a201aafa3a3
  | 6, 13 => 0xffbfef24240843fffefffaa82e2e7edff2ffffd7d5fffd7ffbffffff3f6ff97fffebeafffe06a9fffff41fb7fcbffff5f57fff5ffeffffffcfdbfe5ffffafaaaaa0100557d1d07edff2fffb5695fffd7ffbffffd73f6ff97f0fc3e0fffebffdfe1f9f9fb7fca48481007fff5ffe5505c5c
  | 6, 14 => 0xfff6f5fff6a52bffffeff7ffffae7ffb7adb5ff94bfffff7fbffd73ffffdbd49090000fffffbfcaa0b8b9fffffffffffffffffffffffffffffffffffffffffeaaa5100d57d1d1ffffffffffffffffffffffffffffffffffc9090210fffffffeaa0b8b9ff7fdfffffdff7fffdfffffffffe
  | 6, 15 => 0xffffff24240843fffffffaa82e2e7ffb7ffffffbfffffff7fffffffffffdbd7ffffdeffffffbfdfffffffffedebffffef7fffffdfeffffffffff6f5fffff7bfffffeff7fffffffffb7afffffbdffffe8553ffffe8fffdbd7ffffdefffa9f955fff47ffffedebffffef7d554a000aafa3a3
  | 7, 0 => 0xffffff24240842aaa510080000007fffff92120421555288040000003ffffd7fffffeffffffffdffffffffffffffffffffffffffffffffffffffffffffffffeaaa5100d57d1d1ffffff92120421fffffffd5417173fffffffffffffffffffffffffffffffffffffffffd554a201aafa3a3
  | 7, 1 => 0xffffff24240843fffd1aaaa82e007fffff92120421fffffffd5417173fffffc9090210ffa9fd56aa000b9fffffe48481087fffffff5505c5cffffff24240843fffffffaa82e2e7fffff92120421fffffffd5417173fffffc9090210faf9e7c2a00a0a1fffffe48481087776eb994404848
  | 7, 2 => 0xffffff24e4384ffffffffaaaaeaeffffffb6b206b5fffffffd543fd73fffffc90b56b5fffffffeaa0b9fffffffe48481087fffffff5505c5cffffff24240843fffffffaa82e2e7fffff92120421fffffffd5417173fffffc9090210fffffffeaa0b8b9fffffe48481087fffffff5505c5c
  | 7, 3 => 0xffffffe7348c63fffffffeed6f2e7fffffd31e6529ffffffff769737bffffff90f0390ffffffffba1b9b9fffffeca589ce7fffffffd58dedeffffff3ce739cffffffffbbabebeffffffdb5b5421fffffffd7cd7173fffffc9f93e1ffffffffeabebebffffffe4d49f0affffffff55f5c5f
  | 7, 4 => 0xffffff6d640d6bffffffffae7fae7fffff9216ad6bffffffffd7173fffffffc90b56b5ffffffffeb8b9fffffffed85a1f87ffffffff50fcfcffffffe73cce73fffffffeed6f6f7ffffff39e6739ffffffff76b7b7bffffff9cf339ceeedd7339959595ffffffce799ce5554a20188a8282
  | 7, 5 => 0xfffffffc360d43fffffffff87e2e7fffffda1f8561fffffffffc173f3ffffffbdf77fffffffffffbdfffffffffedadabfffffffffff5cffffffffff6d6d5fffffffffffae7fffffffffb6b6affff5f3cf87c33cfcffffffdb5b57ffaaa944034194747fffffedac81ad7ffffffff5cff5c
  | 7, 6 => 0xffffffb6b6a843ffffffffffae2e7fffffdb5b5421ffffffffffd7173fffffff5fd7ffffffffffff9fffffffffffe7f9fe7fffffffffafefefffffffc3f0fc3fffffffff87e7e7ffffffe1f87e1fffffffffc3f3f3fffffff0fc3f0fffffffffe1f9f9fffffff87e1f85554a201aa0a0a0
  | 7, 7 => 0xfffffffebfffd7fffffffffffe7fffffffffffffffffffffffffffffffffffffffffffaaa9440355f4747ffffffef7ffdefffffffffffdeffffffffb6bffad7ffffffffffae7fffffffdb5ffd6bffffffffffd73fffffffedaffeb5ffa9fd57ffe01ffffffff6d7ff5ad554a201aaf00a3
  | 7, 8 => 0xffffffffffafebfffffffffffffe7fffffffffffffffffffffffffffffffffffffffffaaa9440355f4747fffffffffddef7ffffffffffffdefffffffff6ad6bffffffffffffae7ffffffffb56b5ffffffffffffd73ffffffffdab5affff46abffffe01ffffffffed5ad5554a201aafa300
  | 7, 9 => 0xfffffffffffffeaaa5100d57d1d1ffffffffffffff55fe8d56abffe8ffffffffffffffaaa9fd5755f47fffffffffffffffd554ae0baafa3affffffffffffffeaaa5100d57d1d1ffffffffffffff55528806abe8e8ffffffffffffffffffffffffffffffffffffffffffd554a201aafa3a3
  | 7, 10 => 0xffffffffffffffbbb75ccf77f5f5ffffffffffffffdddbae67bbfafaffffffffffffffeeed4623ddfd747ffffffffffffff754ea89eefa3ebffffffffffffffbbb75ccf77f5f5ffffffffffffffd5d38e07abf8f8ffffffffffffffbbbb6ccf77f6f6ffffffffffffffd7d7ae1faffafaf
  | 7, 11 => 0xfffffffffffffffea7f55fffd1ffffffffffffffffff53faafffe8fffffffffffffffffefdf7f3fdff7f7ffffffffffffffd7cf3e1faff3f3ffffffffffffffebe79f0fd7f9f9fffffffffffffff5f28d07ebfce8fffffffffffffffaa9e543f5f47e7ffffffffffffffd7cf3e1faff3f3
  | 7, 12 => 0xfffffffffffffffea7f55fffd1ffffffffffffffffff528807ffe8e8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff46abfffff47fffffffffffffffffa355fffffa3
  | 7, 13 => 0xffffffffffffffffff9faffffff9ffffffffffffffffffaf77fffffaffffffffffffffffff46abfffff47fffffffffffffffffa355fffffa3fffffffffffffffffffffffffffffffffffffffffffff3ffaffffcffffffffffffffffffedff77fffd7fffffffffffffffffd4feabfffa3ff
  | 7, 14 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1016 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_1008 : ∀ i, 1008 ≤ i → i < 1016 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 8 1008 = true)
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
private theorem wjoin_960_1016 : ∀ i, 960 ≤ i → i < 1016 → wireDOK i = true := range_split wjoin_960_1008 wcheck_1008
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_768_960 : ∀ i, 768 ≤ i → i < 960 → wireDOK i = true := range_split wjoin_768_864 wjoin_864_960
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_768_1016 : ∀ i, 768 ≤ i → i < 1016 → wireDOK i = true := range_split wjoin_768_960 wjoin_960_1016
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_1016 : ∀ i, 0 ≤ i → i < 1016 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_1016
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1016 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_1016 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1016 then wireAt i else 0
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c0 : span (Z 5) 20 0 = true := by decide +kernel
private theorem z5_b0 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := span_ok z5_c0
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := z5_b0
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
private theorem z6_c12 : span (Z 6) 32 384 = true := by decide +kernel
private theorem z6_b12 : ∀ i, 384 ≤ i → i < 416 → Z 6 i = true := span_ok z6_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c13 : span (Z 6) 18 416 = true := by decide +kernel
private theorem z6_b13 : ∀ i, 416 ≤ i → i < 434 → Z 6 i = true := span_ok z6_c13
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := range_split z6_b8 z6_b9
private theorem z6_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 6 i = true := range_split z6_b10 z6_b11
private theorem z6_m0_6 : ∀ i, 384 ≤ i → i < 434 → Z 6 i = true := range_split z6_b12 z6_b13
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 434 → Z 6 i = true := range_split z6_m1_2 z6_m0_6
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 434 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6 : ∀ i, 0 ≤ i → i < 434 → Z 6 i = true := z6_m3_0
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
private theorem z7_c80 : span (Z 7) 14 2560 = true := by decide +kernel
private theorem z7_b80 : ∀ i, 2560 ≤ i → i < 2574 → Z 7 i = true := span_ok z7_c80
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
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 7 i = true := range_split z7_m2_4 z7_m2_5
private theorem z7_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m2_6 z7_m2_7
private theorem z7_m3_4 : ∀ i, 2048 ≤ i → i < 2560 → Z 7 i = true := range_split z7_m2_8 z7_m2_9
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m3_2 z7_m3_3
private theorem z7_m4_2 : ∀ i, 2048 ≤ i → i < 2574 → Z 7 i = true := range_split z7_m3_4 z7_b80
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m4_0 z7_m4_1
private theorem z7_m6_0 : ∀ i, 0 ≤ i → i < 2574 → Z 7 i = true := range_split z7_m5_0 z7_m4_2
private theorem z7 : ∀ i, 0 ≤ i → i < 2574 → Z 7 i = true := z7_m6_0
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
private theorem z8_c48 : span (Z 8) 12 1536 = true := by decide +kernel
private theorem z8_b48 : ∀ i, 1536 ≤ i → i < 1548 → Z 8 i = true := span_ok z8_c48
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
private theorem z8_m4_1 : ∀ i, 1024 ≤ i → i < 1548 → Z 8 i = true := range_split z8_m3_2 z8_b48
private theorem z8_m5_0 : ∀ i, 0 ≤ i → i < 1548 → Z 8 i = true := range_split z8_m4_0 z8_m4_1
private theorem z8 : ∀ i, 0 ≤ i → i < 1548 → Z 8 i = true := z8_m5_0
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277104348637877720782816598797844480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (340277104348637877720782816598797844480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277104348637877720782816598797844480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 7 → Bool => (340277104348637877720782816598797844480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_full

end PEqualNP.Outside.V_meta_113575__k11_aux

theorem PEqualNP.Outside.V_meta_113575__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277104348637877720782816598797844480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277104348637877720782816598797844480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113575__k11_aux.upper, PEqualNP.Outside.V_meta_113575__k11_aux.lower⟩
