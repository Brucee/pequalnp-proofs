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

namespace PEqualNP.Outside.V_meta_111017__k11_aux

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
def goal_63 : Nat := 0xffffffe0eac000000000000000000000ffffffe0eac000000000000000000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(22, 86), (23, 87), (25, 89), (27, 91), (29, 93), (30, 94), (31, 95), (37, 101), (38, 102), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 108), (45, 109), (46, 110), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 118), (55, 119), (56, 120), (57, 121), (58, 122), (59, 123), (60, 124), (61, 125), (62, 126), (63, 127), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 89), (73, 105), (74, 106), (75, 91), (75, 107), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 89), (81, 113), (82, 86), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 116), (85, 87), (85, 93), (85, 117), (88, 89), (88, 120), (90, 91), (90, 94), (90, 122), (92, 93), (92, 94), (92, 124), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 101), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [22, 23, 25, 27, 29, 30, 31, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 69, 70, 70, 71, 71, 72, 73, 73, 74, 75, 75, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 85, 85, 85, 88, 88, 90, 90, 90, 92, 92, 92, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99, 100, 100, 100, 100]
def r2sG : List Nat := [86, 87, 89, 91, 93, 94, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 101, 86, 102, 87, 103, 104, 89, 105, 106, 91, 107, 108, 93, 109, 94, 110, 95, 111, 112, 89, 113, 86, 114, 87, 91, 115, 86, 116, 87, 93, 117, 89, 120, 91, 94, 122, 93, 94, 124, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115, 101, 102, 108, 116]
def mpG : Nat := 0xffffffffffffffffffffff
def pool6G : List Nat := [99382648133992, 110292016060006, 101521826343001, 91600435832406, 93885205737573, 93889316349296, 109282663487845, 93799222502758, 109248120379760, 109209465542256, 87292465665638, 101495704409686, 110291898619494, 93799475343449, 101581704223080, 101513219630678, 69635635828313, 110309194428517, 110292014360677, 99382580369776, 87219568668761]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 18
  | 6 => 580
  | 7 => 3399
  | 8 => 1655
  | 9 => 64
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x18ee3c9e
  | 5, 0 => 0xfaf7eb7cf5138f55f3129f78e835cf8ecc235441bec0d11d9c84ed729286e9b771e5aa186216da7b59d0b08759554958354d8532348b912e31badf4226bc42db22c2c80e1747b645
  | 6, 0 => 0x1a6f96f11a57f4ed19eaa87f19ae63a519ae479a196b42a01956ea4e18fb718718b30998179c4661178ad40c1787f22516d82eda16b8d7c115b6fb43151d791a141a76b912c00d461294f9321177206d10ff8b62104cb5bf0fc472b00f87e0540edbe0220ea30c8c0e3eaf3e0e129c2b0dce25580d81515a0d2a5d6d0cafe21a0cae21db0c65796e0b83471d0b6623560b0fd9760a7be8140a71d3b30a71cb220994c78208f153b108df499b08dcfc8008c8d02f08b8670d08a73cbb074c72cb06d2ea5a0673f5e4057fe5bd0391772f037436d9034823c602e48eb702d8253c020b2ec101bec34c01b691ac00bfa3de0097b801004f647900163a9600088573
  | 6, 1 => 0x38775f7437421fef36e4fcec36873e043649d7003578d29a356f09093530dd0834281054337295c933711e5731f75c6431313623312f3198312be7fd3080b13b30229cbd302002b52f65da5c2e86a5442dcd81a72dadf7072d2306a32cf2cc132cc13afe2c8a0b182c0e55fc2a5eff4b29e7c0a829b51c57299deee9295fdcff292ab1ea2912b0632833bfb927c76ece270fe87425d8b67625a602b325558a502478b84c2447cf8624268eaf2318475822d638bb2299d54522491312215ac74c20bb2c88205b84d8204d81931fe7f17f1f56a6ae1e6140981e5ec26c1d9f0c3a1d9cdd301d4f25fb1d39a8e31cf670ac1c76c86b1b6cdea01aa656271a8eeb15
  | 6, 2 => 0x5175ae4450aecede50674a5b50487ee74f6580dc4f37b9ed4f324fde4e6b5e8f4e4d14ee4e215d554dfc87404d5dc8e34cd911854c1f92fa4bc495064bb0e9214b0afc164aeee8ca4accfe934a6a944548f7218748976c85489401c8485c4296480b566046a8fb6f464b88864623c3c4451925f344e990114465cf4d444e152f43f8431043157afd42cd0484426e17ba420c985441f7f21141e3995341c3ba4c41c0bb6441207de840c64e194002862e3ff003193f28e15c3e9690523e77e15b3e35c2573e34030f3e2668ed3e1a586e3ddff9da3d9ffd113d7cf22c3d5cfa8a3cc125313bd0a6b43bcc978039bb82fb3996418238fe7ae238ebd6ae38b0b952
  | 6, 3 => 0x6f768b8f6f4ff85d6dba98696d38ca656d0cd7076b73cdbb6b27b5e06ae9e67d6ae878d06acda0ad6ac240326aaae73b6a94629a6a60d1f769185a6d67631ee967548515661a99bf65d9968765a694e365a339c2645ca57e644e68df636b10ca6352bbb36350bae7632b212e623fdbcb614a48f9612bfccf6057f42e603e4142602e251c5ffbabe55f5da6eb5eb3fc755ead60c05ea3f8675e46cf935de82a825d7d11b55c451cfa5ae1474459a1897c593e372d5927ac7a59178d535911c80858f84b5958a45aa458864282578f005456f5937556200db2561105c4551b163754e9a5ed53cde46e5396a67e53575de6532379aa52b803cc51f96961517aa495
  | 6, 4 => 0x84b244708496057d84357010841e849e8413f03e83f535e583df871083d3553383b27493836da2d18341001083250bba82e25b2c825ebdf281d926cc81c0930481a1600e819c16c180ce1f5980a97a2980869265804e796e8032cf20801a60867f0860a37ee22c5b7ea15c127e928e2c7e1b30707df0c4d37dd81d0c7dd78fd57cd9a4757a5b6f6b7a3b7b7879ed31b7792a3502780a6d1d77e26e0f77c62c26778fbbcd777d31e87770edc676d19e5c769fca117633f3a1762b9931762364e0760f132f75b1dc7d7564797f7517b6cd750ac6a6745dfa5673ec976e7341cf1c72e0897072d8c7a872cfb04e711716677089689e7082b6146fa243e06f7da1b7
  | 6, 5 => 0xa0271143a02461119f5d9d9f9f2b31ae9ed2d5969eb91d609e444e2a9e05eac59ddd29cf9d5db90a9d2c0b489c9cb1299bc9f0c79aa72b2b9a6a005199a417059980088d990a4eb9990682ea98f39adc97bde41497b7ec449779d102969ab95d965bd9609581e2189516556494e3e9739447b18c93b38aa093a022a1932c64179272bf1d926abc15922a15d091feb0cc91c639659143c49a90202f5a90102b4c8fd6eb6d8f7268d08ec23ceb8eaef9c98e9716928bc82dc78b9160fb8b5bda5e8b2b09c08b0dbc6189e06f3d897ed85b8952873c891ef9058907da3488ebccfd8861ebb2882efdac878cd7e6878c409787161c1986446280863e54bd851f9a16
  | 6, 6 => 0xbff65c0bbeed0d47bee669ebbe0e4394bd97b990bd813890bd11276fbcc844b3bc2a39edbb6f04bcbad0fbe2b9d8e639b996a0d2b88041b2b86f45b1b811c82fb7b79afab763358fb755aa93b734e0c3b665cedab65ca701b62ca708b5542709b52be3a6b4a7353ab4840f19b44e8e11b3caf0d7b2dbb136b18e9e29b177bff1b165bc6bb0ce6d5eb04a3e89b00b5369af9f4bedaf4ab6afaed53da5ae24d07dad61ea25ad17b7f3ac93c0caabf07b36aa5a1448a9b251e8a9b009d2a8ea5203a85253f6a71e0f62a6aaec5ea699d988a689d57aa636d692a45751b4a3fd3c81a3fc6efaa3eadd84a34ea21ea1f8bb77a1f59b83a1d21defa14cf2bba124ba75
  | 6, 7 => 0xdaeb30bcdadbdc95da509928da1c5434d947ed92d7eabdbfd79d9d01d770c99bd74235c8d7275a09d6f6ded1d6391bb3d62bbfafd5407065d4970b28d46c33f3d441e03fd39e6323d289c3c7d210316dd1eea083d1828903d0749c84d02632ffcfad44a9cee98b2ece45f138ce2990dccdd7e35dcd445a10cca65136cc156d32cbee29b4cbe94b10cbd6a4e9cb5bb62fcb1fb10fcaec87b8cac8383fca92993fca84ef7bca449b05ca4019e0c9dc8a14c94fcb2ec8eb6d53c8e5f7e9c879b1cac80661bdc700e4adc6378290c59b7447c57cdf6cc521897dc4f222dfc4c7744ac3d6eefac37cd9c7c30d6af8c2822310c25454efc24d47a7c1bcd89ec14e187c
  | 6, 8 => 0xfc74262cfbcc874ffb550819faaf1eb9fa878646f9e5e4aff94ac882f91e3f08f8a692c0f7ff95c4f7620fb7f707a72cf6ad91f9f5ed42eef5bc2575f5baf2eaf5771d77f4fd9506f2aedacaf24b9700f1afdd86f13c561bf03c6dafef99d72eef8e4760ee1cc9abed7088ffed1ac77cecfa8cabec3d2ec7eb45191eeb30a29feaf4ee50ea93edc1ea63c9e4ea183abbe85eb84be75e32e3e5c84abbe59d2f66e4c2a3eee4a7528ee4752487e3e6d021e318c0fde2e199e8e1b811d6e181efcae130ec17e0d6ec21e0bb1c17dfc9755cdf215ef4dee10dc2dd972121dd399523dd2e0f59dcd4b8eedca4ab44dc9c47a3dc61f273db9b33abdb585cfadb0df70c
  | 6, 9 => 0xfe3ab316fe12841bfdb38c8dfc9d1de3
  | 7, 0 => 0x4fceee304ccb45304c5701d04bdfd1504b7652704ad0877049b233e047b279d04786ca00464b2e5046178710450e14f043f702f04053c1503f9772003f3a4ab03da820d03bd592003b65eea0382c31a03639bdf03476091033f187603308d1a0329b1d70319e53a0315f3bc030b4fd002fe4b1902fa3bd902cd7ef402cb752402c67c3d02c629f902bc5a3202bb1c5402a6b1a9029209950286d395027d070802679206023970970232708d022e5baa01fb075301f7061d01d51dec01cb593901c572d901a26712019df96e018f0497018593df0177d729017081d1015eaf5d0141b51d0139c53f010c5e38007f0ee8007d5cff001a8580000da7f900096b2d
  | 7, 1 => 0x95fcdc1093e94c2093428aa092f60c5091ff913090f478f08ff12c708fb920e08e89f2108dcfc8008d41b3408cf1d8b08af3dee08a9a82f08a5546b089f21c408849c4b0872cd4d084fac780842d0630839f22b082c005d0829a1650825827e080b0f240803048e07f9eaf507c3d2db07bd879d0780002b077c8e93077be41007472c9507427f9d07377a71072ee8fc0726855b071f9a51071072900700583106ec302b06e165da06d751d806a6b0140689ed9e0672ed1a0603ddaa05fed18105fc921205ec3ba605e29ab205d626f205d0aab705ced0c805ce7d7605b8066d058c8f0b057e7f4a056acf8b05661a4d0552e19405428e53053731230518524b
  | 7, 2 => 0xff266b90ff0891f0febb47c0fe31d770fe0e6170fbad5680fa6b52b0f9e8f250f3190460f1c082f0eff623f0eecac370ee7888d0ec0dd780eae1de40ea0931d0e9db6d80e70bfd80e6d1a140e6a7f740e55ff760e3eaf3e0e0990db0dd5a6900d89fe4b0d81515a0d7e71410d5b897d0d5a43f70d55f89a0d52bada0d517ad10d0ac5480d0960450cedecae0cbdd4170cb53c7a0ca6a9960c6fefce0c424f8e0c1e40610c0c2d820c01a6f40bf541600be1c84c0be033810bd946370b6efa0e0b6a79ad0b31ecbc0b0180110ae4fde50ab9c4a80ab4b3a30a8378680a53b3140a2c02080a1f159c0a1e4ce50a1e1a2709d8000e0978c899096b4b7a09692925
  | 7, 3 => 0x14dea6a014de400d14c0331e14a278731497ec0d1491af8614879b25146a93381461cefe144eb1bd144cb6dc143ecd21143ec0de142d2972142cc3bd1424cf7d1403b0fe13eee03213d04df1135d1770133404b11313b6fa130d48c81301da3f12fcde0a12fc14f612ec421e12cf6e4e1297fb4c128a34551285b050125267a312484f6112346b8c1226375d12182a141200edaa11fcb76011c91c7711c2037a11a98df5119ab16311956b3b1193bac7117029c2116cfd2f11623a3d114be86f113a496c111aecc81107cd201106143310f37bb610e9d1091089bd5610796078105147b4104299e91040666a10343b3c1032332410276d1e101f45e01008b64d
  | 7, 4 => 0x18bbd53a18b8d3fe18b8a95f18b74d5c18ad58f018994aee188712cc18602ddd185f82b918595627185599b9185476b01814907017e927b117e7401117dc6e6e17d8598b17c9eb5917ab6a7017a707191778da6417740575175c8c981753d49e1751d4bd174024df17400c81172099f116f9d56916e043e216bf3f0e16ab287d16707892164464df163a0839161a5e7916187f73161688f3161125d1160deb4f1603c02915b52dbb15b3953615a4be2715a35100159bef771598fbd515879b20157f2c08157977bc1570e50f154fcdb515397ab51536e2ca15250c8e151e2b79151ae874151925d8150f5e42150bf1d914fbc38c14f9e40614f63dd714f423b8
  | 7, 5 => 0x1d6f8d5e1d49f0ff1d395cdf1d323bfc1cff88391cfee3f11ce8ebe01ccaaeb81cb7570f1c7f52a61c7857cd1c6a81671c61cfaa1c475fe81c3fb78d1c3e39211c3a1b3e1c27fd6f1c1d7daf1bf8491b1bf46af01bedc7941bb712981bb4496e1b8014351b7a58c41b6997d71b3e6b601b0afef61aef633d1aec50bc1ae300471ad6a6421abd05a81ab62ce11ab607311a8eeb151a8589ee1a8008021a3f76791a3c42171a2fbe411a27f2f81a260b481a1cb7c31a0d0a8819e6809419d1a1f519bd8193199da7c61992a2ad1968802519686562194c50d3192f2f061923eaef1918379819019b9118fa662818f1a79418f1a19c18e5c7e418dfc4e118cdfb79
  | 7, 6 => 0x22a6e6d322a2d1f0228276fd22804fa1226c48a5225c19d122447c8522087f4c2203fd0821f9808821be6e8121b63b6b21b20dd32194fd3a218e61b8218aa183216fd33a212df65f212c9b45211fe8f8211ca8a420e3f2f620d109c720ce9f3320c523c120b9628520a98df020a3aef4208881b820837338207b29fe207154c5206dea08205bf47420592d06204b70e220015b2f1fed65941fe53ea01fc63bf11f7d02df1f56a6ae1f48dc9c1f47b6351f428e391f30ded11f0a2ffc1ed8bc5d1ec5be421eb8e3731ea0255c1e7cd67f1e5889591e4a22bc1e2570c61e1e20961df9aa591df27b121de579cc1dca9b711dbb7fd21db7b6451da0128d1d9c0e9f
  | 7, 7 => 0x26cf273b26ade56a26ad667a26ab221e268c8fdd26630f66265728d7264546cf263a7b60263724522626fd2e25fac16925ed559225df45d125c726ac25bce39025bbff842596ec1c258fb015258f551e2582a61225810f732575ec372561db34254fc9b42546282f2535f4692535df9a252a883b25277d15250dbf6624e5f34624e527a024aa871d24a15c0224855e63246dbc5f246d50a0244ec81a244c5199244a8f3624493ac32412641523f97b3a23ee635423ed28ac23ce120623c49af923c40f0c23a4dce4239e7d46239e10122395a0e7238ad16123810a1223625e2623290ccc23213dc322fca85622f4a8eb22df98b222d666a822c8d10a22b174d2
  | 7, 8 => 0x2abdbd742a9552212a92c32b2a8afba62a76f8c42a6349052a3583312a31d9322a3199062a2369ea29fb45be29d8f88f29d6c19e29afdea129adaedf299f40ad29939cb82984555a295d2c5f2956ba3a294ce1ff293b460a292d1320292072a6291beb2e29169e4d28f868de28c422be28bd8354288f77c42877b6582841329b283372ea283309f42825466b28244dd028226727281a82562804e6402802f47827e14e7a27b4d3ac27a5e2d62799f6e8277f4d0f277d12c7276ae3ec2762072827600b80274d4927274bd0e6273ef769273d83402731ea1127275b9b2726d524272125832717812c2711a22d270c381e270a85e726fbb78726f333f426e4587a
  | 7, 9 => 0x2f6dccb92f6b51c22f680c352f512a422f27edb12f1c4a292f178f162efd5e022ec24fd92eb1cc192eab99722ea9c1b62e9d9d1a2e9ba5752e877c7d2e7d49cf2e6d62662e62d1df2e3c56212e1cb53c2e0ec6592dfa38312df73c472deaee042dd4fd112dc6c4f42da0df0d2d8c042d2d77e00c2d6ca9d42d6262f42d5a540c2d2ff3722d127dbf2d0a53a72cec002d2cd9f7392cb4c4a12ca35b662c9d7c0a2c8a628e2c5eda842c5e76512c40fa082c3cc6a52c1c53e02c1bd43f2c1055582c08ec0a2bd6687b2bd596292bd4118a2ba7ccae2b9958c92b96cce72b708ebe2b43bbfd2b3d326c2b3116f32b30ee852b205dcc2afd61ea2aec67912ad66ac9
  | 7, 10 => 0x3398606f33935dcb338c07913375a4713343c0fa3342a4c53321ae7432fb377c32f22b1c32f1fdf832d9f44932c45f6d32c2763132a97664328c5b41327fa6173276eabb325fa304325dd70c32574e97325402f7323a618b3220366631fbac4931ee3ffa31dfcf3f31d6b08331ad8c163188ee443183834d317b71bc3173919c311d0b8931181f6d30f1759330efc70830ebb04830b5ec4530aa959f30a6870130a1d866309efa3730683bb53068291430602ac230505e1230482da6303fdf99303db01c30340a0b302bc952302002b53008fd9f2ffbbe942ffa16062fee7de82fe63ff82fe25be82fda0b722fd2086c2fbf7e962fbbca252f7ccec72f73cb73
  | 7, 11 => 0x38a6a637387a036e387533d13864e596383efd8e3831dc6e382a54f93818298237fb9f3b37f8941137e33a3e37d5942537b49b2537b4511437b3d9b3379f7c0b379074c6375ca206375c0bb43758dbbf3738ce153708938537022e8b36e7a2d536e05a6936c7d95b368de4b5367de0a73670c49c366921c83661454c3656d15f364e57c53638e738362d101336241d6e35ebf53035e29fdd35c212c235bc38673556f9f53541c37d353b13633515c1d934fc519734fc116b34ef13af34dcba1f34d95f9134b0057d34a13a03348be5cd3478274434386e1534306bf7342bb33e34284881340d099e33d6ce3933cae3c933b2d4f833a8410a33a6975e33a4af96
  | 7, 12 => 0x3d55d3013d5230ef3d4404433d2710a83d0faa2e3d0e32223d09ef563cf235383cd0d3053cc264d33ca5c3fd3c9c45863c7791453c57aa1a3c551fff3c368dbe3c28511f3c21f4353c1df8be3be528a23bdba2c13bd602753bbf54d33bbb9dbb3bb99b063ba79ab53b8064aa3b2aa3273af0c4f53ad1e1403acdbe323ab0b85d3aa2a26f3a89f6fb3a87b95c3a81fc6e3a770ae63a40f2cc3a35ca273a2f5c443a121e0c39e15ba739c49df139ac08ed39a3a54c397d7822396e0ced3969501c39661dda395a4878394f7137394934e639466208393d1ed9392d4a443924313939229e7b391af70139144cbd390188bb38e2b1bc38d3790c38c258c138b7deeb
  | 7, 13 => 0x42c38b574295fe0e4284cf7b427cf84f426e4ada426e12564265f7eb422fa33f42268419420c985441fbe36041f7d76a41e3336741d6a6ce41c5c154417c82304157e761413fd962413f29ce413b8c8e413821d140f242ad40ef155a40ed8e0f40d66c084086b0cc40582f8d404e86f64030c2243ff0f20b3fed874e3fce9ac23fce309b3fb4f0383f9896ba3f87979b3f46a47a3f2e6d553f2988073ef94d773eefa88f3eed0fbf3ebf6f7f3ea693553e894d733e8065c83e4df92c3e4c37203e3ab3833e15e83a3e136c693df481ff3de929c33de53a0b3db37ec73d90202e3d9001a83d8b4c5b3d8825723d86e5c93d807d233d7d66ad3d7d22023d58a757
  | 7, 14 => 0x46eb172d46e989a846da60d446d6eca346c9d6cd46a577d346a07ada466624eb463e60c84615221e45e25ef245dee95545caf4d945a69a7445987bc9459480a94580fb324574bee64570ea6f4565c80645633099455ad538453e7e7e4537f784453692094535d035453093df4521951944f9d4a944eb077244e6bf4744e232a544ccf85244c3b30344bd882f44abd40c449bdc4e447488444468b50f444a4e8f44402faf4438de8144388552442ca3eb441a893b43fdcbfd43f5805843e6540243d14a6d43c324ad43ac08f44379188043711e9c435b94f8434db5fb43396e7f432c54ff431e1a8c43019e2042fdb39742e4f41842dc7e0d42d045e442c3cebd
  | 7, 15 => 0x4c3770e34c31372b4c225fc64c15c46e4bf960c54bd682d64bd287fb4bcd9fdf4bc2045f4bbb61034ba82a194b964c604b8ff29e4b8bfa944b6f2ef94b38bfda4b36455a4b2e6fe34b29b4784b1bb75c4b0abad04b06d6894ad7bf4b4ad1c6194ad196a14accfe934a91d6114a8a14e74a846a7d4a83a0a04a7f689d4a5c0c454a56b6d34a48432e4a383f204a27e3bb4a184da04a07016a49d0f48f49c58b4a4974e1aa49474194491fa25248f0fea748896ea94864804f4855c4c0483beb194834ff5748301fe048158c6f47fc4bf947f1890d47a529f0479b4b6a4792b99e47879339477c2c20476ceef8476a754b4729e09d471f98644701062346f134f7
  | 7, 16 => 0x4fc588154fbc564f4fa919694fa1e5214fa19d814fa014664f91a3ab4f7c16044f7c03e24f75d13b4f69a40d4f280ef14f0596c64efc72974ee66d144ee501a04ee2bc8f4ed7e7244eb73b2f4eb0cc674eab869c4e8332cb4e7b96bf4e79b2514e67e9ab4e63dca14e4998594e442ab34e31695f4e2b36b84e2622c84e1f54d04e12694d4e0e0a824e0ddbe14e07d1434dfba6004df0e2584dddcaa34dc9dee54dc14b5a4dbeb7464dabea724d9430544d8bc4bd4d6c832e4d65a5ca4d64fe424d6076734d57d3bf4d56c37a4d4b92104d3e61bf4d334cd24d2b426f4ce2cbf64cdc249f4cda8d214cd350ca4cb291664c9d5ca04c63a0854c5b96224c577c96
  | 7, 17 => 0x552cdd8b552406c4551bfc6154f03ca554e2c60554db58d554d55f8e54b38cb55468a710543f5a0f542447b05406c68b53f3f9e753ed904953ea1ab7535114c4530ce8f9530816ef530503f852ff17a752f13b7352e8cbce52b877c352ad33f752ac355752a9c93a5288b4345285f189527e7b2052799f645245a985521563b851da1ced51c719f751bbad5c51bb1c6c51a38bc451713d1e516ddd40515b08f1513fe127513e4660513adb9c512a628b51178b3e50a0462850a04590507222c5507112d9506fc0b3506afed75062f42e50614ff8505ce1aa5030406b5026c67550180ad5501008d7500f8d5c4ff385214fe39e3e4fdfc8084fd3063d4fce4337
  | 7, 18 => 0x5a48be065a0e3b5359fae09f59b30f0c5986766b597b484e597611025975ff01596b1c9b595606d55905831858e2614b58c5e0f658b94cb158b79b5158a1022b589fcbee5886428258836269588332a55862dc6058607aa5585c65c2585209ea582dc24957f5037457bf586157ad445b5797c6c8577d09cb57679057575a2e5557581c7e5748187057463fc3571de0de571bbe0c5713d3d25708147456fa383056e6664f56bc149b56b43f5d567e2d3656733d3d56727b8f566c50b156549693563f2df456355a6c561c77dc5616ba02560e9a15560607e455fd7ded55e6c2e455df7e1755da5c7855baef01557fcfc3556d98325555cb155540aee9552e74e1
  | 7, 19 => 0x5f4bd0295f47c0e45f44d21f5f20f0d45ed720415eae0a9b5eabfdc75ea881995ea342f05e7f65885e7db6905e7d74675e73dd195e62a5a95e4ab4ec5e3edb825e183cfd5dfb5c0f5de7eed65dcbb5485dc461945dbbb3d85d9cec745d90b6575d7d5bf25d745b7d5d44868a5d3e0c245d32a77e5d21c01b5d001a695cf418b55cebc31c5ccdcb3e5cbc42095cbb9f975ca3db235c8c2cb05c7865af5c7562555c6fedbd5c58f5f45c50d9975c451cfa5c2f53de5c263ffe5bf86cde5bf4daf05bf3d5755bdfbed85bad3d735ba86e8a5ba23bd85b952bd25b478b115b4142af5b368de45afe87f45ae5d73f5ab35f935aaa406d5a9a832c5a7b93be5a5ec3fd
  | 7, 20 => 0x63651f056364c23d635a72df6353fe9f6350bae7634f074463332cfd632d54c563240286631579d062efcd4d62e7a4a162e3ab0662dd4ab362d5405062cd534162cbcf4862b3ca1062b3315e62a02924629c09f46234a97761fc1bc961cc5da761c83a5a61c6fcef61a35ea661914494618d87fe616b0057615b1c0d6146233661412b0b6126e1a760fe14ab60f8c03860e778a460e0433b60d0804960cce02760aa907660a86d88606927f7604ef39d6047369a603f3578603bd3f26036ecf06035d5246029f0556023ed5e601dfefe6017cc575ffb781c5ff8a51e5fe795ae5fdf82e55fbb1ac05fa00d0e5f8c83bc5f8c6c1f5f80d9225f66c0265f55edc6
  | 7, 21 => 0x688d5df6685e7eac685c9705685731d868512e9e684fc31d6840cb53683205b1681fcbe16815871567fa179a67ea138c67be91df67b0d3ad67904455678c25cf678bc51c6781ea836779315c67671fe8674c51106725d6f06723fe36670782456701274d66b0ae296688e2096681f4be666caac4664b08ae66376c3d6636b0206622f543661e8bc4660b4dd965ddad8965cfc2316586b47e657100c96549047965269655650409bc64acc98f64ac0466647ce3336478c0166453d0746445c0b364438036643dceeb6434cb52643376c8642594a064207f3a6417edc46412258b64060e3563d7d96263b750ee63b29d74639c6f4b6397c496638e06866376b4c8
  | 7, 22 => 0x6c6dd70b6c4af91c6c3e85e16c3dc0e26c2199cc6c1ad91e6c00ed3b6be33dcb6bdf584d6bc654d76baabba06baa6a356ba9eb5e6ba80ae06b91952b6b8d72e06b845a596b7a0ae16b5ffb3a6b5e4aa06b5c0dda6b09addd6b064c576ab5a53d6ab0b4656aa774ea6a8cc3e66a713c946a6963e96a5c6cd66a5acdd56a5408b46a4ca75d6a46b5306a44a4556a43ec8e6a36f7f86a31bb166a13f5906a1173576a0e8c3b69fd1e6169edc73c69df38c169b31f14699019fd698b267f69845c67697f4e7c697cdade6979a25c6972f9fe69713ebb69653ad3693ce5ab6936e98b6931a105692527866908f37468de653d68d8329668c9c3e768b9bfd96894e197
  | 7, 23 => 0x706259fc7054badc70544a3b704d28557033dbd670030db86fef5df96fd2f2f26fc97a9d6fbc5c556fbc027a6fb2cb576fb0dac96f91d4846f7c1a1a6f53b9426f36c6196f1fb1ac6f01e98a6ef00d056ee941536ee6de166edc8b1e6ed852e76ed813aa6ec3b1076e8d08ee6e8b83236e6a7f386e6359d36e5fdab26e56e6e26e55fc866e44503c6e36baf76e2e402a6e0899886e05a9806e0431ca6dfd849b6dcec84a6db7bf736da7c3186d9fb8b56d8d79276d85dd4b6d81e8236d6d6d856d6682596d62a9ab6d57178f6d40e8a06d2dd84e6cf801f26cedd1b06cb6db1d6cb2ea186ca5fb956ca223d86c96d60c6c91e1bf6c9064306c8f3dfd6c810944
  | 7, 24 => 0x76893afa764ed2be7640449e76190a4f7614c97f75ee3e8d75e096a475bded897592865f7589952d75763d727559215c75573c4b7537a14a7530a519751f3fef75179cba750601bf74ffadef74c0aead74bddbd574b9e8e074a3a40a7463969b740702a173f6326b73f1026073815f3f7321aa3d73211e9f731e9c42731e3f807316805f72fd638872f8ef5672df9b817287264f72523a4f724b508c724a92d57244c2a67243e891723bb19a7215b6ab720b2a787198c757719500fe716a4c877159f0cd714a1b9f713fa8d87139f87c70f1227b70e436f970d5c63e70cd831c70ba7dd970b3da7d70aa79cb709aa03a7090409e70868e18708303ca706a4c2f
  | 7, 25 => 0x7b780a247b4ef7b07b46940f7b12a08e7b06af897af16f557ad2e4b17ab3687b7aa8e1727aa2d0d67a9f30107a94b1107a93ddc77a7d46d57a6ea8fe7a6574857a5b11cd7a4ab94379f2192479d3d24f79d2507779c2daa279b0f3fa79ac062f79862901797e2614796b518979614ecf795b067979573fd7794d9a32794c5f387933285d7932ac52792ba582792ab26e79150b4878d752a6789e87ea788983fb787c38767875cd2978574a1278316df077fee95677e017eb77d3f60077cd323d7776f49a775f5296775adc95772961477722c156771f7d7e771e59cd76ed31d376dcaf5376ccc70f76bf937176b5fe7276b5a54376acbdd676a9d0b27697a92c
  | 7, 26 => 0x7fa862607f9569a17f7a40f17f7a0ec67f71b6747f6e18cf7f4ef4897f499d517f47d1597f2d7e3f7f1b81d37f15158f7f11fac67ef7f7a27ee65d6c7ed8b6137ec0aad07eaa94a47e9f7fb77e8c75977e84d49e7e73c1c87e67243d7e63bdba7e1a4b8d7e0f58927e0705d67dff02ce7db8fcd07daf72f57dab1cdf7da3428f7d7a4f1f7d54df3c7d4ee60a7d4241847d41270b7d3c1fa37d2d7e807d273b407d1c89ba7d116fad7d00e6417cfc888e7cfb9eec7cf650e27cd92c367cc2a4a77cba99f57cb1689f7ca505fc7c6615dd7c6009d17c5dd2337c43de287c3139f47c11c2da7c0f82a57c0c47aa7c070fb27bcf212e7bcdf7a67bb00f087ba3c7b3
  | 7, 27 => 0x837e8ad48377df028370502c83519efa8345f3558340458e831f70f3831ed18a831a0a458310803a830e17bb82f8860082e6eb8482e4bc4b82e0141f82d48bc182bf4fa482ad605c8281ac568263b932825ce7f9824e79c782451d4782299f8f822715bf8205adf281f8358181efa35781e0491381dc12a781dbf39881c2a2d481bb8ba181b3ea6381a5833f819c16c1818f125e8186b5388167a3e981622191815fd6f4815beeea81563b7b812dec5881060bbb80f0164a80cdc17780acd7f1808d303b80825bb0804eaa438049bb138038fc6f8030f7ef802c3c368005df9d7ffe06957ff7016e7fdd96647fdbf8457fd802aa7fc7a3ef7fbb71387fb6a3c2
  | 7, 28 => 0x893e3a2d892e361f88d10d4b88c8dce588c2872788a8559e88a6dfd08894d37d88679408883a75058822ae6d881688d987ee1d5987ede47e87e53ba987df00ff87b85de187b7b87f87991c528788ed8b87831e708779342d876afae3875fe5f68758b2fb87551d9787144a68870ae34e86cbee5686bc1c3a86a4d135869d39fe86986728866b623086673aa88639a485861c880086198ad085fe470a85f88a2a85e9d43d85dad3e385665a36853d5557852f5d5b852e4e9e851e387285144f4684fd8c9084f1a03384c3184e849e95728489c046846a6039845142ea843de1e0842f56ce842bc7348415517f83f363e783df871083c874e583a7827c83a1cb0b
  | 7, 29 => 0x8d649fc38d4b7b1a8d369d9d8d27605e8cf8229e8cebd1958ce46f9d8cd6768e8cd3a1518cb3bdf68caf81968ca94d278c8abef58c7d280a8c7a63fd8c7485648c57aaa98c520a248c3112298c074ec58bf330f38bf31ef28beeee3e8bd65a768bd084208ba137128b811fdc8b7a0dad8b5baa888b33930e8b16df268b0edc1e8b0d10268aecc7948ac87efa8abf419b8ab599768ab14fd98ab009968aa9abd08aa1e9f08a9c59d78a9372558a85e99d8a791bf88a6aac8e8a671c4f8a417df38a2a644c8a1e44788a0938a789fa29bc89ef954e89ef52bf89d40a1c89cc44a389b07a6789a3ae89899f3abc897922b9896b3722895cf8428951a831893fa4ab
  | 7, 30 => 0x91c385d791b2ce7991ae6ec291a29f589147ce1291412c5a912be38b911ef2a590d98e1390d6179290d2f30b90c6d251909982c3907ffb3a9075db979063d43f905a29f290397a189030d29b901df10b90193458901602238fedfd608febb06f8feb986d8fd65f168fb329ab8fad1c548f94d2fb8f89a68b8f68154f8f62b4668f628bc28f3d1dcf8f2f92d38f091f598f0705b58ee0ffa48ed63b958ed3e7068ed356888ed0f4408ea25fb88e721bd68e71fae18e69b8358e5c50de8e3fb71a8e35124c8e344c108e30ab1c8e2f63058e20d2f38e1d04ed8e0afd578e068f488dee052f8de359608ddaf89f8daee1418d975d088d83ae1f8d836a438d66d82d
  | 7, 31 => 0x965bd9609658818c964295199637b59f962c5b1c962676d29625060295fe0b7395f3b8f495e82bd495d78da995a7286d95a0fe3795952c019574a316957424359571a1d0956f743395526041954cc442954cc3b5953524f395243ed2951929e595127063950abbb394ddbec494d110af948933c7947ea7da94497d98943b0f66942169e3940106f193ece6dd93e64aa593d5117a93d410399388f76993858268937cf74c937547aa936eee84935f4be2934f605c932c64179314ca9e930e205a930b1de192e183ee92b4397f92b40ce192affb8d92aae42292a1aacc92961dc89277b3249275dab692383ab192242896920e35d491ef3db891dec2cd91ca301b
  | 7, 32 => 0x9be5ab4d9bd45c719bb0d73a9bb0c6419b8fdb419b7696de9b71442e9b6204f19b3392a69b2fd5219b2bb79d9af563099aef50439a93bd9a9a90f8a99a64e2309a5036859a3bec6f9a0683cb9a037a8299ff548599fb40cb99da130c99c34c7699af162d9993594a99883042997220279970df8b996887f599309445990a4eb998ed2bfe98e9d6b198d92ea398d47ac098abfeac988f84f498728f52986d78da98694d859828a64c9805b1a997ea080897c9859897a2336297874f459776f59f9775c7e897515d9f9746cacb9745b7f1972dbb0d971f8ab596ebf36396c6f58796c2e0a496c0522b96baeedc969d9f2b9693b98d9681267c96719eef965c93d0
  | 7, 33 => 0xa153a1cba129b36ea0ed5da7a0bfec27a0bfe029a0be3159a0b16f6ea071a0d2a0693f7ca0539a0aa03c1a35a01cd8a69feeb7379fe3a24a9fe049fd9fdc328f9fbd96909f9a50479f97abaa9f97a98a9f7a0ff89f609a299f3fed699f13f5fd9efb611b9ef39b0a9eeaf6fc9ecbb6359eb3fc179eb2d1df9e91980c9e5d78fe9e45a9159e27db919dcb1e0a9dc952129da1f4c69d9c06209d8dccb19d836c489d7e9c269d7b61e59d764d679d755c879d5aab8f9d538dd49d422b899d09e3d79d07cada9cfb75a59cfb71bd9cfafb639cfa03249cf9a5c59ccc0b1f9cbe35d79ca101779c88868f9c8083879c5cd76c9c4c3e939c49803b9c19d2a29bee5eac
  | 7, 34 => 0xa5d824e4a5bbd7fca5bbc880a5ba0c04a5a9f62da59eca2ea59b5f71a56d2cf2a5698ceba4c5b930a4a9a0d7a4803976a47fc7c3a4713d79a44bea1ba44216cba4062039a3fdce1fa3f28165a3d710bea3cf065ba3caf076a3c4930ca3c2f121a3beb2f5a3b6c5baa3a60ee8a3983594a395cfffa37d4e18a36156eaa3594c87a352e62fa33dbd12a333c5eaa32d6824a320162ba3192320a31681aea30aa714a2f9e8b0a2f77c48a2e32547a2d16a2ca2cbb452a2c623b2a29f305aa286b0cba2802da9a26cabc7a26c817fa25069dea238f61ba2276adda219f985a1f95fbba1f4bb9fa1eef376a1c0edc1a18f9874a18271a8a16d2cf6a1644f72a15572d8
  | 7, 35 => 0xaacfaa87aabe98a3aab4b994aaa07e20aa815400aa7ab0a4aa69d29faa667a0daa3c426daa09dc74a9ea19ada9cbb3d2a98b6328a9805266a96a51c4a956eb76a942f041a926f0a3a925e4d2a91c201fa8e89d08a8de4c5aa8db3e0fa8cbf2afa8c148b7a8bf41f1a88a04eda867e433a861cd8da856d936a8436bf6a81ddc4aa818f0bba7facf96a7ec3683a7d45c3ca7c2c3e4a7b5ebb5a7acfec1a7a0c757a7599dc2a756a8fea7542c77a748be4aa73685c5a7307a5fa72cec05a7186763a708418fa6fdba69a6f8d173a6e25c9da6e06938a6c3736ea696b92ba68f5a10a6833eb2a665429ba661bc90a64e32f0a64c6d86a6393938a603791ca5f4b37f
  | 7, 36 => 0xb04d41ecb026fecdb0075598aff578ddafc6c2b7afc30cecafa0c062afa0735eaf6b4db5af4ab1dbaf3cffdcaf3c8228af322e23af176879aed19405aed0c711aea8c256ae8ac1bbae7f739dae77acdeae6d1926ae51f448ae322cc0ae29f32aadf7e089adefd034adec3f70addc15d3adc3b400ad962cb7ad7ebba3ad6e8f46ad6e078dad646990ad4d58f8ad147067ace81e53acca21fdac7c5333ac772bf9ac664312ac636484ac61c178ac5c5db4ac461c33ac3ffa93ac1e1a30ac086690abf2aad8abe25fcbab8689f1ab6d9dd1ab62ba2dab547297ab516f38ab4fce24ab4e089dab4afc18ab3ac64cab33b7e1ab336ce0ab2d9718ab10d01dab082809
  | 7, 37 => 0xb5b78615b58da02bb58d8e72b57f31f9b575a5f1b53c6f95b5137d63b5082f0eb4f94361b4e411e7b4cf3707b4a6bf80b4a595ceb47e9384b47a3ea2b4762fe3b46cc348b45d6904b43bdab3b425290bb4139795b40df883b4077064b3c8195ab3ab63b5b3ab3777b39aa876b383e35fb3751bebb372dc56b366733db30dfd17b2ec296ab2b5c4d5b2adad8eb2a6e08cb286dbabb280641ab27d0642b27af9cbb27449cdb26b4873b2651721b25afb16b22a8168b217159eb1a059d1b186e5e6b1401360b13dcac1b13b9e8fb13aade3b137981ab1326bbfb12fbb00b10672d1b0fe74bdb0d956fab0b5e838b0866998b07e2dabb0648845b04df5a1b04dba85
  | 7, 38 => 0xba474c25ba392a8eba306fe8ba29c5a4ba08aac5b9fca688b9f7fdbbb9e55b06b9d8adb8b9d364b1b9d23d88b9bdd795b9b5135fb9958a45b991fa16b988033fb97dfba0b961d65bb95bd80ab95b5eddb93fcde0b93e93eab921544ab919e35db909df4fb8f9d960b8d76aaab8cec011b8af8d6cb8aab136b8a3ff3cb8929df2b87df050b8753454b8589406b83a97efb81381a8b7cdb657b7b3ed05b7a35d9cb7916f37b7912d50b78a89f4b785aa79b73f9930b72d7f65b71bb563b7150e93b708d8bbb6bad49bb6a8e725b6990f0cb68a136fb6879fd6b6873262b646372fb63fef71b626dff8b61eeafcb615747db6094cdfb5ec2021b5dfaa90b5bd657f
  | 7, 39 => 0xbf4a52eabf3b9832bf381b23bf168c14bf0b2c11bef7cdffbee7c9f1bed1ef44becfe2b3be77ec54be4da411be3f9450be3dc858be2039e3be16f09bbe1283a0bdffc3c0bdf41defbdebe7f4bde10340bddeebaebdb6a1cfbda47826bd9642e8bd88adb4bd7b8d4ebd7717a6bd459eebbd2d2987bd1e5e67bd11276fbd03098ebcfcfcd5bcf4f9cdbcf38fd5bcf178a8bc75d374bc4f0cc7bc4d56a6bc4ba865bc3f4445bc341605bbf5ef66bbe46cddbbe33719bbc0b861bbbb5a1ebbb21dfcbbab5610bb9ae1a9bb7b83ddbb593b63bb423434bb3fa718bb361848bb2f9153bb2114d7baf2a93dbaee9f11baaf7931baab54e3baa4282aba77f0c8ba7240b3
  | 7, 40 => 0xc3051054c2f7c513c2e0f430c2d0db1bc2ced690c2cb8cf5c2c39784c2adf28cc29fb517c29e4d83c27f4ed8c26dd601c236e16fc2278fa1c2205633c215141ac205d420c2040ebac1fa932bc1f3eb37c1f222fbc1f1fdb3c1ec1ec5c1e5efc6c1e20e7cc1d8ae57c1ba6bfdc1afa28bc19dca23c18a17f2c1808527c17c6e45c178fd01c171e8e8c16b9d6bc16842efc15bcbe7c15550e6c11dd1d3c0e6d826c0aa81c6c0a950b4c08212ccc07d514fc07b8c9ec06c2373c06b2520c05c3635c0581890c046156fc0426e7ac03f7d6fc03f7660c033a956c0264a3cc0066d38c0007aacbffb8a61bfd33750bfcd712fbfc7ce36bf9c23b7bf5fe743bf4d9bff
  | 7, 41 => 0xc82c8510c80a296bc8009014c7ff42b9c7f9ffebc7f6392cc7f14426c7e7f6c2c7c9e3a6c7c470fac7bf2e74c7b244e4c7a09fb4c798569fc755cffac74e30a0c732a026c704c86bc6f7d7d9c6f4c4adc6d08200c6cdb0e5c6adaf7ec67fb2fdc670234ec66b389ac5ea666dc5e60541c5d9b4a3c5d3048cc5cbd7f6c5ca3f03c5a42138c59b7447c5685d12c54a713fc5133db9c510ce23c4fae84dc4fa92b6c4f43e09c4e6c354c4ce771bc4cc2ce2c4a14887c48302e2c45be2bec4504f1fc42b8eb3c4171707c40a4645c3eeadabc39adcf4c3948c71c38b4920c38613b4c380591bc37dd894c3720612c356ae04c3533783c336b948c32cdac5c31f015e
  | 7, 42 => 0xcdd7e35dcdbaf8f5cd960db5cd959a62cd7d9df6cd7c6272cd6663f0cd5105b7cd4c588fcd2b336ccd163683cd15e679cd1053fcccd8c3b0ccd77d46ccd07404cc97ea82cc313043cc25657fcc23bef3cc1de430cc04fe15cbdf679dcbd73073cbd0bac5cbc5b979cbb79f45cba57895cb9d187fcb91ab56cb7bb82ccb5dbc15cb5729bbcb564062cb478b95cb3e8c4dcb2db807caffe94bcaeeb8c5cae66d76cabc54b4caba6392cab45176cab38a4bcaa274bbca9746d5ca7008caca547042ca47d943c9bf5ae3c989c5c6c969b6f3c95d134ec931bc5ac903f3f6c902d4b9c8fc315dc8cddbdcc8bc69d8c87b2b64c85f68c3c842dc4ec838f1fdc8308e5c
  | 7, 43 => 0xd2cb0879d2b93a26d28f793cd2799624d26bd728d235621bd227e9c1d21c292fd2194699d20678f1d1f45d0fd1e9c9a9d1e592afd1dbc28cd1c2fac1d1c29b77d1c2503ed1c03051d1bfccefd1a22b26d14c7ce2d140392fd12581bed124b0c2d1230c47d11d04fcd1182d6ad116ac1fd112fd7ed0f908c5d0eceb4fd0dc7bcfd099da89d0844606d053bf5fd04d4a02d02646b1d01f14b7d01bae82d017c365d014e9a4d00ccf82d00c9537d0096b40cfffe717cff881d6cff27c78cfea7215cfcd92e7cfca6067cfbf4b7acfbb53e5cfb52aeccfb13bb9cf98f79acf5f1140cf3b55c8cf34bbe7cf07ea51cee18f6cce62cb3ece4681b6ce263894cdf57500
  | 7, 44 => 0xd742d921d722fae2d70ea6e5d6fcb309d6fba8a8d6cb1bddd6bc18a8d6a7275ad6893509d6838014d677c52bd674bb69d65fa46dd64c264cd62b34a4d62a9737d628347ad612eff0d603f126d5f5ae07d5ec6c5bd5ddb52cd5d66c78d5b0e5dbd5ac8174d5a84b09d59d361cd58b6d14d57e4ba4d56c639dd55850c1d550f0b9d548cb4dd54343a3d54067acd52888e9d506127cd4e9cbb8d4cd89cfd4cb4aa1d4a860b1d49ab6edd4971976d4770623d46f2095d4583859d3fe30cad3f5cd29d3f2ed67d3f25186d3db2974d3a2658dd37ffc9ed376a44dd36592a0d357ad14d3511374d33b514ad32ef059d3293cd9d30f6f1ad2fbbf5bd2fad78fd2eec0c3
  | 7, 45 => 0xdb33d93edb220c06db0f6111dafdf39cdaf08995dada47b8dad8d8a9dad62840dab20d7cda9217b7da80332eda7f4d02da79a796da69a4a9da5c31dfda51917cda371e6ada2989a5da260fd3da0ce321d9f60420d9e51701d9d14c68d9cbe70ed9b5f808d9a595f5d9a4c119d998ab8cd987838dd96facd0d9631390d94457b1d93cc6add9169014d90f6e84d8f48a12d8ed59bcd8db7550d8cd35c1d8998c1ed88e18bfd887a978d87a97a0d86d9565d85bb8aad85544d5d8408deed83f584ed82fcbb4d8294cb9d8263f99d821cd66d81136d5d8072797d7d75113d7d69325d7d18d82d7bf5486d7a62708d7a1f5abd7737345d770c99bd76fac01d74f2045
  | 7, 46 => 0xe1ad27f8e186910de171c041e1614476e125e247e124f9f9e110f103e10d16c2e10b6430e0f0f0abe0ed4bb3e0d044f2e0b931dbe0b6e4c0e0b51fade0924f4de08de5bfe075007ae04bf752e037035ee0301240e028eb1ce02165b9e0134ca8e00e5f1edff38ba8dfcaca54df653e44df4f501edf4ec898df265b0bdf231c2ddef07735dee08475dec80857deb6cb84deacd29ade846b86de81fb65de03a9e2de024bd9ddfff954ddf1581addd389b9ddb0d7d2dd943440dd8df00edd71d5e7dd6e6edbdd65eeeedd44243fdd19e4bfdd194490dca6f931dc461d82dc32dc15dc25f8dfdc23732cdc0d880ddbf4880adbeffa23dbceaa0ddb8242d1db743ce4
  | 7, 47 => 0xe677b9e5e6768094e675ec12e675b20de66e5901e66cc1e5e64136b3e63eb549e619c6efe5ec846be5e262c8e5e1cd2de5c1c768e5a80d98e592bcb5e5915526e58afeeee56e246ce569495be5675f70e55b399ae55adb29e523be7ee50445ade500f82ee4fee6b2e4f90b58e4f1a407e4e5ada8e4d899e3e4d0fc4be4b1e832e494358fe46323f1e42cdbaae421f7bae3b1745be3b0efd4e3acdaf1e3a6a84ae3990e59e3826ae0e350549ce34fc089e34adcf6e3380dcae329f155e326310fe31194b0e3101bb9e2f8619be2f3c51ee2ca61dde2bc5ac4e2a0c2f9e29c05e7e24e73d6e24bbbf3e20e88aae1f2becee1f0e48be1ed7347e1c7d1cce1ba2886
  | 7, 48 => 0xeaf586e5eaecb393eacabc4ceac9df66eaa42ac9ea93edc1ea7a8ec5ea6ee172ea53fd8fea525e92ea43ff9cea427f77e9df3ccee9ce2bbfe9cdd7d0e9bd5d7ee98bbec9e9774affe970a7a3e954be17e94b9300e90f9081e90c5694e909630ce8ff4fa1e8f6d534e8814178e879ae0ce876780fe839771de838e740e82e8dcee828018fe81659b9e8012962e7fc51eae7edc350e7ecb900e79e5af0e79b9b95e785c06de78574afe773d6d3e761c894e75f4e29e7548204e74f5c95e74a4f49e741b8f1e73e4e34e7241038e6fe4d9ae6f34fd4e6eb6034e6eb4571e6e94ed2e6bf63c2e6ba72b6e6b5c862e6b20f15e6a54cd5e68679b0e67fb048e67cf4cc
  | 7, 49 => 0xf10bc1e5f0e6577bf0bcb441f0bae849f075408df0537673f033f81ef033c1c0f025b1fff0248660f015a336efd29145efb63a5aef7c6097ef7a1cc6ef762ea1ef7219beef61da65ef44293cef401687eebd1a00eead9874eea2c907ee968612ee8aebf9ee7d92f9ee6c6bf5ee6873d7ee66d305ee337455ee203ef3ee1b3d80ee197188ede9562fede01e42eddc0d15edd65b54edce50f1ed9240abed56c96aed48fd31ed1ac77ced1630acecf7615aece25df9ecd51c44ecd0a2fdecc56e48ec9583bfec907bc7ec8f489fec79c679ec7950e4ec4fb91cebffcb01ebdb6968ebcf084febcdd948ebbcedd1eb97b73ceb63b214eb4c8d9ceb38c5cbeafe2cfb
  | 7, 50 => 0xf57bfd9ef56676caf559f81bf52ae014f51cd6f7f50ab5c2f4faf24df4f36478f4eaf5f2f4e2eb8ff4d6917df4a9b533f4838cd5f4812eabf46f42ecf4673889f466c7ccf452074af450b0abf43b0975f430ea0af42e022df42bf946f3f92822f3e5ef75f3dbeb7df3da08e6f3be933af3b79592f375ab0bf371850cf37035a1f355ebaef34ee06af320a35ff318ffbbf303ef82f2edee7af2e0b984f2cba1c7f2ae8d9ff2909f75f29019f5f2803e67f27b8bfbf268d355f267db8af2497f31f23789c3f231dd2df2297bdaf202129ef1dfb7eaf1de7d4af1cff6c0f1c92635f1b1323bf1ad6dc6f18ca80cf1882fdaf16a33c3f150f215f14f0f35f1166453
  | 7, 51 => 0xfad9363afad76a9efad6c599fad0a088fab47c1ffab2d381fab020fbfaadd1dbfaadae4dfa898c74fa721f36fa7026dbfa6cb8befa64dd17fa375345fa31aac2fa22fb52fa0ac377f9e42316f9c3da17f9af9ea0f9979670f9720a4ef938bc7ef902c3e1f8fbfcb4f8bea426f8b3ce94f8ad9a4ff879c15ff86cb69ef833d2b4f82769d3f7f1a228f7e0a911f7cf1325f7c9725ff7c1d9bff7bedd95f77fde53f77efbf5f778083ef7715dfaf7605442f7308eeef7234624f710541df707a72cf6ec48bdf6d97499f6b68e0af6ad91f9f6ac083ef6a352b5f68958aef6876636f678676cf61b85c1f611ac62f6061a6cf5ab4304f58c1178f585d487f5823045
  | 7, 52 => 0xff89cd3eff51c5abff27a048fefaeba6fef671abfef5a527feefcac4feed4812fee88daefed251fbfece5d27febea222febbf5c4fe9e0f6ffe82195efe382d68fe340867fe2075f0fe152341fe09a2cffe07988efded038cfdeb1bc4fdd449acfdb29eb6fd920598fd7feaf3fd6ae598fd5ceb81fd4e44d3fd4d562afd4bf039fd2f7290fd267e7efcfb6fb4fcf95a76fcf11bfffcef31a3fc9a6f25fc693050fc6777f3fc674350fc390919fc34ac28fc21b7c6fc0f70a6fc0eab9ffc0076effbda333ffbc5a4f8fbc052effbbac15efba2642efb9f6f32fb87b37efb80be30fb7c4545fb72f74efb313ba6fb1c270dfaf5f8abfaf22f98fae3deabfadecada
  | 7, 53 => 0xfff092d4ffecae26ffd0ba5cffce0b9dffc345d9ff934d71ff8ce4e9
  | 8, 0 => 0xa1c270d09ea54f009a914e3097fbce309787fa40969b65c0929c78808d9689608806f41082676e2081d600007f9eaf507e797a607c3d2db075b60e8072ee8fc0726855b06f8c65406f28f8006ec302b06e3d58b06d746420697c5c5067d0ac20640a8a8062d427b05e8ae9905ad804e059685a205661a4d053731230536905c0516f73004ec8d0b04c6d9550495e24a046e5cee0462e5cb0459a41b03c0efe403b0233a03af7e69038bcbba034096e1031019ef02fe4b1902f017b002e9c09702df17be0264e3e6023f935702141e1801fb075301d380ce01cc040501b61bb5016ced4b01390d960130a27a00e4bf4c009f20200088e64b006961490002fecb
  | 8, 1 => 0x13d253a113aec90f136fcfcb136b67d6136638d713452837133a298f1324ade412e1a7e2129a63bd12757bea1227a0dd1225d94d1204547311ef8f1411ae4df011a5bb9a1199ced5117af57b113fd63d110dbdc710fc86bb1091c72b105b21170ff3c8a20febee640fb301df0fb2874f0fafedc10fa6dcba0fa6aace0f5defdc0f1884d50eff623f0e0ac7bf0e0990db0dda92540dcb75420d873f940d7258c50d629c640d55534a0cee9ca80cbc791b0c8e22330c46ad8c0c4275ce0c424f8e0c3765b00c359c1e0c3382bf0c1256550c0c2d820beae55e0baf37b10b1b39110ae73bb40aca57660ac818af0ab4b0400ab3dc890a6f2ba00a6d03160a53b314
  | 8, 2 => 0x1e4f268e1e1c02e01da6f3bd1d11dfc41d107a491cfee3f11cf219421ceaf93b1cb6841e1ca598921c9184271c66f8a91c51b0931c3bfecf1c3acdba1c3a1b3e1c3483d41bf1a4941bb4496e1b8ef7b71b6c52821b6be99b1b4083831b35e2291af3bcb71ab62ce11a6a8be61a47fa961a20723219e6809419ce66f419bcecfa19b039d219a6a44419a30d12185bc132185476b0183a1b5617bdec2f177cdc661769dce21758e01d171f27b716e30b7716bddd6a16974ddc165a4e08164f7b6a163241e316023be415a422ca15887434157f2c08157bd6e81547c219152125d2151e2b7914e6ddd814bf15eb14a278731451798514277d8b141c6c3c13db9f50
  | 8, 3 => 0x284c0b05281ed78228000c8727e23a1127d07af527cc4ad827c4aafa272879e22714538a26fa2e8e26b2e66226871ef8260afbe825df45d1257f4d2825684bdf256278f2254a4cf32540d519253f2be3250d3512242cb8c1241faae123d9a9c723d7dfa923d2a96123cd902f23b5d79c232f1baf232dff0a2317630322a6e6d322a2d1f02247b6b622309f1321c91df621ad83dc219c89f92194e33f2168ea2d213668e820e72c4520bea25f20aa089220969f65207963bb204a02df2011c0ce20015b2f1ffa8c281fc78f7e1fc63bf11fc202921fc01a201f8e24741f7407dc1f6291dd1f6186e71f5312c41f0fe1a91f0c05491eff685c1e8356941e734649
  | 8, 4 => 0x34ec421c34a13a0334782744347535df343ba28233b99e7d33b987f833880b30336f1412330e3050327f5de6323049c83208997331e5fcb031d6b08331bbaa4831609d7b31605eab3148bc35313f270630ebfdfb30df3dc130602ac22f9940a12f3c13a62f15f25f2ee3c6842ec04e8f2ebff71b2ea988cf2e9808942e6c38ea2e282b872e213d662daa357a2da0df0d2d6262f42d587f3a2ce011202cd037e52cc925982c5f5ba42c3362922c08120e2bf5c7862be0aecb2b6b5e552b32fe422b081cf52acb23b32aa6e4902a78d39b2a6dc1992a1d8b29298024ef29692a9029625f922956aa6c294aa70a290cf43028ef261828ee83cf28c422be28540216
  | 8, 5 => 0x3db63b843d57dec33d35c7273d22ecb93d0d42c93cd311d83cb075153c51cf7d3c5159973c312aff3c130ee03c11454e3c0eb3923c06697e3b8ae0e13b8064aa3b2aa3273b1ff75e3afc530f3abc4e733ab0b85d3a35ca273a2347b23a2103ba3a121e0c39eca22639d2296b39c56f6939ac643a39a3a54c39661dda394df9c6392d4a443914e5b638d174be38c7938b38c160e438bbcecd38a7e687387aa06f3851a43538490b5e3826c65738248dcb37edd7e837b49b2537939dfd3791bb1b37748af73759b0fc3754e17e36fccded368be4ac36736ef53661454c3618e57935fadbea35eb5d9b35eafd8c35959c18357cd31e351bb14e34fc116b34f4e600
  | 8, 6 => 0x4598a2264563b5034516329444f9d4a944e81a6e44e385a444e232a544a2f93e448dd021448cd2584445a96844388552442b6de144224d0e441a893b43d2296843942626438bd94943711e9c435737de433a06ab42fad6dc42c0bdb142ad086542a61a39428ae1754278fbf2425c81fe4259bd86422684194201827d41f0f98241e372b541c6a3c541b03c594189f7204168cb83413c9dd041330a3040cb239440ac12b44086b0cc406746364057b245402a66b3401547bd3ff0e56e3fc13f943f807b8f3f660e0f3f54d3ec3f45043a3f415a0c3f3db45e3f2b894b3f18ebac3eda10bf3eb485a13e9881b03e4693043e2c57a23e0166703df874043ddc178d
  | 8, 7 => 0x5046fd2a5030406b50207bf94fdfc8084fc9120b4f845e804f6f39334ef8420d4ee501a04eb0cc674e9ca1cd4e77a1d64e16d4b14dfecbb04deeb1bf4dee9c0c4dce8bac4dcca4f04d6076734d0a8d594ccdc2724c5a8a8d4c225fc64c1f4a024b955b7c4b8419324ad7bf4b4a7fd9964a7f689d4a770fa24a2c228f49b4d67c4962fa154939d52b493473eb491642ce4913c72b49121e0c490ff7cc48f6a417488057314855c4c047f31c6447f1890d47df6d1f47da47a947cba84b479b4b6a477f4f88476e91e34767e1c24765a8294754752f475135364729728b471f9864471dc7004701062346e61f9d461e387c45f7ff9045d76cdb45aa940445a2820c
  | 8, 8 => 0x5aaa406d5a87ea375a3b5b0859fffac059f9345959d896f559b83dea59879bba5975ff0159043ee95899041158881bd9585c43f05806a9ca57d9d19157c5166057ad445b57908c0257824aa0577d09cb576717ae574b9eb45749144457263d1256bc9781567967f7565fd3e1561b180755e6a51855e0e26b55bf5aff54e2c60554976a0b546c7e45543f5a0f54394bdb542aa3cd53ea1ab753e96ae553e0f7f253dcd4d753a57918539cd1f852eeb15852ec88ce52abad1452a4c00e52a07ea1523db5535230208e521aa4e352128c045200f17d51892d0c512a628b5126c9785100de9f50f0284650e50b9650aad10950a16b14508d943e50664c545062f42e
  | 8, 9 => 0x6541b3666525635a64db46f7649b5a71649a7c876497d9cc6445c0b36436cc18642402c564207f3a6412f45b63ef2c8b639547ad6350bae762ce076c629c09f4628c90476289cbb76278a42962642fbc624f608a621c527e621b66336218ef7661cc5da761a910386080c8106074954e6069a751604b10675fd71efb5fbb1ac05f39ce365f32ef645f10cacd5edc7b955e77223e5e5dcebc5e577de65e4cb4965e1a807d5e0eebbf5e0357bb5df49f565de771575de681085dc6304a5dbbb3d85da6afb85d565aa75d451d8d5d09459b5cd8eb5b5cc965bc5c9aab1a5c5d38375c3b04d45bf4daf05bc48fba5b8e50d85b55b6fa5b30c4b95af8b9ca5af35564
  | 8, 10 => 0x6da76bba6d9fb8b56d9bad366d942d026d7ae6776d6e4f056d6682596d6569566d4d31cf6d4483516cf312256c96d60c6c8c1e456c75cd386c6dd70b6c10b05c6c09f0f46bfb5a8e6bb29be66baef9ba6bac88196baabba06b7fdeab6b4f2fea6b4466116b42b8d96b38eebe6b064c576b05fd2d6af65a586aec79e76a8cc3e66a47edaa6a4266946a167c266a10bdee69abbfd569933ef5698f809f6973324f696bfbfe68e27f25682e38ef6826e370681362586812bc0967efea63676f472d675a4dfc6738c55567293f6c672123e566ea402a66e8704566a6e747668b237f666aef996666a1096636be6e65f8f51865aaf344659dd5c2657ace6c65714548
  | 8, 11 => 0x77653a5f775adc95773261ad770dc96476db802376cb3bfa76b6bb7a76a9d0b276783edb764ed2be763b4cb67608f93a75573c4b753f76a47520245a7512660f74e0f48b74b17eb5747e274d747092ad7463c2627421c6fe73f9075073bafa4273b6c097736782797321aa3d731e3f8072e6d0ae72c6d69b727898ab726c26147234858f71faa72171f442c471f1356c71eb9c4a71e316c271d1f3dd71a3d26e71649e8c7117c37c70e436f970d5c63e70c3a414708896f5708347ff70827236704c77927031e81870254bb46fb2c5e96f6137856f3fba506f2d95066ef00d056ed852e76eb8e9886eb318436e821f106e4a92c46e3bcd366df9f1116da7c318
  | 8, 12 => 0x80a896298075e2668074a0ce80577464804ad1a080426dff802a90f17fcf46657fb1dc527facfbc07f5ea3107f5ae4a47f3cd2a27f33d4827f1c8de77ec0aad07e8202f17e784afd7e1321787dda74e07dd37d647dce07847dab3e7f7d83de6d7ce8d3187ccab0bd7c9fb36f7c88e2e17c6801c17c4219467be01a067bc2f1937baa48dc7b9cd9617b95da117b54f1257afc607d7ab7d4797aa7d06b7aa51eb37a7d31327a7857107a25bdaf79c6a23b7998af3e798d684879456d1b793ea34578fef32178dfc1d378d752a6789df29278732c28786a5fa5785d7799785a17ae783d1cad7833460c7815d67d77e48fbc77bd8a8a77af2946779d2f97778a6b61
  | 8, 13 => 0x8a85e99d8a4546958a334a8a8a307a7389877de68957eef6893e3a2d892e361f88dcf3d288ba222c88b7d1998874ad41885e53e08855b5488827dde1881b4ae387e9b46087cec4428777a5bf876f87a98645e801863b7d11862c7017862c4713861f698a85ef9b2385d00cdd85ce5ca485b5fe138553510a855052268547efcd85294c61852868008521dfff850fd79f84ad407f84a500a0849e95728458bbb38456359f842fbcb2842bc73483f83d3c83f490a583cffc7583a1cb0b836f9bb883585d198340458e8331e5a5831f73518310803a83078fc782cf7ab78280693e820bc9be81faa10881622191815beeea81478ce38130d3b68119c1be80ffcd12
  | 8, 14 => 0x95cd929095742435957171fa955603e2953524f3952552ee951dc52e95028f0694ba2b8b94662135937a988a9302a50492f26a8b92a34a739237cba59211ffa291f4ad5b91e78af391dec2cd91cd7ff191c1a3dc91ae6ec291ad4cf1917837d8911227f690f6e87c90ea588b9063d43f9030d29b9000bcbb8f4524cd8eeef6d38ebf090a8eaa15048e7578808e71fae18e53a9528e5297e38e04158f8ddaf89f8dcbe8ee8dade4aa8d3498fc8d27605e8d1657d58cb7c7458c7931838c6844898c64ecaf8c40eab28c2c44368c1967b38bd084208baae22f8baa686f8b999d1e8b95cce18b948ef68b2e97008b2151538b1624028b0c6de98ac87efa8a8b8b7d
  | 8, 15 => 0x9f13f5fd9efb2e759ef386369edd59419eaa6a409e96a96b9e3d99dd9df00ea39dead8ec9de1783d9da1f4c69d9ebedb9d92bebe9d755c879d422b899d1b2c9f9cdc78079cd1c0409ca615229ca0bea69c852de59c24836b9bf05d9b9be3c1af9be23c5a9b63b0b29b4bee529ad265e19a95c2ac9a5b24e69a465f289a3b18819a2bc9959a2b0a9c99de575d99690c27995c1d489935b427991faec398f180ca98d711b998ce8df498a4a5c898361e75980cedb79809e21f97e0557897b4e92897823faa9761428c9743f3f39735debf97243b2a97146e8596a428499691963f9680bfcd967504ad960457dd95febf9e95fe0b7395eaa6d295d8b57895d48ed2
  | 8, 16 => 0xa9b017b9a986e509a97c1366a91cf4a1a9187f5ca911288da8f6ed3ca8f215aaa8f0b6b6a818c5dda7f2b842a7e35b86a7d9ad31a7d45c3ca7a77b27a79933baa75e147ca6ef72ada69474b9a69264aaa67e4b98a63b2026a5e11150a5db92dea5d692a9a59cde46a5404c30a536c01ea50b2a7ba4f94e22a4ef22aea4c5b930a4bc9dbba4354c1ca41941f4a3da2136a38c99e0a3674c38a333c5eaa320162ba2f2fe7aa2de96dda2a9554ca26cabc7a25069dea21c8387a219f985a1cb34efa1ca04dba19479bda151461ea0be3159a09f0737a07f6a58a071a0d2a03c1a35a039a0dda01cd8a69feeb7379fe3a24a9fca57c29f7dff4b9f51fc7e9f317bc7
  | 8, 17 => 0xb32a467bb2fb2609b2ec296ab2e226c4b2bf8df0b26bfff7b264c8b9b217159eb1dcc42bb1d88b56b160be03b12fbb00b0e75b2db0d083c9b0bdc282b0b5f44fb0aa3c52b05139b3b04f00aab04d41ecb000fe5eafea2aeaafd5c776afb99b13afb92e9caf7f545daf4ab1dbaf064ccbaea8c256ae83be7fae6e9419ae6e6326ae4fa7beae3508faadf7e089adecd830ada90f42ad9de8ddad962cb7ad79806ead771e5cad4e2ec2ad0b406dac636484ac5ef559abb3acb1abadb375ab896928ab866158ab7f2d4bab33b7e1ab10d01dab032519aafab23caade99a3aad809adaa9a885daa86671faa611753aa40e17aaa339ab6aa0770f8a9fbf42ca9b5aacc
  | 8, 18 => 0xbe3dc858be2a0786be270861bdfe1b49bdb6a1cfbda7921ebd8308c9bd7d9603bd7b7e19bd3671dfbcfcfcd5bcf4f9cdbcd8cef2bcc002c4bc16261bbbd8fd5cbbc30ee2bb9cad58bb2c6636bb2a3cdcbafcd157bae3bd71bacb8b98bac3b7d0baa03fdbba63bd13b9fca688b9f9b62fb99410c6b9871038b8fee239b8faaaa9b8aa8d41b89c897bb884093cb83fba9cb7ee72f3b7e65d1eb7d5b8d2b7c65f57b7abe7fdb6a3d870b6748299b6434d78b615747db5fb12bab5e5e840b58da02bb583e091b57f31f9b5647040b4ef796eb47ad9eeb3e7704db3e76d06b3e2bb47b3a28e7eb394d6cdb385e789b3462f17b33bac44b3311d88b32e06b0b32c30ff
  | 8, 19 => 0xc6c4cec2c6b8c54ec6b07c4ec6adaf7ec6738c88c6502f42c633e951c60a83f9c5f8fe8bc5d010efc5b9c630c5619111c522e571c5046683c4fae84dc4f94da9c4f43e09c4bfe976c4b59df1c48db83ac4789cdcc45d1397c4487dfac441ca65c423fdbbc40a4645c3f3a7efc3948c71c374086dc33eb8fbc3051054c2bcb081c26dd601c2547705c24f7026c20eaac0c2040ebac1f3b1d3c1f33038c1d3af03c18254a1c13c28fbc12ad605c118a86fc0d291acc0767496c05b29b8c0581890c050604fbfdae269bfc9043fbfc6a140bf7583d5bf74a209bf67fc7cbf1f469abefdf878bede7e32bed6d0d7bed1ef44be9ab23abe5f4f32be44fd28be3f9450
  | 8, 20 => 0xd2b24dc2d2960bd9d2624941d25f9b80d2165786d1c7619dd1c2503ed166a199d150d44ed0f623e0d0e64972d0dd81f2d0c376f0d0a62cefd07ab067d039d6f1d01bdeccd0169d25d014e9a4d00dbaf4cfd176d8cfc00ff9cfb13bb9cfa00f99cf5997f8cf50d36dcefec555cefd2e64cee49b55cee18f6cce8a13d3ce8821c6cd87cd84cd416eb1cd36016accb940b2ccb912c5ccb82137cc5331d2cba323f1cb92b4c2cb657fe8cb4bade5cb456df5cacf0c23ca7fe295ca71fda7ca68e9cbca64e45fca464b2fca41c3cac9ada6efc9601a5cc95d134ec94b24a8c91b8ff7c8fbb0acc8e5aa25c8aa3724c8906e0fc7fc9c00c7ce2dc4c7a1cec6c77faef7
  | 8, 21 => 0xdb567218db1573a7dae8464bdad83359daa9da22da6bcc7cda514801da2989a5da0843ead9ec8eeed9e7f2e8d9d79d5cd9c91a02d9af062cd9973b54d978ee12d9735368d906ad7ed8d70364d8bb6925d8a14b62d87e7f7fd86a1bc3d8283e70d819fe37d8043741d7db514ad7a1f5abd787700bd77c2b62d76d35b1d72badebd71b0852d70ad9f0d6fba8a8d6d4d3e6d6ac7f15d6843e70d6825c83d66c9d4ad65d2d27d6589b09d6560a9dd64196dcd628347ad5dfd4a7d5dcbe3dd5b0e5dbd5788776d55ae72cd5312454d50b5b2bd4f3b7fcd4b1a816d43799a7d3e1292ed3d138fbd3b0228ad3670d93d35aa670d32fe24ed31c2728d2cb0879d2b856f1
  | 8, 22 => 0xe46323f1e3ff85ffe3f6aa71e3db8f34e3a8ac8ae362a314e35a1f23e34b63b6e3380dcae331cb65e326310fe310e216e2f3c51ee2d82c96e2ca8c61e2b78cdde2b74b4ee2a3e031e29c05e7e273f793e236bb04e213e5e4e1ed7347e19f4c4be186910de16de82fe1094905e0b6e4c0e0a9ae3ae0a53bbee0405ea9e03fbb9ee03f6b70e0262f33e018c0e4dfdc36ebdfc83041dfb587fedf954443df6ce554df0a183ddef5211bde7d95bede1a834ade05faadddfc2243ddf76ac5ddba4ae3dda306bbdd84b872dd5ebe0fdd4719dddcf289cbdce0cfebdca9067fdc9f585ddc79141ddc344077dbf474a5dbf14eb3dbeffa23dbb7f298db71ab30db6e0992
  | 8, 23 => 0xed6964a5ed661c0eed429ed0ed262943ed1d5fccecd3cc46ec966fc1ec6c1639ec3a2824ec06abfdebdd993eebdb6968ebd5e7c7ebc2ef6aebbbeb06eb768b55eb6a4a73eb3ac16beb27942aeb0bfb93eaf3431deae673edea9f776eea97ee80ea7be90bea6b151eea52d8c3ea424883ea001f9de9d490a2e9c16110e9774affe970a7a3e901033fe8ddcfc9e86a22eae838e740e8071f8ce8010082e7f43b8be7b16202e71d1baae71504e9e709f652e6e5ef06e6e32207e6904753e65be4f4e65b1678e6466259e63eb549e6234f7fe6114420e5dfec0ce578dcc9e5732ee5e55b399ae553a332e4f117b0e4e34885e4dc876ae48bf235e47d89cee46f690c
  | 8, 24 => 0xf60ee649f5b1ca83f57f0010f556d600f539e004f52349e4f51cd6f7f5046735f4f26090f4c3a77ef4a9b533f48f7245f424de39f418e304f3e7ffedf3da08e6f3b3a95cf39d169af37b3450f37035a1f341a1dcf339fe58f32b7b5df303ef82f2da43b6f2c31185f2909f75f268d355f24a356ef1f33b4af1d8ddadf1b16307f15abfb8f150f215f139d7aaf109c26af1091746f102de84f0f592bef0e1b6baf0dc6f23f0db83d1f0c095ccf06a2b5df059d3adf042e7e8f033c1c0f025b1fff0138211efe444b9efc7662def7c6097ef566a9aef1c6f31eec9cec7eec01d80ee7ccbaaee3af862ee197f74ee140971ee03fbe9edfc43caeddc0d15ed8f4ca4
  | 8, 25 => 0xfff46a96ff7fcb16ff273167ff024ea3ff00bd64fef671abfe8cda03fe87977afe850a5efe82ca5bfdf711b3fdeb1bc4fdba7e16fccfbcc9fcb1e6cdfc9a6f25fc7da2fcfc34ac28fc2c68defc242765fbec4c55fbcd4d60fbb39a88fbadf6affba742b4fb557e15fb194754faf1f502fa793df5fa77d78efa5a37e1fa3f783efa34868ff9dd918df9a21cf9f96b0172f959f0aef92b6a14f92a919cf918fb9ff8b3ce94f89da6fef8376d7af7f0a1a8f7ec22c6f7e65623f76c8aebf7308eeef6ecd2f7f6b2a49df69fa519f694c881f6876636f611ac62f60f9281
  | 9, 0 => 0xfc2c68def7f0a1a8f15abfb8f025b1ffedfc43cae9d490a2e19f4c4bdce0cfebdad83359d3b0228ad0c376f0c3948c71c0581890be5f4f32bdb6a1cfbaa03fdbb7d5b8d2afb99b13ada90f42a9fbf42ca59cde46a09f07379cdc780798ce8df490f6e87c8ebf090a8ddaf89f861f698a8310803a7afc607d77bd8a8a75573c4b74e0f48b6d6682596c96d60c5bf4daf05b30c4b95aaa406d58990411565fd3e152a4c00e5230208e4ee501a04e9ca1cd4962fa15438bd9493cb075153b2aa32737939dfd35959c1833b99e7d2c5f5ba42a1d8b29260afbe821ad83dc1cf21942151e2b791225d94d11ae4df00dda92540c3765b00baf37b10697c5c501fb0753
  | 10, 0 => 0x8ddaf89f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccc0000000000000000aaaaaaaaaaaaaaaa000000000000000055555555555555550000000000000000333333333333333300000000000000000f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ff00000000000000000000ffff0000ffff000000000000000000000000ffffffff
  | 0, 1 => 0xffffffffffffffffffff000000000000ffff000000000000ffff0000000000000000ffffffffffffffff0000000000000000ffffffffffff00000000000000000000ffffffff000000000000000000000000ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f0
  | 0, 2 => 0xff00ff0000000000ff00ff0000000000f0f0f0f000000000f0f0f0f000000000cccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa0000000055555555000000005555555500000000333333330000000033333333000000000f0f0f0f000000000f0f0f0f0000000000ff00ff0000000000ff00ff
  | 0, 3 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffff000000000000ffffffff00000000ff00ff0000000000ffffffff00000000f0f0f0f000000000ffffffff00000000cccccccc00000000ffffffff00000000aaaaaaaa00000000ffffffff000000000000000000000000ffff000000000000ffff0000
  | 0, 4 => 0xff000000ff000000ff000000ff00000000ffffffffffffffffffffffff00000000ffffffffffffffff0000000000000000ffffffff55555555ffffffff00000000ffffffff33333333ffffffff00000000ffffffff0f0f0f0fffffffff00000000ffffffff00ff00ffffffffff00000000ffffffff0000ffffffffffff
  | 0, 5 => 0x555555555555000055555555555500005555000055550000555500005555000033333333333300003333333333330000333300003333000033330000333300000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f000000ff00ff00ff000000ff00ff00ff000000ff0000ffff000000ff0000ffff
  | 0, 6 => 0xff00ff00ff000000ff00ff00ff000000ff000000ff000000ff000000ff000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f00000cccccccccccc0000cccccccccccc0000cccc0000cccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000aaaa
  | 0, 7 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff000000000000ffff0000ffff0000ff000000ff000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff00000000000000000000ffff000000000000ffff00000000
  | 0, 8 => 0xffffffff00000000ffffffff00000000ffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff00000000ffff0000ffff5555ffff5555ffff0000ffff0000ffff3333ffff3333ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffffff0000ffff0000ffff0000ffffffffffff
  | 0, 9 => 0x55005555555555005500555555555500550055005500550055005500550055003f003f003f003f003f003f003f003f0033003333333333003300333333333300330033003300330033003300330033000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f000f000f000f000f0000ffffffffffff0000ffffffffffff
  | 0, 10 => 0xff0000ffff000000ff0000ffff000000ff000000ff000000ff000000ff000000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f000f000f000f000f000cc00cccccccccc00cc00cccccccccc00cc00cc00cc00cc00cc00cc00cc00cc00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa
  | 0, 11 => 0xff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff000000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000000000ff00ff00000000
  | 0, 12 => 0xff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff55ff55ff55ff55ff00ff00ff00ff00ff33ff33ff33ff33ff00ff00ff00ff00ff0fff0fff0fff0fff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000
  | 0, 13 => 0x303030303030303000000000000000000ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffff0000ffff0000ff00ffffffffff00ff00ffffffffff00ff00ffff00ff0000ff00ffff00ff0000ff00ff55ff55ff00ff00ff55ff55ff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ffffffffffffffffff
  | 0, 14 => 0x50f050f050f050f050f050f050f050f0505050505050505050505050505050503ff03ff03ff03ff03ff03ff03ff03ff030333330303333303033333030333330303030303030303ffffffffffffffff0303030303030303333333333333333303030303030303030f0f0f0f0f0f0f0f03030303030303030303030303030303
  | 0, 15 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0f0f000000000f0f00000f0f00000f0f00000f0f00000f000f000f000f000f000f000f000f000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 1, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0000000000000000
  | 1, 1 => 0xf0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0fffff0f0fffff
  | 1, 2 => 0x11111111333333331111111133333333111111111111111111111111111111110fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ff00ff00ff00ff00f0fffff0f0fffff0f0fffff0f0fffff0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
  | 1, 3 => 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a22222222aaaaaaaa22222222aaaaaaaa222222222222222222222222222222221f1f1f1f3f3f3f3f1f1f1f1f3f3f3f3f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f151515151515151515151515151515151133113311331133113311331133113311111111555555551111111155555555
  | 1, 4 => 0x33333030333330303333303033333030333300003333000033330000333300003330333033303330333033303330333033003300330033003300330033003300323232323232323232323232323232323030303030303030f0f0f0f0f0f0f0f03030303030303030303030303030303030303030303030300000000000000000
  | 1, 5 => 0x3333333333333333333300003333000033333333333333333300330033003300333333333333333330303030303030303333333333333333222222222222222233333333333333330000000000000000333333333333000033333333333300003333333330303030333333333030303033333333000000003333333300000000
  | 1, 6 => 0x3333333333333333cccccccccccccccc3333333333333333777777777777777733333333333333333f3f3f3f3f3f3f3f333333333333333333ff33ff33ff33ff33333333333333333333ffff3333ffff333333333333333333333333ffffffff3333333333333333333333333333333333333333333333333333333300000000
  | 1, 7 => 0x3333ffff3333ffff3333ffff3333ffff3333cccc3333cccc3333cccc3333cccc33333f3f33333f3f33333f3f33333f3f33333333ffffffff33333333ffffffff33333333cccccccc33333333cccccccc333333333f3f3f3f333333333f3f3f3f333333333333ffff333333333333ffff3333333333333333ffffffffffffffff
  | 1, 8 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f00000000000000003f003f003f003f003f003f003f003f003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3737373737373737373737373737373733ff33ff33ff33ff33ff33ff33ff33ff33cc33cc33cc33cc33cc33cc33cc33cc333f333f333f333f333f333f333f333f
  | 1, 9 => 0x555055505550555055505550555055505500550055005500550055005500550050f050f050f050f050f050f050f050f05050505050505050505050505050505044cc44cc44cc44cc44cc44cc44cc44cc44444444cccccccc44444444cccccccc444444444444444444444444444444443f3f3f3f3f3f3f3fffffffffffffffff
  | 1, 10 => 0x5555555555555555505050505050505055555555555555554444444444444444555555555555555500000000000000005555555555550000555555555555000055555555550055005555555555005500555555550000000055555555000000005555505055555050555550505555505055550000555500005555000055550000
  | 1, 11 => 0x55555555555555555f5f5f5f5f5f5f5f555555555555555555ff55ff55ff55ff55555555555555555555ffff5555ffff555555555555555555555555ffffffff55555555555555555555555555555555555555555555555555555555000000005555555555555555555500005555000055555555555555555500550055005500
  | 1, 12 => 0x55555f5f55555f5f55555f5f55555f5f55555555ffffffff55555555ffffffff55555555aaaaaaaa55555555aaaaaaaa5555555555ff55ff5555555555ff55ff555555555555ffff555555555555ffff5555555555555555ffffffffffffffff5555555555555555aaaaaaaaaaaaaaaa55555555555555557777777777777777
  | 1, 13 => 0x666666666666666666666666666666665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a55ff55ff55ff55ff55ff55ff55ff55ff55aa55aa55aa55aa55aa55aa55aa55aa555f555f555f555f555f555f555f555f5555ffff5555ffff5555ffff5555ffff5555aaaa5555aaaa5555aaaa5555aaaa
  | 1, 14 => 0x9999999999999999999999999999999988888888888888888888888888888888888888888888888800000000000000008888888800000000888888880000000088880000888800008888000088880000880088008800880088008800880088008080808080808080808080808080808077777777777777777777777777777777
  | 1, 15 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000a0a00000a0a00000a0a00000a0a00000a000a000a000a000a000a000a000a000
  | 2, 0 => 0xaa55aa55aa55aa55aa55aa55aa55aa55aa22aa22aa22aa22aa22aa22aa22aa22aa00ff00aa00ff00aa00ff00aa00ff00aa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa00aa0000000000aa00aa0000000000aa000000aa000000aa000000aa000000
  | 2, 1 => 0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aa00aa00aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0aaa0aaa0aaa0aaa00000000000000000aaa0aaa0aa00aa00aaa0aaa0aa00aa00aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0aa88aa88aa88aa88aa88aa88aa88aa88
  | 2, 2 => 0xaaaaa0a0aaaa0000aaaaa0a0aaaa0000aaaa8888aaaa8888aaaa8888aaaa8888aaaa5555aaaa5555aaaa5555aaaa5555aaaa2222aaaa2222aaaa2222aaaa2222aaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa00000000000000000000aaaa000000000000aaaa000000000000
  | 2, 3 => 0xaaaaaaaa000000000000000000000000aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaa0000aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0aaaaa0a0aaaaa0a00000000000000000
  | 2, 4 => 0xaaaaaaaaaa00aa00aaaaaaaa00000000aaaaaaaaaa00aa00aa00aa00aa00aa00aaaaaaaaaa00aa000000000000000000aaaaaaaaaa000000aaaaaaaaaa000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa00000000aaaaaaaa00000000
  | 2, 5 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaa00000000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaaaaaaaaaa00000000000000000000aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 2, 6 => 0xaaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0
  | 2, 7 => 0xaaaaaaaaaaaaaaaaa0a00000a0a00000aaaaaaaaaaaaaaaaa000a000a000a000aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa8888888800000000aaaaaaaaaaaaaaaa8888000088880000aaaaaaaaaaaaaaaa8800880088008800aaaaaaaaaaaaaaaa8080808080808080aaaaaaaaaaaaaaaa5555555555555555
  | 2, 8 => 0xaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaaaaaaaaaaaaaaaaa88aa88aa88aa88aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa0000000000aaaaaaaaaaaaaaaaaa000000aa000000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa0a0a0a000000000
  | 2, 9 => 0xaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaa88888888aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa000000000000
  | 2, 10 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00
  | 2, 11 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee
  | 2, 12 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaafaaafaaafaaafaaafaaafaaafaaafaaaaffffaaaaffffaaaaffffaaaaffffaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaaffffffffaaaaaaaaffffffff
  | 2, 13 => 0xc000c000c000c000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbbbbb33333333bb33bb33bb33bb33bb33bb33bb33bb33afafafafafafafafafafafafafafafafafafafafaaaaaaaaafafafafaaaaaaaaaf0faf0faf0faf0faf0faf0faf0faf0faaffaaffaaffaaffaaffaaffaaffaaff
  | 2, 14 => 0xc0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c0c0c0c0c0c0c0c00000c0c00000c0c0c0c0c0c0c0c0c000c000c000c000c0c0c0c0c0c0c0c08080808080808080c0c0c0c0c0c0c0c00000000000000000c0c0c0c0c0c00000c0c0c0c0c0c00000c0c0c0c000000000c0c0c0c000000000c0c00000c0c00000c0c00000c0c00000
  | 2, 15 => 0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0ffffffffffffffffc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ccccccccccccccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 3, 0 => 0xc8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0c8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
  | 3, 1 => 0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000000000000000cc00cc0000000000cc00cc0000000000cc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0c8c8c8c8c8c8c8c88888888888888888c8c8c8c8c8c8c8c80000000000000000
  | 3, 2 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00cc00cc00ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0ccc0ccc0ccc0ccc00000000000000000ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0cc88cc88cc88cc88cc88cc88cc88cc88cc33cc33cc33cc33cc33cc33cc33cc33
  | 3, 3 => 0xcccc8888cccc8888cccc8888cccc8888cccc4444cccc4444cccc4444cccc4444cccc3333cccc3333cccc3333cccc3333cccc00cccccc00cccccc00cccccc00cccccc0000cccc0000cccc0000cccc0000cccc0000cccc00000000000000000000cccc000000000000cccc000000000000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8
  | 3, 4 => 0xcccccc00cccccc00cccccc00cccccc00ccccc8c8ccccc8c8ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc0000cccc0000ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0ccccc0c0ccccc0c00000000000000000ccccc0c0cccc0000ccccc0c0cccc0000ccccc0c0c0c0c0c0ccccc0c0c0c0c0c0
  | 3, 5 => 0xccccccccc0c0c0c0c0c0c0c0c0c0c0c0ccccccccc0c0c0c00000000000000000ccccccccc0c00000ccccccccc0c00000cccccccc88888888cccccccc88888888cccccccc33333333cccccccc33333333cccccccc00000000cccccccc00000000cccccccc000000000000000000000000ccccccc0ccccccc0ccccccc0ccccccc0
  | 3, 6 => 0xcccccccccccc0000cccccccc00000000cccccccccccc0000cccc0000cccc0000cccccccccccc00000000000000000000ccccccccccc0ccc0ccccccccccc0ccc0cccccccccc00cc00cccccccccc00cc00ccccccccc8c8c8c8ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc00000000
  | 3, 7 => 0xcccccccccccccccc00cc00cc00cc00cccccccccccccccccc0000cccc0000cccccccccccccccccccc00000000cccccccccccccccccccccccc0000000000000000cccccccccccccc00cccccccccccccc00ccccccccccccc0c0ccccccccccccc0c0cccccccccccc8888cccccccccccc8888cccccccccccc0000cccccccccccc0000
  | 3, 8 => 0xcccccccccccccccc8888888888888888cccccccccccccccc8888888800000000cccccccccccccccc8888000088880000cccccccccccccccc8800880088008800cccccccccccccccc8080808080808080cccccccccccccccc4444444444444444cccccccccccccccc3333333333333333cccccccccccccccc0c0c0c0c0c0c0c0c
  | 3, 9 => 0xcccccccccccccccccc00cc00cc00cc00cccccccccccccccccc00cc0000000000cccccccccccccccccc000000cc000000ccccccccccccccccc8c8c8c8c8c8c8c8ccccccccccccccccc0c0c0c0c0c0c0c0ccccccccccccccccc0c0c0c000000000ccccccccccccccccc0c00000c0c00000ccccccccccccccccc000c000c000c000
  | 3, 10 => 0xcccccccccccccccccccccccc00000000cccccccccccccccccccccc00cccccc00ccccccccccccccccccccc0c0ccccc0c0cccccccccccccccccccc8888cccc8888cccccccccccccccccccc0000cccc0000cccccccccccccccccccc000000000000ccccccccccccccccccc0ccc0ccc0ccc0cccccccccccccccccc88cc88cc88cc88
  | 3, 11 => 0xccccccccccccccccccffccffccffccffccccccccccccccccccccffffccccffffccccccccccccccccccccccccffffffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000cccccccccccccccccccccccccc00cc00ccccccccccccccccccccccccc0c0c0c0cccccccccccccccccccccccc88888888
  | 3, 12 => 0xccccccccccccccccffffffffffffffffccccccccccccccccffffffffccccccccccccccccccccccccffffccccffffccccccccccccccccccccffccffccffccffccccccccccccccccccfcfcfcfcfcfcfcfccccccccccccccccceeeeeeeeeeeeeeeeccccccccccccccccddddddddddddddddcccccccccccccccccfcfcfcfcfcfcfcf
  | 3, 13 => 0xcccfcccfcccfcccfcccfcccfcccfcccfccccffffccccffffccccffffccccffffccccffccccccffccccccffccccccffcccccceeeecccceeeecccceeeecccceeeecccccfcfcccccfcfcccccfcfcccccfcfccccccccffffffffccccccccffffffffcccccccccfcfcfcfcccccccccfcfcfcfccccccccccccffffccccccccccccffff
  | 3, 14 => 0xcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcf0000000000000000cfcfcfcfcccccccccfcfcfcfcccccccccfcfcccccfcfcccccfcfcccccfcfcccccfcccfcccfcccfcccfcccfcccfcccfcccececececececececececececececececdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdccffccffccffccffccffccffccffccff
  | 3, 15 => 0xe0e0e0e0c0c0c0c00000000000000000e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0dddddddddddddddddddddddddddddddddddddddd55555555dddddddd55555555d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccccccccccccc
  | 4, 0 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0e0e0e0e0e0e0e0e00000000000000000e0e0e0e0e0c0e0c0e0e0e0e0e0c0e0c0e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0c0c0c0c0c0c0c0c0e0e0e0e0c0c0c0c0a0a0a0a000000000
  | 4, 1 => 0xeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaaeaeae0e0eaeae0e0eaeae0e0eaeae0e0eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeae0eae0eae0eae0eae0eae0eae0eae0eae0eae0eac0eac0eae0eae0eac0eac0eac0eac0eac0eac0eac0eac0eac0eac0eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa
  | 4, 2 => 0xececececececececececececececececececececccccccccececececcccccccceccceccceccceccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0eaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaeaeaeaeaeaeaeaea0000000000000000eaeaeaeaeac0eac0eaeaeaeaeac0eac0
  | 4, 3 => 0xeecceecceecceecccccccccccccccccceecceecceecceeccaa00aa00aa00aa00eecceecceecceecc0000000000000000eecceecccccccccceecceecccccccccceecccccceecccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaaee00ee00ee00ee00ee00ee00ee00ee00
  | 4, 4 => 0xeeeeeeeeaaaaaaaa0000000000000000eeeeeeee00000000eeeeeeee00000000eeeecccceeeecccceeeecccceeeecccceeeecccccccccccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000eeee0000eecceecceecceecceecceecceecceecc
  | 4, 5 => 0xeeeeeeeeeaeaeaeaeeeeeeeeeaeaeaeaeeeeeeeecccccccceeeeeeeecccccccceeeeeeeecccccccccccccccccccccccceeeeeeeeccccccccaaaaaaaa00000000eeeeeeeecccccccc0000000000000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaacccccccc00000000eeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaa
  | 4, 6 => 0xf000f000f000f0000000000000000000f000f00000000000f000f00000000000f0000000f0000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeeeecceecceeeeeeeeeecceecc
  | 4, 7 => 0xf0f0000000000000f0f0000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0c0c0c0c0f0e0f0e0c0c0c0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff00ff00ff00ff00ff000f000f000f000f000f000f000f000
  | 4, 8 => 0xf0f0e0e0c0c0c0c0f0f0e0e0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f000f0f0f000f0f0f000f0f0f000f0f0f00000f0f00000f0f00000f0f00000f0f00000f0f000000000000000000000
  | 4, 9 => 0xf0f0f0f0c0c0c0c00000000000000000f0f0f0f0c0c00000f0f0f0f0c0c00000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000000000000f0f0f000f0f0f000f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
  | 4, 10 => 0xf0f0f0f0f0f00000f0f00000f0f00000f0f0f0f0f0f000000000000000000000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0
  | 4, 11 => 0xf0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f000f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f000000000
  | 4, 12 => 0xf0f0f0f0f0f0f0f0a0a0a0a000000000f0f0f0f0f0f0f0f0a0a00000a0a00000f0f0f0f0f0f0f0f0a000a000a000a000f0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f05050505050505050f0f0f0f0f0f0f0f03030303030303030f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f000f000f000f000f0
  | 4, 13 => 0xf0f0f0f0f0f0f0f0f000f00000000000f0f0f0f0f0f0f0f0f0000000f0000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0c0c0c0c000000000f0f0f0f0f0f0f0f0c0c00000c0c00000f0f0f0f0f0f0f0f0c000c000c000c000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 4, 14 => 0xf0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0000000000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f000f000f000f000
  | 4, 15 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 5, 0 => 0xf0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fafafafafafafafaf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 5, 1 => 0xf1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fff0fff0fff0fff0f0fffff0f0fffff0f0fffff0f0fffff0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff
  | 5, 2 => 0xfaaafaaaaaaaaaaafaaafaaaaaaaaaaafa00fa00fa00fa00fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
  | 5, 3 => 0xfafa0000fafa0000fafa0000fafa0000faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0f0f0f0f0f0f0f0f0faf0faf0faf0faf0aa00aa00aa00aa00faf0faf0faf0faf00000000000000000faf0faf0f0f0f0f0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaafaaafaaa
  | 5, 4 => 0xfafafafafafafafa0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaaaaaaaaafafafafaaaaaaaaafafafafa00000000fafafafa00000000fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaaaaaaafafaaaaaaaaaaaaa
  | 5, 5 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0fcccfcccfcccfcccfcccfcccfcccfcccfcccfcccccccccccfcccfcccccccccccfc00fc00fc00fc00fc00fc00fc00fc00fafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaa
  | 5, 6 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfc00000000fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccfcfcccccfcfcccccccccccccfcfcccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000
  | 5, 7 => 0xff000000ff000000ff000000ff000000ff000000ff0000000000000000000000ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefefcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcccccccccccccccccfcfcfcfcfcfcfcfc0000000000000000
  | 5, 8 => 0xff00ff00aa000000ff00ff00aa000000ff00ff0000ff00ffff00ff0000ff00ffff00ff0000000000ff00ff0000000000ff00ff00000000000000000000000000ff00f000ff00f000ff00f000ff00f000ff00cc00ff00cc00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff00aa00ff0000ffff0000ffff0000ffff0000ff
  | 5, 9 => 0xff00ff00fa00fa00ff00ff00fa00fa00ff00ff00f000f000ff00ff00f000f000ff00ff00ee00ee00ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000000000ff00ff00aa00aa00aa00aa00aa00aa00ff00ff00aa00aa000000000000000000
  | 5, 10 => 0xff00ff00ff00ff000000000000000000ff00ff00ff00f000ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff00aa00ff00ff00ff000000ff00ff00ff000000ff00ff00ff000000ff00ff0000000000ff00ff00ff000000ff000000ff000000ff00ff00ff0000000000000000000000
  | 5, 11 => 0xff00ff00ff00ff00a000a000a000a000ff00ff00ff00ff008800880088008800ff00ff00ff00ff005500550055005500ff00ff00ff00ff003300330033003300ff00ff00ff00ff000f000f000f000f00ff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff000000ff000000ff00ff00ff00ff00ff0000000000ff00ff00
  | 5, 12 => 0xff00ff00ff00ff00ee00ee00ee00ee00ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00cc00cc0000000000ff00ff00ff00ff00cc000000cc000000ff00ff00ff00ff00c000c000c000c000ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff00aa00aa0000000000ff00ff00ff00ff00aa000000aa000000
  | 5, 13 => 0xff00ff00ff00ff00ff00aa00ff00aa00ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00ff00000000000000ff00ff00ff00ff00fc00fc00fc00fc00ff00ff00ff00ff00fa00fa00fa00fa00ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00f000f00000000000ff00ff00ff00ff00f0000000f0000000
  | 5, 14 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00ff00ff00f000f000ff00ff00ff00ff00ff00ff00cc00cc00ff00ff00ff00ff00ff00ff00aa00aa00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff00f000ff00f000ff00ff00ff00ff00ff00cc00ff00cc00
  | 5, 15 => 0xff00ff00ff00ff00fff0fff0fff0fff0ff00ff00ff00ff00ffccffccffccffccff00ff00ff00ff00ffaaffaaffaaffaaff00ff00ff00ff00ff55ff55ff55ff55ff00ff00ff00ff00ff33ff33ff33ff33ff00ff00ff00ff00ff0fff0fff0fff0fff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ff00ffffffff
  | 6, 0 => 0xff00ffffff00ffffff00ffffff00ffffff00ffff0000ffffff00ffff0000ffffff00ff00ffffffffff00ff00ffffffffff00ff00ff55ff55ff00ff00ff55ff55ff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ffffff00ffffff00
  | 6, 1 => 0xff80ff80ff80ff80ff80ff80ff80ff80ff55ff55ff55ff55ff55ff55ff55ff55ff55ff5555555555ff55ff5555555555ff55ff00ff55ff00ff55ff00ff55ff00ff33ff33ff33ff33ff33ff33ff33ff33ff33ff3333333333ff33ff3333333333ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f
  | 6, 2 => 0xffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ffa0ff00ff00ff88ff88ff88ff88ff88ff88ff88ff88
  | 6, 3 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaff00ff0000000000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaaaaaaaaa0000000000000000ffaaffaa00000000ffaaffaa00000000
  | 6, 4 => 0xffc0ffc0ffc0ffc00000000000000000ffc0ffc0ff00ff00ffc0ffc0ff00ff00ffc0ffc0eac0eac0ffc0ffc0eac0eac0ffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0ffc0ff00ffc0ff00ffc0ff00ffc0ff00ffc00000ffc00000ffc00000ffc00000ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00
  | 6, 5 => 0xffccff00ffccff00ffccff00ffccff00ffccff00ff00ff00ffccff00ff00ff00ffccccccffccccccffccccccffccccccffccccccccccccccffccccccccccccccffcc0000ffcc0000ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff00ff00ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c0
  | 6, 6 => 0xffccffccffccffcc0000000000000000ffccffccff00ff00ffccffccff00ff00ffccffcceecceeccffccffcceecceeccffccffccccccccccffccffccccccccccffccffccccccccccff00ff0000000000ffccffccccccccccccccccccccccccccffccffcccccccccc0000000000000000ffccffcc00000000ffccffcc00000000
  | 6, 7 => 0xffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeccccccccffeeffeeccccccccffeeffeeaaaaaaaaffeeffeeaaaaaaaaffe0ffe0ffc0ffc0ffe0ffe0ffc0ffc0ffe0ffe0eac0eac0ffe0ffe0eac0eac0ffccffccffccffccffccffccffccffccffccffccffccffccff00ff00ff00ff00ffccffccffccffcccccccccccccccccc
  | 6, 8 => 0xfff0fff0f0f0f0f00000000000000000fff0fff000000000fff0fff000000000fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff000000fff0f0f0ff000000fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff00000fff00000fff00000fff00000
  | 6, 9 => 0xfff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff00000000000000000fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0faf0faf0fff0fff0faf0faf0fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0ff00ff0000000000fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0
  | 6, 10 => 0xffff0000cccc0000ffff0000cccc0000ffff0000aaaa0000ffff0000aaaa0000ffff00000000ffffffff00000000ffffffff000000000000ffff000000000000ffff0000000000000000000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffafffafffafffafffafffafffafffafff0fff0fff0fff0fff0fff0fff0fff0
  | 6, 11 => 0xffff0000ffff000000000000ffff0000ffff0000ffff00000000000000000000ffff0000fff00000ffff0000fff00000ffff0000ffcc0000ffff0000ffcc0000ffff0000ff000000ffff0000ff000000ffff0000fafa0000ffff0000fafa0000ffff0000f0f00000ffff0000f0f00000ffff0000eeee0000ffff0000eeee0000
  | 6, 12 => 0xffff0000ffff0000aa000000aa000000ffff0000ffff0000a0a00000a0a00000ffff0000ffff00008888000088880000ffff0000ffff00005555000055550000ffff0000ffff00003333000033330000ffff0000ffff00000f0f00000f0f0000ffff0000ffff000000ff000000ff0000ffff0000ffff00000000ffff0000ffff
  | 6, 13 => 0xffff0000ffff0000f0000000f0000000ffff0000ffff0000eeee0000eeee0000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000cccc000000000000ffff0000ffff0000cc000000cc000000ffff0000ffff0000c0c00000c0c00000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000aaaa000000000000
  | 6, 14 => 0xffff0000ffff0000ffcc0000ffcc0000ffff0000ffff0000ffaa0000ffaa0000ffff0000ffff0000ff000000ff000000ffff0000ffff0000ff00000000000000ffff0000ffff0000fcfc0000fcfc0000ffff0000ffff0000fafa0000fafa0000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000f0f0000000000000
  | 6, 15 => 0xffff0000ffff0000ffff0000ffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff000000ffff0000ffff0000ffff0000f0f00000ffff0000ffff0000ffff0000cccc0000ffff0000ffff0000ffff0000aaaa0000ffff0000ffff0000ffff000000000000ffff0000ffff0000fff00000fff00000
  | 7, 0 => 0xffff0000ffff0000ffffff00ffffff00ffff0000ffff0000fffff0f0fffff0f0ffff0000ffff0000ffffccccffffccccffff0000ffff0000ffffaaaaffffaaaaffff0000ffff0000ffff5555ffff5555ffff0000ffff0000ffff3333ffff3333ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ff
  | 7, 1 => 0xffff333333333333ffff333333333333ffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ffffff00ffffff00ff00ff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffffffffffff0000ffff0000ffffffffffffffffffff0000ffff0000ffffffffffff0000
  | 7, 2 => 0xffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffff0000ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa0a0ffff0000ffff8888ffff8888ffff8888ffff8888ffff5555ffff5555ffff5555ffff5555ffff555555555555ffff555555555555ffff3333ffff3333ffff3333ffff3333
  | 7, 3 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000ffffaaaaffff0000ffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff000000000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaaaaaaaaa0000000000000000ffffaaaa00000000ffffaaaa00000000
  | 7, 4 => 0xffffcccc00000000ffffcccc00000000ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffff0000ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc0c0ffff0000ffffc0c0c0c0c0c0ffffc0c0c0c0c0c0ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000
  | 7, 5 => 0xffffccccffffccccffff0000ffff0000ffffccccffffccccccccccccccccccccffffccccffffcccc0000000000000000ffffccccffff0000ffffccccffff0000ffffccccccccccccffffccccccccccccffffccccccccccccffff000000000000ffffccccccccccccccccccccccccccccffffcccccccccccc0000000000000000
  | 7, 6 => 0xfffff0f0f0f0f0f00000000000000000fffff0f000000000fffff0f000000000fffff000fffff000fffff000fffff000fffff000ffff0000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeccccccccffffeeeeccccccccffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffccccffffccccffffccccffffcccc
  | 7, 7 => 0xfffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffff0f0ffff0000fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff000000000000fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 7, 8 => 0xffffff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ffff000000000000ffffff00ff00ff00ff00ff00ff00ff00ffffff00ff00ff000000000000000000ffffff00aa00aa00ffffff00aa00aa00ffffff0000000000ffffff0000000000fffffcfcfffffcfcfffffcfcfffffcfcfffffafafffffafafffffafafffffafa
  | 7, 9 => 0xffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00ffffff00ffffff000000000000000000ffffff00ffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000ffffff00ffff0000ff00ff0000000000ffffff00ffff00000000000000000000
  | 7, 10 => 0xfffffff0f0f0f0f0fffffff0f0f0f0f0fffffff000000000fffffff000000000ffffffccffffffccffffffccffffffccffffffccccccccccffffffccccccccccffffffc0ffffffc0ffffffc0ffffffc0ffffffc0c0c0c0c0ffffffc0c0c0c0c0ffffffaaffffffaaffffffaaffffffaaffffffaaaaaaaaaaffffffaaaaaaaaaa
  | 7, 11 => 0xffffffff000000003333333300000000ffffffff000000000f0f0f0f00000000ffffffff0000000000ff00ff00000000ffffffff000000000000ffff00000000ffffffff0000000000000000ffffffffffffffff000000000000000000000000fffffff0fffffff0fffffff0fffffff0fffffff0fffffff00000000000000000
  | 7, 12 => 0xffffffff00000000cc00cc0000000000ffffffff00000000c0c0c0c000000000ffffffff00000000aaaaaaaa00000000ffffffff00000000aaaa000000000000ffffffff00000000aa00aa0000000000ffffffff00000000a0a0a0a000000000ffffffff000000008888888800000000ffffffff000000005555555500000000
  | 7, 13 => 0xffffffff00000000fcfcfcfc00000000ffffffff00000000fafafafa00000000ffffffff00000000f0f0f0f000000000ffffffff00000000f0f0000000000000ffffffff00000000f000f00000000000ffffffff00000000eeeeeeee00000000ffffffff00000000cccccccc00000000ffffffff00000000cccc000000000000
  | 7, 14 => 0xffffffff00000000ffffcccc00000000ffffffff00000000ffffaaaa00000000ffffffff00000000ffff000000000000ffffffff00000000fff0fff000000000ffffffff00000000ffccffcc00000000ffffffff00000000ffaaffaa00000000ffffffff00000000ff00ff0000000000ffffffff00000000ff00000000000000
  | 7, 15 => 0xffffffff00000000ffffffff55555555ffffffff00000000ffffffff33333333ffffffff00000000ffffffff0f0f0f0fffffffff00000000ffffffff00ff00ffffffffff00000000ffffffff0000ffffffffffff00000000ffffffff00000000ffffffff00000000ffffff0000000000ffffffff00000000fffff0f000000000
  | 8, 0 => 0xffffffff00ff00ffffffffff00ff00ffffffffff0000ffffffffffff0000ffffffffffff00000000ffffffffffffffffffffffff00000000ffffffffffff0000ffffffff00000000ffffffffff00ff00ffffffff00000000fffffffff0f0f0f0ffffffff00000000ffffffffccccccccffffffff00000000ffffffffaaaaaaaa
  | 8, 1 => 0xffffffffaaaa0000ffffffffaaaa0000ffffffffaa00aa00ffffffffaa00aa00ffffffffaa000000ffffffffaa000000ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff88888888ffffffff88888888ffffffff55555555ffffffff55555555ffffffff33333333ffffffff33333333ffffffff0f0f0f0fffffffff0f0f0f0f
  | 8, 2 => 0xffffffffcccc0000ffffffffcccc0000ffffffffcc00cc00ffffffffcc00cc00ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc0c00000ffffffffc0c00000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaa0000000000000000
  | 8, 3 => 0xfffffffff0f00000fffffffff0f00000fffffffff000f000fffffffff000f000ffffffffeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeee0000000000000000ffffffffccccccccffffffffccccccccffffffffccccccccffffffff00000000ffffffffccccccccccccccccccccccccffffffffcccccccc0000000000000000
  | 8, 4 => 0xffffffffff000000ffffffffff000000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffafafafafffffffffafafafafffffffffafafafa0000000000000000fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000
  | 8, 5 => 0xfffffffffff0fff00000000000000000ffffffffffccffccffffffffffccffccffffffffffccffcc0000000000000000ffffffffffaaffaaffffffffffaaffaaffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff000000000000000000
  | 8, 6 => 0xffffffffffffcccc0000000000000000ffffffffffffaaaaffffffffffffaaaaffffffffffffaaaa0000000000000000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffffff0000ffff0000ffff0000ffffffffffff00000000000000000000fffffffffff0fff0fffffffffff0fff0
  | 8, 7 => 0xffffffffffffffff00000000ffffffffffffffffffffffff000000000000ffffffffffffffffffff0000000000000000ffffffffffffff00ffffffffffffff00ffffffffffffff000000000000000000fffffffffffff0f0fffffffffffff0f0fffffffffffff0f00000000000000000ffffffffffffccccffffffffffffcccc
  | 8, 8 => 0xffffffffffffffffaa00aa00aa00aa00ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff5555555555555555ffffffffffffffff3333333333333333ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff00ff00ff00ff00ffffffffffffffffff0000ffff0000ffff
  | 8, 9 => 0xffffffffffffffffccccccccccccccccffffffffffffffffcccccccc00000000ffffffffffffffffcccc0000cccc0000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaaa0000aaaa0000
  | 8, 10 => 0xffffffffffffffffff000000ff000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffffafafafafafafafafffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f000000000fffffffffffffffff0f00000f0f00000fffffffffffffffff000f000f000f000ffffffffffffffffeeeeeeeeeeeeeeee
  | 8, 11 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffffffffffff0000ffff0000ffffffffffffffffffff000000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffccffccffccffccffffffffffffffffffaaffaaffaaffaaffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff0000000000
  | 8, 12 => 0xffffffffffffffffffffffffff00ff00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffccccccccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffff00000000ffffffffffffffffffffff00ffffff00fffffffffffffffffffff0f0fffff0f0ffffffffffffffffffffccccffffcccc
  | 8, 13 => 0xffffffffffffffffffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x87afe9bf33b4
  | 5, 0, 0 => 0x7b4d797b978232af69af2f74025495ed35e5ee808a92bda6fcca93ea11587afe9bf33c428af69af2f72f043961ebfa6fcc4904ac31774ead7b952587afe9bf32a41aaf69af2f72f046d61ebfa6fcc947e2bda6fcc9d3ea1457b4d799527d428b0f5fd37e65482d618ba25ee9f4a92c3d7f4df965a025
  | 5, 0, 1 => 0x218bc77389f4ee2c3d7f4df97ba0a5
  | 6, 0, 0 => 0xf69bf2d74ba5e0a93000840d797ba4b3b854980043d7f4df97b978230c00218b545ee770a90866000d797ba5d3b85481330007b4df97ba5d2e64c980043d7f4df99527d424c001ed35e5ee81cee1526000f69bcaf74fa5e0a930007b4df97ba5d3b853580043d7f4df97b98b21cc001ed37e5ee9f4990b86000fe9bf27d3b854833b0007b4dc57ba5d3b85498004296bcb113e9dc2a4c001ed35e664bdd3e9526
  | 6, 0, 1 => 0xfc5bf2d74fa73ca9300087afe9bf3274fa8518003e96fcb993e9bc2a4c001fd2d74ba770a90466000fe9bf2f74fa7709c30007ead796ba7d3b85498003da6bcbdd3e9d32a4c001f2b7e5ee9f4e393260010f5fd35e6549f50a300087afe9bf2f72f04798003da5ee9f4ee0db08cc001ed37e5ae9f4de15260010f5fd37e61e9f50a30007b4d797ba7d3465498003fa6fcbdcfb15211ac001ed35e5ae9f4a90b16
  | 6, 0, 2 => 0x10f5aaaf74fa770a9300087afe9bf2f74025498003da6fcb5d3e952170c0021ebfa7969f4ee12860010f5fd37e5ee5e086300087afe9bf2f74fa8418003da6f2bdd2e9dc2a4c001ed35e694bdcee1526000f69af27d37854830b0007b4d797ba7d3b84b980035e5ee9f4ee15204cc001ed37e5ee9f4b99326000f69bf2f24fa6f0a930007b4df97ba5d3b84c98003da6bcb5cee15210cc0021ebfa6fcca13ea146
  | 6, 0, 3 => 0xf69af2f74fa36c58b0007b4d79a82383b854980043d7f4df97ba032a4c0021eb7e5ee5e07e81f6000f69d5b5e5ee9f4a930007b4d797ba7d36c54980043d7f4df994a7d428c0021ec3478ee713e9dc6000fe9af2d74e0770a930007b4d793e9782a418580043d6fcb193e9dc2a4c001ed37e5eea9cee0fc60010f5fd37e5ee80c9430007d8d797ba7d3b854980043d7f4df965a7d45cc001ed37e5ae974b99526
  | 6, 0, 4 => 0x10f5fd37e5ee81c8430007cadf97ba683b84c98003da6bcbdcee0db10cc001ed37e5ae9f4b99526000f69bf2d74ba770a9300087afe9bf2f74165e180043d82adf99524b2a4c001fab5e5ee9f4ee0db60010f5fd37e5ee5e08cb00087adf99527d42807d80043d7f4df9952072a4c001fd35e5ae974a90b16000f69af2f74fa770a0b000850d7962a7d3b85498003da6bcbdd3e9b72a4c001ed3795ee9f4ee1526
  | 6, 0, 5 => 0xfe9bf2f740454806b00087b0ade5b1c4fa7718003da778df97b9782a4c00218b535ee9f4ee1526000fe9ec37e5ee5e0a930007b4d797ba7d34a5498003da6bcbdd3e9972a4c001ed35e4ba770a9061687afe9e1b7e4fa770a938007b4df97925d3b85498003da6bcbdd3e9dc21cc001ed37e5ee9f5188f66000f69af2f74fa770a2b00087adf93e9dc2a41ad8003da752d797ba7d2a4c001fd35e69a8e0ee1526
  | 6, 0, 6 => 0x10c5aa2f74fa7709930007b4d793e9dc2a418580043d7f4df9a833a428c0021ebfa6fcbdcbc10f60010f609b7e5ee80890300087afe9bf2f72f042d8003da6bcbb93e9dc2a4c001ed35e5ee9f4ee0d56000f69bf2f73784c84330005ee9f4ee15208c0998003fa6bcb5d3a1dc2a4c0021ebfa6549f50a03f60010f5fd37e5ee9f47bb3da6bcbdd3e9dc2a41c1c003da6fcba92e9dc2a4c001ed35e5ee9f50a1786
  | 6, 0, 7 => 0xf69e62bf4fa770a930007b4d797ba5d37854980043d7f4df97ba0b3b8c0021ebfa6fcc854f2206000fe9e237e4ba770a930007b4e7d7ba7d3b84458003fa6c0bdd3e9dc2a4c001ed3bf6bcbdcbc15260010f5fd37e4fa85026b000862d516827d3b85498003da6bcbdd3ea2d2a4c0021eb7e5ee9f4a90bb60010f5fd37e5ae5e087300087afe9af2f72f046d80043d7f4e517b9782a4c0021ebfa6fcbdcbc1176
  | 6, 0, 8 => 0xfe9bf2f74c2770a930007b4df97ba7d43a54980043d7f4df93e9dc20ec001af2f74fa5485882660010f5fd37e472770a9300087afe9bf2f74123f18003f56bcbdd3e9d32a4c001ed37e5ee974990b16000f91af2f74fa770a9300087af69bf32a4fa8518003f16bcb5d3e9dc2a4c001ed35e5ae9f4ee1326000f69af2f74fa54850b0007f4eddbf2d73b85498003fa6bcb5d3e9bc264c00218b545a69f4ee1526
  | 6, 0, 9 => 0xd797b9dc2a42181330007b4d798127d3b85498003fa6bcbb92e9dc2a4c0021ebfa6fcbdca909c6000f69af2f74fa6f0a93000862d516ba7d3b85498003da6bcbdd3ea143b8c001fd37e5ee974bd9526000f69af2f74fa8a0ee30007b4d797ba7d36254980043d868e897ba7d2a4c001ed35e5ee974bc1526000f69b4af74fa7709930007b4d797ba7d36a5498003da6fcb5cde15210cc0021ebfa5ee9f4ee1156
  | 6, 0, 10 => 0x10f5fd37e696cd4a930007b4df96ba703b85498003da6bcbdd3e9782a4c001ed3795ee9f4a90b16000f69cd35e5ee9f4ee30007b4d797ba7d4405498003da6bcbdd551dc1f8c001fd37e5ee9f4ee0e16000f69bf2f74f0770a6b00087afe9dfb7e6548518003da6bcc853e9dc206c0021ebfa6fcc853ea096000fe97ba7d3b854822b00087adf97b97823607d8003da6bcbdd3e9dc292c001ed3ba6bcbdcee1526
  | 6, 0, 11 => 0x10f5fd37e5ee834bc300087afe9bf1782361858003da75cbdd3e99a2a4c001ed3795ee770a90866000fe9af2d74ba7709930007b4db57ba7d3785498003da6fcb5d2e952162c001ed27d3b8548308466000f69af2f74ba5cca930007f4f315fa5d3b854980043d7f4df965a073b8d0f5fd37e5ee9f4c195270010a1bf2c54fa6f0a930007b4d797ba7d3f25498003da6bcbdd3e952170c001ed39e5ee9f4ee1126
  | 6, 0, 12 => 0x10f5fd37e5ee80899300087afe9bf2f72f03f58003da6bcbdd2e9dc2a4c00218bfa78e9f4ee15260010f6073cb4fa770a930007cad797ba7d3b84c98003da6f2bdd3c1dc2a4c00218b545ee9f4ee0db6000fe9bf2f73b85484630007b4df97ba783b84c98003da6fcd351c1dc2a4c0021ebfa6fcbdd3e8ef6000f69bf2f7536770a930007b4d797ba503b854980043d7f4bdcbc11b07ec0021ebfa6fcca92ea146
  | 6, 0, 13 => 0xfd5af2ee4fa770a930007b4d793e95216218580043d7f4bdcbf15207ec001ed35e5ae9f4ee0db6001061bf2f74fa6a89930007b4d797ba7d3b83898003da6bcd217b9dc2a4c001ed3ad5ee9f4cd9526000f69e4af74fa770a9300087afe9bf32a4fa85180043d6fcbdd3e9dc242c001ed35e5cc9f4ee1526000f69dc35e5ee770a9300087afe9bf2f73fe5498003da6bcbdd3e9732a4c001ed2f74fa770a90406
  | 6, 0, 14 => 0xf69af31c5ee9f4ee30007b4ef17ba413b85498003da6bc770a90860c2c001ed35e5ee9f4a90c76000f69bf2d74f0770a930007b4df97ba5d3b85058003da6fccdd3e98f2a4c0021ebda6fcbdcbc11b60010a1bf2c54ba770a930007b4d797ba7d3b85498003f56bc9f4ee1520c2c0021ec15746bdd3e9526000f69bf2f74fa75ca6b00087afe9bf2f72f04358003da5ee9f4de15208cc001ed35e5ee9f4ee1286
  | 6, 0, 15 => 0x10f5fd37e5ee5cc86b0007b4de57ba7d3ae5498003da6fcc9d3e9782a4c001f8b7e5ae9f4de1526000f69bf2f74fa75c9930007b4d797ba7d4547718003da6fcb5d3e9bc264c001ed35e6549f4bc1526000fe9bf2f74fa5485bb00087afe9bf2d740454980043d6fcbdd261dc2a4c001ed35e4fa770a905b6000f69bf2f24f0770a9300087afe9af2f72f04398003da5ee9f4bc15208cd0f5fd3cb5ee92cbc1527
  | 6, 1, 0 => 0xfb5b8af74ba770a930007b4d793e9dc2a41a18003da6bcb2d3e9dc2a4c001fab5e5ee9f4de15260010f5fd37e5ee8049930007f4d796ba5d3b836d80043d7f4df99527d134c001ed3755ae9f4ee1526000fc1af2f74fa770a9300087af59bf2f72f0549a1ebfa7a4df97ba7d2a4e001ed3795ee9f4ee14d6000d797ba7d3b84c8133000830df96ba7d3545498003da77abdd201dc2a4c001fd37e5ee974fb1526
  | 6, 1, 1 => 0xf69bcaf74fa7709930007d2df97ba7d3784f58003da6bcbdd3e9b82a4c001ed37e5ee9f4e393260010c5aa2f74fa77097300087afe9bf27d2a43058003da6bcce93e98f2a4c001ed35e5ee6f0a90866000f69af3505ee5e0a930007d2df97ba7d3784c98003f56bcbdd3e9dc292c001ed2f74ba770a90466000f69b42f74fa770a930007b4e71af2f74fa77180043d7f4bdd219dc2a4c0021ec14748bdd3e9526
  | 6, 1, 2 => 0xf69bf2d74ba7709930007b4bdd3e9dc2a411980043d6fcbdcee152120c001ed3c76bc9f4ee1526000f69af2f72f054843300087adf97ba7d35654980043d828df97ba7d428c0021ec34774ead7b9526000df97ba7d3b854812b0007b4df96ba7d3ae54980043d7f4df93e9902a4c001fd35e69abdcbc15260010f5bf2f72f04380fb00087afe9bf2f740436d8003f56bcbdd3e9782a4c001ed35e5ee958ee1526
  | 6, 1, 3 => 0xf69af2f74fa7708cb0007b4f355f27d3b8549800431756d517ba7d2a4c001ed35e5ee9c0ee15260010f5fd37e6245e081b0007b4d797ba7d3b849980043d7f4df97b978236c001ed37e5e49f4eb9526000fc5bf2d74ba770a930007b4d799527d3b85498003ed6fcbdd2e9dc264c0021eaf74fa770a90476001041af2f74fa7709030006bcb5d3e9dc2a40998003da6bcbdcfc95210cc001fd35e5dc9d0ee1526
  | 6, 1, 4 => 0x10f5fd2f72f04381fb0007b4df97327d37854980043d7f4df8bc10e0c2c0021ebfa6fcbdd011036000fa5bf2d74fa6f0a9300087afe9bf2f73b83f980043d7f4df9a832a428c001fd3755ae974ee1526000f69af2f74ba54858b00087afe9bf2f747a5498003da6bcbdd361dc2a4c001f2b7e5ee9f4de1326000f69af2d14fa770a930007f4d796b9dc2a42358003da6fcc9d3e9dc2a4c0021ebfa6fcb5cbc10c6
  | 6, 1, 5 => 0xf69af2f72f05487e30007b4d793e9dc26418580043d7f4df97b973236c0021ebfa6fcca90a08660010f5fd37e6549f506300087afe9bf2f72fc5498003da6fcb5d3e9bc1b6c001ed37e5ee9f4de0e26000f69bf2f74d07709930007b4d797ba7d3165498003fa6fcca93ea1401ac001ed3795ae9f4ee1526000f69af2f74fa77095b4317f4f3d7ba7d2f0549c003f56bcbdd2e9dc2a4c001fd35e4ba770a90686
  | 6, 1, 6 => 0xf69af2f74fa770aeb0007b4d797b9dc2a421980043d7f4df97ba02224c001ed35e5a49f4ee15260010f5fd37e5ee9490a30007b4f217ba7d3b85498003da6bcbdd3a1dc2a4c0021ebfa6fcca93ea116000fd5af2f74fa770a930006bcbdd3e9dc1b60998003ed6fcb5d2e9dc2a4c001fd3715ae974ee1526000f69af2f73b85484030007b4d797ba593b85498003da6f2bc93e9dc2a4c001ed35e5ee9f4a90b16
  | 6, 1, 7 => 0x10f5fd37e5ee800a9300087afe9bf2f73b83b58003ed6fcba92e9dc2a4c001fd3715d4974ee1526000f69af2f74f0770a9300087afe9bf2f723631d80043d6fcbdd3e9dc1cac001f2b7e5ee974ee13260010f5fd37e5ee5e073b0007b4ef5af2f72f05498004315ee9f4ee152090c0021ebda6fcbdcbc10e60010f5fd37e6549f509b000862d513e9dc2a41858003da6bcbdd3e9cb2a4c0021ebfa6fcc44bc1526
  | 6, 1, 8 => 0xf69bf2d74fa73ca930007b4df93e9bc2a41a18003da6fcbdcee13211ac001ed37e5ae974ee0db6000f69bf2f74ba77071300087afe97b9dc2a42498003da6bcbdd3e9bc264c0021ebfa6bcbdd0115260010f5fd37e6545e08db00087afe9bf32a4283f180035e5ee9f4ee152040c0021ebfa72abdcbc1126000df97ba7d3784c81330007b4de57ba7d3b836d8003da6bcbdd2b9dc2a4c0021ebfa6fcbdcbc1096
  | 6, 1, 9 => 0xf69af2f74fa54855b0007b4df9a6af72f054980043d7f4bdd3e9dc1d0c001ed36c5ee9f4ee1526000f69af2f74fa8d07b30007e2df96ba703b8549800431774d517b9dc2a4c001af2d74ba770a901f6000fe9e42f74ba770a930007b4d797ba7d2f04c98004316a8bdd3e9bc2a4d0f5e137e5ee92cbc15270010f5fd37e5ee614873000830d797ba7d3545498004316a8bdd3e9b52a4c0021ebfa6fcbdcbc11a6
  | 6, 1, 10 => 0x10f5bf2f74045480fb0007b4d793e9dc1b61858003da5ee770a908608cc0021ebfa6fcbdcb991a6000f69bf2f74fa844bc30007f4df97b9782360358003da6bcb5d3e9bc2a4c00218b545ee9f4bc15260010f5fd37e6529750930007eabdd3e9dc2a41198003fa6eab5d381dc2a4c0020837e5ee9f4de1206000df96ba7d3785481330007b4f15af27d3b854980043d7f4b013e9dc2a4c001ed2f74fa548588466
  | 6, 1, 11 => 0x10f5fd37e6529f50930007b4d796ba7d2f05498003da6bcbdd291dc2a4c001ed3745ee9f4ee1526000f69bf25d3b85483430006a8bdd3e9dc2a403d80043d7f4df97b97821cc001fd3bc6fcb5cbc152687afe9bf3425ee5e0a93800840df97ba4b3b84c98003da6bcbdd2e9dc264c001ed35e5ee9f4ee14d60010f5fd37e6549f50430007b4df96b9dc2a423580037e5ee974ee13204cc001ed35e5ee9f4eb9526
  | 6, 1, 12 => 0xf69af2f753c770a930007f4d79a3af73b85498003f56bcbdd3e952162c001ed35e5ee9f4ee1326000de57ba7d3b85481330007b4bdd3e9bc2640fd8003da6bcbdd3e9c72a4c0021ebfa5ee808a903f6000f69bf27d3784c830b00087afe9bf2022a41858004316a8bdd2e9dc2a4c001f4b5e5ee9f4de15260010f5fd37e5ee5e08e300087ad5169a593b854980043d828df99527d2a4c0021ebfa6fcbdd2922a6
  | 6, 1, 13 => 0xf69af2f74fa6bca9300087afe9bf3234fa8518003fa6bcb5d2e9bc2a4c0021ebfa6fcbdcb990e60010f5fd37e5ee91ca9300087afe9af2f72f04658004106fcbdd2e9dc240c001ed35e5ee9f5171526000fd5af2f74e8770a930006fcb5d2e9dc2a409980043d7f4df97b978214c001ed35e5ee9f4ee12c6000f69af2f74fa6f06db0007b4d796827d3b85498003da6bcbdca90b110cc001ed35e5ee9f4ee13d6
  | 6, 1, 14 => 0x10f5fd37e5ee60ca9300087afe9bf27d3b83ad80043d826fe9bf2f7404c001ed35e5ee9f4bc0db6000fe9bf2da4fa770a9300087afe9bf2f72a43118003e56d2bdd3e9dc264c0021ebfa6fccf1011526000fa5b6af74fa6f0a930007b4df97ba7d4227718003ed6bcbdd2e9dc2a4c001ed35e5a69f4ee15260010c5aa2f74fa770a93000840df96ba4b3b85498003da6bcb5d2e9dc2a4c001fab5e5ee770a90866
  | 6, 1, 15 => 0xfa1af2f74fa770a930007b4d797ba683b85498003da6fc974ee1320c2c001f6b7e5ee974ee14160010f5fd37e654948a9300087afe9bf2f721c31d8003f16eab5d3e9dc2a4c001ed35e5ae9f4ee1526000fe9bf2f74ba548633000862f097ba7d3b85498003da5ae9f4de15207ec0021ebda6fcbdd011526000fe9bf2f74fa704a9300087afe9bf2f74288098003fa6bcb5d2e9782a4c001ed35e668bdd3e9526
  | 6, 2, 0 => 0x10f5fd2f74fa674a93000822d797ba7d3b847d800431738d517ba7d3b8c001ed35e5ee974ee0db60010f5fd37e64a9f4a930007b4d7964a7d3b854980043d7f4df9659781f8c001ed35e5c49f4ee15260010f5fd37e6545e087300087b055bf2f74968518003da6bcbdd5d9782a4c001ed35e5eea20ee1526000f69af2f24fa770a930007b4bdd2e9dc2640fd8003da6bcbdd251782a4c001af27d3b8548308266
  | 6, 2, 1 => 0xf69af2f74fa7708db0007b4d797ba7d3b836d8003db6fcbdd3e9dc2a4c001ed35e5ee9f4f395260010c5aa2f74ac770a930007b4de53e9dc2a418580043d7f49f4ee1520dac001ed35e5ee9f4ee12d60010c5aa2f74fa6e0a930007b4d798d2f74fa7718003da6bcbdd259782a4c001ed2f74fa770990466000f69b82f74fa770a930007f4d796ba5d2e65498003da6bcba93e9dc2a4c001ed35e5ee9f4e79526
  | 6, 2, 2 => 0xf69af2f74fa4c858b0007b4df97ba5d2f04c9a1ebfa7a6c893e9782a4e0021ebda6fcbdd009526000f69af2f73b854846b00087afe97ba7d2a42f980043d7f4df97b9781d4c0020cb5e5ee9f4d49526000fe9bf2f72f043806b00087afe9bf32a5768518003da5ae974ee15207ec001fd35e5ae974ee1526000d797ba7d3785481330007b4df97ba5d3784c98003da6fcbdd3e9bc29ac00218bc76a89f4ee1526
  | 6, 2, 3 => 0x1085af2f7494770a9300087afe9bf32a42881d8003da6bcbdcee13210cc001fd3bc5ae904ee15260010f5fd37e3b85484a30007b4df97ba7d3784f58003da6f2bdd3e9bc2a4c00218b545ee9f4ee12b6000fd5af2f74fa77099300087afe9bf2d72f046d8003fa6bcba92e9dc2a4c001ed37e5ee9f4de13260010f5fd37e5ee808a9300087afe9bf32a4968518003da5ae9f4ee15208cc001af2f74fa5e0a90266
  | 6, 2, 4 => 0x10c5aa2f74b2770a930007b4df96ba5d3785498004316a8bdd3e952162c001ed35e5ee960ee1526
  | 7, 0, 0 => 0x10f5fd37e5ee9f4830b170010f5fd37e5ee62ca90fc70010f5f8b7e5ee9f4a90b1787afe9af2f74fa770a907080010f5fd37e6549f4cd95270010f5fd37e5d4974ee15270010c5fd37e4fa770a90617000fe9bf2f74fa6f09900d70010f5fd37e5ee974e795270010f5fd35e5ee9f50a17870010f5fd37e5ee9f4e715270010f5fd37e5ee970ee15270010f5fd37e5ee9f50a0f670010f5fd37e5ee974b98db70010f5fd3bc6fcbdcbc15270010f5fd37e5ee9f4a90a57
  | 7, 0, 1 => 0x10f5fd37e5ee5e0a90a170010f61a3545ee9f4dc15270010f5fab7e5ee9f4ee13270010c5fd2f74fa770a903f7000fe9ed35e5ee9f4a90b17000fe96ba7d3b85481f80d70010f5fd37e4fa770990687000fe9c32f74fa770a900d7000fe9bf3024fa7709900d70010f5fd37e5969f4ee13270010f5ed35e5ee9f4bc1527000f69bf2f74fa7709900d70010f5fd37e5ae9f4ee152786304dfd37e5ee9f4ee1528000f69af2f74fa770a906170010f5fd37e4fa74ca90617
  | 7, 0, 2 => 0x10f5fd37e5ee990ee1527000fe9bf2f74fa798a900d70010f5fd37e5ee5e0a908d70010f5fd37e5ae9f50f95270010f5fd3ae5ee9f4cd95270010f60cb7e5ee9f4d515270010f602b7e5ee974ee15270010f5bf27d2f05483081f70010f5fd37e5ee9f4ee09e70010f5ef37e5ee9f4ee15270010f5fd2f74fa74ca903f70010f5fd37e5ee9f4ee0e3700118ded37e5ee9f4ee15270010f5fd37e668c717ba7d70010f606b7e5ee9f4ee15270010f5fd37e61c9f4ee0ce7
  | 7, 0, 3 => 0x10f5fd35e5dc9f4ee15270010f5fd35e5ee9f4ee0d57000f69d6b7e5ee9f4ee15270010f5fd37e5ea9f4ee15270010f5fd37e6749f4c793270010f5fa37e5ee9f4ee15270010f5fd37e5ee6f09908670010f57ba7d2f05481f81f70010f5eb37e5ee9f4ee15270010f5fd37e6a0bdcbc13270010f5fd3a55ee9f4ee15270010f5fd37e5ae9f4a90c77000fc5bf2f74fa770a900d70010f608b7e5ee9f4ee12070010f5fd37e5ee9f4e815270010f5fd37e5ee9f4bd9527
  | 7, 0, 4 => 0x10f5fd37e4fa7709706170010f5bf350470770a901f70010f5fd37e5ee928bc1527000fe9fab5e5ee9f4ee15270010f60db7e5ee9f4a90bc70010f5fd3bd5ee904ee15270010f5fd2d73b85484303f70010f5fd37e6a08e0ee10e7000fe9c4af74fa5485880d70010f5fd3895ee9f4ee13270010f5ed37e5ee7709908670010f5fd37e5ee9a0ee15270010f5fd37e5ee92cd895270010f5d5b7e5ee9f4a901f70010f60db7e5ee9f4d515270010f5fd37e6469f4bc1527
  | 7, 0, 5 => 0x10f5fd2f74fa7709703f7001129fd37e5ee9f4bc13270010f5fd37e6a08e0cb95270010f5fd37e5eeaecbc15270010f5fd37e5eea20ee15270010f5fd37e5ee770a908470010f5fd37e5ee9f4dc13270010f5fd37e6009f4ee15270010f5fd37e5e49f4ee15270010f5fd37e694770a906170010f5fd3755ee9f4a90b170010f5fd37e612770a907b70010f610b7e5ee928ee1527000fe9bf2883b85483080d70010f5bf2f74fa36c5881f70010f5fd37e638b5d3e9dc7
  | 7, 0, 6 => 0xfe9ed35e5ee770a908670010f5fd3585ee9f4ee15270010f5ed27d3b85483083f70010f5fd37e5ee975091dc70010f5fd37e63c9f4ee10370010f5fd34a5ee770a903f7000df97ba7d3ce5480f80d70010f600b7e5ee9f4ee15270010f5bf2f74fa770a081f70010f5fd37e5ee9f51595270010f5fd35e4fa770a906170010f5fd37e5c49f4ee1527000fe97ba883b85481f80d70010f5fd27d3785483083f70010f5fd37e5ee7cca908670010f5f8b7e5ee770a90867
  | 7, 0, 7 => 0x10f5b6af74fa770a901f70010f609bfa6fcbdd039dc70010f61a3c76a89f4ee1527000f69af3505ee9f4ee15270010f5fd37e5ee9f4a90ad70010f5fd3d16fc9f4ee10370010f5fd37e59e9f4ee15270010f5e7abf4fa770a901f7001121fd37e5ee9f4ee1327000001ed37e5ae9f4de15260010f5fd37e5ee9f50917370010f5fd37e5ee9f5139dc70010f5fd37e5aa9f4ee1527000df9af2f74fa770a90267000df97ba7d3b836c0f80d7001151fd37e5ee974ee0db7
  | 7, 0, 8 => 0xfe9c4af73b85484300d70010f5bf2f74fa7709981f70010f5fd37e5ee814ee15270010f5fd37e5ee9f4b98db70010f5fd37e5ee770a907f70010f5fd37e5ee974ee11b70010f5fd3b05ee9f4cd8db70010f5fd37e5ee974ee0db70010f614b7e5889f4ee1527000fe9bf2f74fa5e09900d70010f5ed37e664bdd3e95270010f5fd37e5ae9f5151dc70010f5fd37e5ee974f39527000fe9baaf74fa770a900d70010f5fd37e5929f4ee15270010f5fd37e4fa770a905c7
  | 7, 0, 9 => 0x10f5fd3bf6bcbdcbc1527000f69af2f74fa8d0ee15270010f5ed37e5ee81cee15270010f5fd3645ee9f4ee15270010f5fd3755ee770a90867000fe9bf2f74fa8d07b00d70010f5fd37e5ee9f4ee15870010f5fd37e5d49f4ee15270010f5fd37e5ee81cde15270010f5fd37e5ee9f4e79527000f69af2f74fa770cd15270010f5fd37e5ee851039dc70010f5bf2f73b836c4301f7000fe9c4af74fa770ae80d70010f5fd37e5ee9f4ee12970010f5fd37e5cc9f4ee0db7
  | 7, 0, 10 => 0x10f5fd37e5ee9f4a90b470010e5fd37e5ee9f4ee1527000fe9bf2f74fa5485580d70010f5bf2f74fa770a281f70010f5fd37e5ee9f50f1527000001af2f74fa770a902660010f602b7e5ee9f4ee15270010f5fd37e5ee9f51d95270010f5bf2f74ba770a90267000001ed37e5ee974ee13260010f5fd3c76fc9f4ee13270010f5fd37e5ee5e09908670010f60db7e5ee9f5151aa7001015bf27d3b85483080d70010f5fd39f5ee9f4ee11170010f5fd37e5eea10ee1527
  | 7, 0, 11 => 0x10f5fd3c66fc9f4ee15270010f5fd2f74fa770b103f70010f5ed35e5ee974ee15270010f5fd37e5ee8d07b08670010f5bf2f74fa7709901970010f5bf2f74fa7708701f70010f610b7e5ee92cee15270010f5fd37e5a69f4dc15270010f5fd37e634bdd3e9dc70010f5fd35e5ee974de15270010f5fd37e5ee92cbc152700110dfd37e5ee9f4a90ab7000fe9bf2f73b854846880787afe9bf2f74fa770a907580010f5fd37e5ee7e49908670010157ba7d3b85481f80d7
  | 7, 0, 12 => 0x10f5bf2f74fa65ca901f70010f5fd37e5ee9f5111dc70010f5fd3ab6fc9f4a906170010f5fd37e5ee9f4cb90e70010f5fd37e5ee9c0ee13270010f5bf25d3b85483081f70010f61037e5ee92cee15270010c5fd37e5ee9f4da95270010f5fd3cc57e9f4ee15270010f5fd37e6549f4ee13270010f5fd27d2f05483083f70010a1fd37e5ee9f4de1527000fe9af34d5ee9f4ee15270010f5fd37e5ee9f4ee12d70010f5fd37e5ee9f4ea95270010f5fd37e4fa7709a8617
  | 7, 0, 13 => 0x10f5bf2f74fa5f0a901f70010f57ba5d3b85481f81f7000f69af2f74fa770a908670010f5f4b7e5ee9b0ee15270010f5fd37e5ee5cca908d70010f5fd37e5ee9f4a90cb70010f5fd37e4fa36c5886170010f5fd3bf5ae904ee15270010f5fd37e5ee5485588670010f5fd37e5ee9f4a90b270010f5fd35e5ae9f4ee13270010f5fd37e5ee9f4ed15270010f5fd35e5ee9f4a90a170010f5bf2f74fa694a901f70010f5ed37e5ae9f4a90b17001061fd37e5ee9f4ee1327
  | 7, 0, 14 => 0xf69bf2d74fa770a900d7000fe9bf27d3ce5483080d70010f5fd37e4fa770a086170010c5fd37e5ee9f4de1527000fe9bf2d74fa6f0a900d70010f5fd2f74fa36c5883f70010f5fd37e5ee9f5091dc70010f5f6b7e5ee9f4a90b170010f5fd37e5ee9f4ee13a70010f5fd350470770a903f70010f5fd37e4fa770a906a70010f5fd3715ee9f4a90b170010f611b7e5ee92cee13270010f5fd3d76fcbdcee15270010f5fd37e4fa770a905e70010f5fd3ab5ee9f4a903f7
  | 7, 0, 15 => 0x10f5fd37e5ee81cbc15270010f5fd39c6fcb5d3e9dc70010f5fd37e5ee9f4ee13770010f5fd37e5ee9f4f395270010f5fd37e5ee9f4ee15070010f5fab7e5ae9f4ee15270010f5ed37e5ee9f4e99527000fe9bf27d3b836c3080d70010f5fd37e5ee9b0ee13270010f5fd37e5ee770a908270010f5fd37e5fe9f4ee15270010f5fd37e5ee9f4a68b170010f5fd37e51c770a905470010f5fd37e5ee928b995270010c5ed37e5ee9f4ee15270010f5fd37e5ee770a90357
  | 7, 1, 0 => 0x10f5fd37e5ee9f4ee11b70010f5fd37e5eeaecb99527000fe9b8af74fa770a900d70010f5fd37e5ee7e4bc1527000fe97ba7d3ce5481f80d70010f5fd37e5ee974990b170010f5fd36d4fa770a906170010f5fd37e5ee9f4ee0db70010f5fd2f74fa770a083f7000fe9bf2f74fa75ca900d70010f5fd37e5ee9f4ee11470010f5f137e5ee9f4ee1527001129fd37e5ee974ee1327000f69bf3795ee9f4ee1527000f69af2f74fa770a911f70010f5bf2f74fa850bc01f7
  | 7, 1, 1 => 0x10f5fd37e5ae6f0a908670010f5fd37e5ee9f4c315270010f5fd37e6a0b5cbc15270010f5fd3cb5ee9f4a90b170010f5fd37e5ee944de152700113df4b7e5ee9f4de15270010f5fd37e5ee9f4e994970010f5fd37e5ee9f50e95270010f60ab7e5ee92cbc1527000fe97ba7d3b836c1f80d70010f5fd37e6249f4ee10370010f5fd3cf4fa770a906e7000fb5bf2f74fa770a900d7001165fd37e4fa770a906870010f5fd37e5ee9d4ee15270010f5fd37e5ee9f4d41527
  | 7, 1, 2 => 0xfe9bf2f74ba7709900d70010f5fd3695ee9f4ee13270010f5fd37e5ee9f4fa15270010f5fd37e3b836c4306170010f5fd37e5ee5e0a903470010f5fd37e5ee9f46d8c770010f5fd37e5ee9f4ee0d970010f5fd3895ae9f4ee15270010f5fd37e5ee770a908b70010f5ed37e5ae770a908670010f5fd37e5ee9b0ee13d70010f5fd3695ee9f4e395270010f5fd37e5ee9f4a90b07000fe9bf2f74fa770a680d70010f5fd37e5ae9f4ee10c70010f5fd37e6749f4cb9527
  | 7, 1, 3 => 0xfe9e5af74fa770a900d70010f5ed37e5ee9f4ee12e70010f5fd37e5ee770a908870010f5bf2ee4fa770a901f70010f5fd3715ee770a908670010f615ac54fa770a903f70010f5bf2f74fa7706a81f700113dfd37e5ee9f4de1327000fe9bf2f75106f0a900d70010f5fd37e5b89f4ee15270010f5fd37e5ee75ca908670010f5bf2f74fa770a902670010f5fd2f74fa5485883970010f5fd37e5ee9f4de12e70010f5fd37e69cbdcbc15270010f5fd35e5ee974bc1527
  | 7, 1, 4 => 0x10f5fd35e5ee9f50a1dc70010f5ed37e694bdcee15270010f5fd37e5ee9f4a90537000fe9bf2f74fa5e4a900d7000fe9bf302510770a900d70010f5fd37e5ee948a90b17000f69bf2f7510770a900d70010f5fd37e5ee974d21527001041fd35e5ee9f4ee1527001151ed35e5ee9f4ee15270010f5fd35e5ee9f4d895270010f5ed37e4fa6f0a906170010f5fd2f73b836c4303f70010f5fd37e5ae9f4dc15270010f5f6b7e5ee770a908670010f5fd37e694bdcde1527
  | 7, 1, 5 => 0x10f5fd37e6a0b38ee15270010f5fd37e5ce9f4ee15270010f5ed35e5ee9f4ee1527000fe97ba7d3b85481c80d7000001ed3795ee9f4ee1526001151fd37e5ee770a908d70010f57ba7d3b85482301f70010f5f6b7e5ee9f4e595270010f5ed2f74fa6f0a903f70010f5fd37e4fa770a286170010f5fd3be5ee900ee15270010f5fd37e484770a906170010f5fd37e5ee770a688670010f5fd3715ee9f4e595270010f5fd35e5ee9f4de1527000fe9bf2f74fa794a900d7
  | 7, 1, 6 => 0x10f5fd37e5ee770a908d70010f5fd3ba6bcbdcee15270010c5fd37e5ee9f4bc15270010f5fd3cb5ee770a90867000fe9bf2d74fa5e0a900d7000fe9bf2f74a4770a900d70010f61a3545ee9f4a90b170010f5bf27d3b85483081f70010f5fd37e4fa7708706170010f5fd2f74fa770a283f70010f5fd37e5ee9f4ca952700113dfd37e5ee9f4de13d70010f5f537e5ee9f4ee15270010f5fd35e6049f4ee15270010f5fd37e5ee9f4e315270010f5f8b755ee9f4ee1527
  | 7, 1, 7 => 0x10f5fd37e4fa7708986170010f5fd37e5ee92cb995270010f5bf2f74fa6f4a901f70010f5fd37e4fa694a906170010f5fd37e4fa65ca906170010f57ba7d3b85481f81f70010f5fd37e4fa770a905970010f5fd2f74fa7708703f70010f5fd37e6549f4bc0db70010f5fd3895eea20ee15270010f5fd37e4fa7706d85b70010f5fd37e5ee9f4ee0d370010f5fd37e5ee9f4ee14370010f5fd37e5ee9f4c593270010f5fd35e5ee9f4ee14970010f61a3545ee964ee1527
  | 7, 1, 8 => 0x10f5fd37e5ee9f4ee14a70010f5fd37e5ee700a908670010f5fd37e5909f4ee15270010f5fd2f74fa694a903f70010d1aa2f74fa770a900d70010f5fd2f74fa65ca903f70010f5fd35e6429f4ee10370010f5fd37e5ee9e0eb95270010f5fd25d3b85483083f70010f5fd2f73b85484303970010f5fd37e5ee9f4f415270010f5f337e5ee9f4bc15270010f5fd2d94fa770a903f70010f5f4b7e5ee9f4a90b170010f5fd37e5ee548638a170010f5fd37e6469f4ee1527
  | 7, 1, 9 => 0x10f5fd35e5eeaa8ee0fc70010f5fd37e614bdd3e9527000fa5bf2f74fa770a900d7001015bf3024fa770a900d70010f5fd37e5ee9f4990b170010f5fd37e5ee9f4e895270010f5fd37e5ee9e0ee14d7001129fd37e5ee9f4ee13270010f613b7e58a9f4ee1527000001ed37e5ae974ee15260010f5fd3655ee9f4ee15270010f5fd37e5ee5e0990fc7001015bf2f74fa6f0a900d70010f5fd37e5ae5e0a9086787afe9e9b7e6549f4bc1528000f69d0b5e5ee9f4ee1527
  | 7, 1, 10 => 0x10f5fd37e5ee9f4ed95270010f5afaf74fa770a901f70010f5fd3a15ee9f4890b17000fe9bf2f75105e0a900d70010f5fd37e5ee770990807001001bf2f74fa770a900d70010f5fd39a6bcbdd3e9dc70010f5f637e5ee9f4ee15270010f5dfb7e5ee5e0a901f70010f5fd37e4fa850bc06170010f5fd37e5ee9f4bc12e70010f5fd37e5e09f4ee15270010f5fd37e5ee964ee13270010f5fd37e5ae7e4a908670010f5fd37e5ee9a8ee15270010f5fd35e5ee9f5101527
  | 7, 1, 11 => 0x10f5fd35e5ee9f4bc1527000fe9bf2f74fa7709900d7001115fd37e5ee9f4ee13270010cded35e5ee9f4ee15270010f5fd37e5eea78a90b170010f5fd37e5ee9f4ee12470010f5fd3795ee9f4a90b170010f5fd37e5eeaeca90c770010f5fd2f74fa850bc03f7000fe9bf2f74fa71ca900d70010f5fd37e5ee7e8a908d70010f5bf2d74fa770a901970010f5ed37e4fa5e0a906170010f61a3545ee770a908670010f5fd37e694bdcbc15270010f5fd37e5ee950bc1527
  | 7, 1, 12 => 0x10f5ed3ab6fcbdd3e9527000fe9bf2d74fa770a905b70010f5fd35e5ee9f4a90b870010f5fd37e6a08e0de15270010f5f4b7e5ee770a908670010f5fd39e5ee9f4ee11270010f5ed37e5ee9f4db15270010f602b895ee9f4ee15270010f5fd3cf6fc9f4ee1287001061fd37e5ae9f4ee15270010f5ed2f74fa5e0a903f70010f5efb7e5ee9f4a90b170010f5fd37e5ee9f49e8b170010f5bf2f74ba6f0a901f70010f5fd37e5ae9c0ee15270010f5fd37e5ee9f4ee1477
  | 7, 1, 13 => 0x10f5fd3bf5ee904ee0db7001165fd35e5ae9f4ee15270010f5c52f74fa770a901870010f5ed37e5ee9f46d8b170010f5ed37e6a08e0ee15270010f611b7e5ae92cee15270010f5fd37e5ee9d0ee13270010f5fd37e4fa7706a8617000fe9bf2f74fa770a900f70010f5fd37e5ee9f4ba1527000f69af2f74fa770a90fc70010f5fd35e5ee9f4fc95270010f5fd37e5ee9f4d215270010f5fd37e4fa6fca90617000fe9d0af74fa7708900d70010f5fd37e5ee9f4f69527
  | 7, 1, 14 => 0x10f5fd3a05ee9f4ee11270010f5fd2f74fa7706a83f70010f5fd37e5ee9f4bc13970010f5f2b695ee9f4ee15270010f61437e58a9f4ee1527000fe9bf2f74fa7709e80d70010f5fd2f74fa66ca902c70010f5fd37e6169f4a90a470010f5bf2d74fa7709901f70010f5fd3bf5ee904ee11b70010f5fd37e5ee71ca908670010f5fd3ba756df97b95270010f5bf2f74fa5485081f70010f5fd37e5ee9f4b61527000fe9bf2f753c770a900d7000fe9bcaf74fa770a900d7
  | 7, 1, 15 => 0xfe9bf2fe4fa770a900d70010a1fd37e5ee974ee15270010f5fd3cf57e9f4de1527000f69bf2f74fa79ca900d70010f5ed37e5ee9f4ee1417000fe9bf2f74fa5745880d7000fe9bf2f74fa6f06d80d70010f5fd27d3b85483084670010f5fd37e5ee9f4ee15a70010f5fd37e5ae9b0ee15270010f5fd35e5ee974b995270010f5fd37e5ca9f4ee1527000fe9bf2f72a42c44300d70010f5fd37e5ee7709908670010f5fd2ee4fa770a903f70010f5fd37e5ee9f4de1417
  | 7, 2, 0 => 0xfe9bf3024fa7706d80d7000f69bf2f74fa770de13270010f5fd37e654aecbc15270010f5fd37e5ee9f4e5932787b039fd37e5ee9f4bc15280010f5fd37e5969f4ee0db70010f5fd37e5ee960ee1527000f69bf2f74fa7706d80d70010f5fd37e5eeaa4ee0fb70010f60dbfa6fcbdd0395270010f5fd36d5ee9f4de15270010f5fd37e5ae974a90b170010f5fd3a15ee7708908670010f5fd37e5ee9f51615270010f5fd37e5ee808ee1527000fe9bf3024fa79ca900d7
  | 7, 2, 1 => 0x10f5fd3b96fcbdcee15270010f605bfa6fcbdd3ea3470010f5fd2f74fa770a903a70010f5fd37e5ee9f4ee12a70010f5fd3795ee770a908670010d1ed35e5ee9f4ee15270010f5fd2f74fa770a903b7001015bf2f74fa5e0a900d70010f5ed36d5ee9f4ee15270010f5fab7e5ee9f4ee0db7000f69af2f74fa770a90f67000fe9bf2f74fa8b8a900d70010f5fd37e4fa7706d86870010f5ed3cf57e9f4ee15270010f5fd37e6549f51a15270010f5fd37e6069f4ee1527
  | 7, 2, 2 => 0x10f5fd37e5ee6f06d88670010f5fd37e470770a904970010f5fd37e6a0bdcbc0db7000f69af2f74fa770a9046787afe9bf2f74fa7709406180010f615b7e58a9f4de15270010f5fd38e5ee770a907c7000fe9bf2f74fa770ad80d70010f5bf2f74fa770a901a70010f5fd37e5a6964ee1527001179fd35e5ee9f4ee13270010f5fd27d3b85483083f70010f5fd37e5ee7709e88670010f5fd37e5a69f4a90b170010f5fd37e4c0770a906170010f5fd3ae5ee9f4cd1527
  | 7, 2, 3 => 0x10f5fd2f74fa770b183f70010f5fd37e5ee9f4a90ca70010f5fd37e664bdd3e9527000f69bf35e4fa770a906170010f5fd3895ee9f4ee0db70010f5ed37e5ee7706d886700113dfd37e5ae9f4de15270010f5fd37e5ee974a90a070010f5fd37e5ee974e995270010f5fd37e5ee8e8bc15270010f5fd3895ee9f4f395270010f5fd37e5ee92ca90c770010c5fd37e5ee974ee15270010f5fd37e6749f4c78db7000fe9bf2d74ba770a900d70010f5fd3695ae9f4ee1527
  | 7, 2, 4 => 0x10f5fd37e5ee9f4dc0db70010f5fd37e5ee9f5121527000f69af2f74fa770a903f7001145fd37e5ee974ee15270010f5fd37e5ee9e0ee13270010f5fd37e5be9f4ee15270010f5bf2f74ba5e0a901f70010f5fd37e69a8e0ee15270010f5fd37e6229f4ee15270010f611b7e5ee770a909170010f5fd37e5ee9f4e11527000fe9bf2d34fa770a900d787afe9bf2f757e92cbc15280010f5fd37e5eea6cee15270010f5fd37e5ee9f51a10870010f5fd37e5ee8b8a90867
  | 7, 2, 5 => 0xfe9bf3014fa770a900d70010f604b7e5ee9f4a90a870010f5fd3695ee9a0ee15270010f5ed37e5ee9f4ee14570010f5fd37e5ee9c0e795270010f5bf2f74fa6c4a901f70010f5fd3074fa770a903670010f5fd37e5eea50ee15270010f5fd3bf6fc5e0a906170010f5ed3a96fcbdd3e95270010f5fd37e6a08e0bc1527000fe9bf2f73b85744300d70010f609b7e5ee9f51712070010f5fd37e5ee9f4de1457001161fd37e5ae9f4ee15270010f5af2f74fa5485881f7
  | 7, 2, 6 => 0x10f5fd37e5a6770a908670010f5fd37e5ee974ee12e70010f5ed37e5ee9f4ee10e70010f5fd37e5ae9f4c59527000f69af2f74fa770a912070010f5fd37e654bdd3ea1470010f5fd37e5ee9f4c395270010f5fd3795ee9e0ee15270010f5fd3bf5ee5e0a903f70010f5f2b7e5ee9f4a90b170010f5bf2f74fa6f0a901f70010f5fd37e6189f4ee15270010f5bf2f74fa850ee01f70010f5fd37e5ee9f4de10e70010f5fd37e5ee81cee15270010f5fd3ac5ee9f4cd9527
  | 7, 2, 7 => 0x10f5fd3cf57e9f4bc15270010f5ed37e4ba770a906170010f5fd3695c49f4ee15270010f5fd3625ee770a908670010f5fd3aa6fcbdd3e95270010f5fd37e65492cbc1527000fe9bf2f74fa5e06d80d7000f69deb5e5ee9f4ee15270010f5fd2f7518770a903f7000d797ba7d3b85480f80d7001151fd35e5ee974ee15270010f5bf3024fa770a901f70010f5fd3665ee9f4ee15270010f5fd37e4ba6f0a906170010f60ab7e5ee92cee15270010f5fd37e5ee9f4bc1417
  | 7, 2, 8 => 0x10f607b7e5ee9f4ee12070010f5fd37e2f05483085470010f5fd37e5eeaccee1527000001ed35e4fa770a906160010f5fd37e5ee9f4ee154787afe9bf2f74fa6f0a907180010f5bf2f74fa770a481f70010f5ed37e5ee9f4d295270010f5fd2f74ba6f0a903f70010f5dd37e5ee770a901f7000fe9c3af74fa770a900d70010f5fd36d5ee9f4bc15270010f5fd37e5ee974ee11a70010f5ed37e5ee9f4cb95270010f5fd37e5ee9f4ee0e77001135fd37e5ee9f4de1527
  | 7, 2, 9 => 0x10f5fd37e5ae5e0a90fc70010f5fd3b86bcbdcee15270010f5fd35e5ee9f4b995270010f5fd37e4fa5485086170010f5fd2f74fa770a904070010f5ed2f74ba770a903f70010f5fd3cb57e9f4ee152700104ded35e5ee9f4ee15270010f5fd37e5ee9f4a90af70010f5fd37e4fa770a90657000f95bf2f74fa770a900d70010f5fd37e5eeab8ee15270010f5fd35e5ee974ee15270010f5fd38c4fa770a905670010f5fd37e5ee9f4f895270010f5fd3d06fcbdd3e9dc7
  | 7, 2, 10 => 0x10f5fd3c76fc9f4ee0db70010f5fd2d74fa7709903f70010f5fd37e5ae964ee15270010f5fd37e5eea74ee13270010f5fd37e5ee5e06d88670010f5fd2f74fa5485083f70010f5fd36b5ee9f4ee15270010f615b7e58a9f4bc15270010f5af2f73b85484301f70010f5bf3214fa7708181f70010f5fd37e5ae9f4a90b170010f5fd37e5ee9f4fb15270010f5fd37e5eea18ee15270010f5fd37e5ee770a902b70010f5fd35e5cc9f4ee1527000fe9bf3345ee9f4a900d7
  | 7, 2, 11 => 0x10f5fd3955ee9f4ee11270010f5fc37e5ee9f4ee1527000fe9bf2f74fa6f0a90ab70010f5ed37e5ee9f50a17870010f5fd37e5ee9f4d095270010f5fd37e5ee9f4d195270010f5fd35c5ee9f4ee152787afe9bf2f74fa6f0a907080010f5fd37e5ee9f4fe8c970010f5fd37e5ae770a9080700118ded37e5ee9f4a90b170010f5fd37e5ee9f4ee1097000fe9bf2f74ba770a900370010f5fd37e5eea14ee15270010f60537e5ee9f4ee0d270010f5fd37e5ee9f4c99527
  | 7, 2, 12 => 0x10f5bf2f74fa7706d81970010f5fd37e668bdca908670010c5fd37e5ee9f4ee15270010f5fd37e5ee7709b0867000fe9bf2d74fa770a900d7001101ed2f74fa770a903f70010f5fd37e68cbdcbc15270010f5bf2f74fa880a901f70010f5bf2f75547707e01f70010f5f8b7e5ee9f4ee132787afe9bf2f74fa5e0a9076887af69bf2f74fa770a907080010f5fd2f74fa770a905770010f5fd37e5f49f4ee15270010f5fd37e5ee7e46d88670010f5f2b7e5ee770a90867
  | 7, 2, 13 => 0x10f5f337e5ee9f4ee15270010f5fd37e5ee9f4de0d570010f5fd37e5ee9f4bc10e70010f5fd37e5ae9d0ee15270010f5fd37e5ee9c0ee0db70010f5fd3925ee9f4ee0d070010f5fd3ad5ee9f4cd9527001015bf2f74ba770a900d70010f5fd3c95ee9f4ee15270010f5fd37e5ee9a0a90b170010f5fd37e6549f4ee0db7000fe9ed35e5ee9f4ee13270010f5fd37e5ee9f4a90a070010f5fd37e5ee9f4e995270010f5fd37e4fa600a906170010f5fd37e5ee9f4bc1457
  | 7, 2, 14 => 0x10f611b7e5ee92cee0db70010f5fd37e5ee944ee15270010f5fd37e4ba5e0a906170010f5bf2f74fa5485c01f70010f5ed37e5dc9f4ee15270010f5ed37e5ee9f4ee0d570010f5fd37e5eea20a90b170010f5fd37e58a9f4ee1287001165fd37e5ae9f4ee14570010f5fd37e5e49f4a90b170010f5fd35e5ae9f4ee0db70010f5fd35e5ee9f4ee0e27000fe9bf2f74fa5eca900d70010f5fd37e5dc9f4de15270010f5bf2f74fa5e0a901f70010f5fd37e5ee96cee1527
  | 7, 2, 15 => 0x10f5fd2f74ba5e0a903f70010f5fd37e4fa6c4a906170010f5fd3675ee9f4ee1527001165bf2d74fa770a901f70010f5f6b715ee9f4ee15270010f5fd2f74fa6f0a904670010f5fd37e5ae9f4ee15d70010f5fd35e5ee9f4ee1287000fe9c4af74fa7709900d70010f5bf2f74fa770a901b7000fe9bf2f74d0770a900d70010f5fd35e4fa5485886170010f5fd37e5ae770a9086700106dbf2f74fa6a8a900d70010f5bf2f74fa7e4a901f70010f5fd37e5c49f4a90b17
  | 7, 3, 0 => 0x10f5fd37e4fa6f0a906170010f5fd37e5ee9b0ee0db70010f5fd37e4fa7708184e70010f5fd37e5ee9f4f115270010f5fd3755ee9f4ee13270010f5fd37e4fa850ee06170010f5fd37e5ee9f4ee12e70010f5fd37e5ee9f4eb94d7000f69bf2d74fa770de15270010f609b7e5ae9f4ee12070010f5fd37e5ae9f4e595270010f5ed2f74fa770a904670010f5fd37e5eea08ee15270010f5ef37e5ee770a908670010f5fd37e5dc9f4ee149700118ded37e5ee770a90867
  | 7, 3, 1 => 0x1005bf2f74fa770a900d70010f5fd37e5ee9f4ee11a70010f5fd2f74fa850ee03f7001151fd37e5ee974ee1417000fe9af27d3b85483080d7000fe9bf2e24fa770a900d70010f5ed37e4fa770a906170010f5fd37e5ee9746d8b170010f5fd37e694bdcee15270010f5bf2f74ba5cca901f70010f5fd2f74fa6c4a903f7000fe9bf2f75765e0a900d7000fe9bf2f7510770a900d7000fe9bf3004fa770a900d70010f5fd3ab6fcbdd2e9527000fe9bf2f24fa770a900d7
  | 7, 3, 2 => 0x10f5fd37e66e9f4c795270010f609b7e5ee9f5131dc70010f5fd37e5d49f4a90b170010f5fd37e5b09f4ee15270010f5fd37e5eeab13e952787afe9bf2f74ba770a907280010f5fd37e4fa770a4861787afe9bf2f74fa5e0a907080010f5fd3024fa770a903f70010f5fd3ba6fc770a906170010f5ed2f74fa770a903f70010f5fd35e5ee9f4ee15270010f60db7e5ee6a8a908670010f5fd37e5ee9f4c21527001179fd35e5ae9f4ee15270010f5fd2f74fa6f0a903f7
  | 7, 3, 3 => 0x10f5fd37e5eea20ee15d70010c5fd3545ee9f4ee1527000fe9bf2f74fa5485c0ab70010f5fd3cf57e974ee15270010f5fd37e5eea70ee152787afe9bf2f74fa7e4a907080010f5fd2f74fa770a483f70010f5fd3ba5ee770a903f7000fe9bf2f74ba7706d80d70010f5fd3695ee9f4ee0db70010f5fd37e5e4770a908670010f5fd37e5ee9f4b69527000f69bf35e5ee9f4de15270010f5fd37e5ba9f4ee1527000fe9bf2f74ba79ca900d70010f5fd37e5ee974ee1417
  | 7, 3, 4 => 0x10f5fd37e5ee9f4990ab70010f5fd37e694c717b9dc70010f5fd37e5ee9f4ee13970010f5fd3bc5ee904ee15270010f5fd37e5ee770a904a70010f602b7e5ee9f4a90b170010f5fd35e3b854843061787af09bf2f74fa92cee15280010f5fd37e5ee9f50d95270010f5fd36d5ee974ee15270010f5fd37e5ee9f4a90b670010f5ed37e5ee9f51695270010f5fd35e5ee9f4a90c770010f5fd37e5c4770a908670010f5fd37e5ae9e0ee152700113dfd37e5ee9f4de0db7
  | 7, 3, 5 => 0x10f5fd3855ee9f4ee15270010f615b7e58a974ee15270010f5fd3845ee9f4ee15270010f5fd37e5ee9f4a909770010f5ed3bf6fcbdcbc15270010f5fd35e638bdd3e9dc70010f5fd37e5dc9f4bc15270010f5fd37e5ee9f4bc0d570010f5fd3214fa7708183f7000fe9bf2f74fa770ac00d7000fe9bf2ea4fa770a900d70010f5fd36d5cc9f4ee1527000fe9bf2f74fa73ca900d700118ded37e5ee9e0ee15270010f5fd3bf6fcbdd0a17870010f61537e5889f4ee1527
  | 7, 3, 6 => 0x10f5ed37e5ee974de15270010f5fd37e5ee9f4c58db70010f5fd37e5ee9f4f595270010f5fd2f74fa880a903f70010f5fd2f75547707e03f70010f5fd2f74fa5e0a904670010f5fd3765ee9f4ee15270010f5fd37e6a08dcee15270010f5fd37e5ee9c4ee1527001015bf2f74fa770a900d70010f5fd37e4fa770a905d70010f5fd37e5ee9f4ee95270010f619b535ee9f4ee15270010f5fd37e4fa880a906170010f5fd37e5547707e0617000fe9bf2f7508770a900d7
  | 7, 3, 7 => 0x10f5fd37e5ee9f4ee13b70010f5fd37e5ee974ee14570010f5fd35e4fa770a905b70010f5fd37e5ee770a908e70010f5fd37e5e49e0ee1527000f69bf34d5ee9f4ee1527001151bf2f74ba770a901f70010f5fd37e5c69f4bc15270010f5fd37e4fa5e0a90617000001ed35e5ee9f4de15260010f5fd37e5d4770a908670010f5fd37e61e9f4bc15270010f5fd37e5ee770a907e70010f5fd37e5ee9f4ee16270010f5fd37e5ee73ca90867000fe9bf2f74965e0a900d7
  | 7, 3, 8 => 0x10f5ed37e5ae9f4ee13270010f602b7e5ee770a908670010f5ed37e5ee9f4a90a170010f5fd37e4fa7e4a906170010f5fd2f74fa5e0a903f70010f5fd37e5d49f4e595270010f5fd35e5ee9f5151dc70010f5fd37e5ee9f4ee13570010f5fd3cf6b69f4ee15270010f5fd37e4fa5485c06170010f5fd37e5ae9f4de13270010f5fd37e5ee9f5149dc70010f5fd37e5ee9f4ee16a70010f5fd37e66abdd3e95270010f5fd37e5ee9f4e215270010f5fd35e6549f4bc1527
  | 7, 3, 9 => 0x10f5fd3c16fcbdcbc15270010f5fd2f74fa7e4a903f70010f5fd37e5ee5e0a90fb70010f5bf2f74fa5cca901f70010f5fd37e5ee9f49b8b170010f5fd37e6389f4ee10370010f5fd2f74fa5485c03f70010f5d82f74fa66ca901f70010f5fd37e5ee5e07e0db70010f602b7e5ee9f4ee15d70010f5fd3ab6fcbdd3e95270010f5fd37e5aea74ee15270010f5bf2f74ba770a901f70010f5fd37e5ee9f4ee0e470010f5fd37e5ee9f4db15270010f5fd37e5ee974ee10e7
  | 7, 3, 10 => 0x10f5fd37e5ee964ee0db7001165fd2d74fa770a903f70010f5f6b7e5ee9f4ee13270010f5fd37e5ee974cb95270010f5fd3b06aebdd3e95270010f5fd37e5ee9f48d8b170010f5fd3715ee9f4ee1327000f69bf35e5ee9f4bc1527000f69bf2f74fa770a901970010f5bf2e64fa770a901f70010f5fd37e5ee9f4db95270010f5bf2f7496770a901170010f5fd37e5ee9f46d8b170010f5fd37e5ee9f48a0b170010f5fd37e5ee9f4eb93270010f5fd37e6a08e0ee1527
  | 7, 3, 11 => 0xfe9ed35e5ae9f4ee15270010f5fd37e658bdd3e9527000f69af2f74fa770d495270010f5f237e5ee9f4ee1527000fe9bf2ff4fa770a900d70010f5fb37e5ee9f4ee152787afe9bf2f74fa770a907280010f5fd3775ee9f4ee15270010f5fd37e67abdd3e9dc70010f5fd37e5ee7706d88070010f5f8b7e5ae9f4ee15270010f5fd37e6509f4bc15270010f61a3535ee9f4ee15270010f5fd37e4ba5cca906170010f5fd37e5ee974d295270010f5fd37e64e9f4bc1527
  | 7, 3, 12 => 0x10f5fd37e5b89f4a90b170010f5bf2f74fa5485882670010f5fd37e5ee9f4ee0cf7000fe9bf2f74fa7708d80d70010f5fd3cf57e9f4ee15270010f5fd35a5ee9f4ee1527000fe9bf2f74fa7706d80d70010f5fab7e5ee9f4e995270010f5fd37e5b69f4ee15270010f5fd3bd5ee900ee15270010f615b7e58a9f4ee1287001129fd3695ee9f4ee13270010f5fd3795ee9f4eb9527000fe9bf2f74fa79ca900d70010f5fd37e5ee9f4ee14170010f5fd2f74ba5cca903f7
  | 7, 3, 13 => 0x1129ed35e5ee9f4ee15270010f5bf2d74fa7706d81f70010f5bf2f74fa7707101f70010f5fd37e5ee9f4ee13370010f5ed37e5ee974bc15270010f5fd37e69e8dcee1527000fe9c4ad74fa770a900d70010f5fd37e6529f4de152787afe9bf2f74ba770a907080010f5fd37e5ee9d0ee0db70010f5fd37e5ee9750a17870010f5fd3795ee9f4ee14d70010f5fd3cb5ee9f4ee13270010f5fd37e5949f4ee13270010f5fd36d5ee9f4ee15270010f603b7e4fa770a90587
  | 7, 3, 14 => 0x10f5ed37e5ee9f4d895270010f5fd37e5ee9f4a90a270010f5fd37e5ee9f50a1bc70010f5fd3755ae9f4ee15270010f5bf2f7516770a901670010f5fd37e5ee9f5141bc70010f5fd37e5ee7706d88670010f5fd37e5ee9f4f395d7000df97ba7d3b85481300d7000001ed35e5ee9f4bc15260010f5ed35e5ee9f4a90b170010f5fd37e5ee9f4a90c37001041fd37e5ee9f4de15270010f5fd2f74fa7709903970010f615b7e58a9f4ee15270010f5fd37e5ee79ca90867
  | 7, 3, 15 => 0x10f5fd37e5ee9f4e58db70010f5fd37e5eea28ee15270010f5ed37e5ee9f4de15270010f5fd37e5ee5485888d70010f5ed37e5ee9f50a1dc70010f5ed37e5ee9f5141dc70010f5bf2f74fa7709401f70010f5fd3d46fcbdd3e95270010f5fd37e5ae9f4bc13270010f5fd37e5ee948ee13270010f5fd3cd57e9f4ee15270010f5fd37e5ee9f4c513270010f5bf27d2a42c43081f70010c5fd37e5ee9f4dc15270010f5fd37e5ae9f4ee12770010f5fd37e5ee7708d8867
  | 7, 4, 0 => 0x10f5fd37e5ee9f4ee14570010f5fd37e6709f4c795270010f5fd37e5ee908ee15270010f5fd37e5ee988ee15270010f5fd35e5969f4ee1527000f69af2f74fa770a900d70010f5ed37e6049f4ee15270010f5fd37e5dc974ee152787afe9e137e4fa770a910380010f57ba7d2a42c41f81f70010f5fd3a96fcbdd3e95270010f5fd37e5ee974ee0d570010f5fd37e5ee9f47b0967000fe9af2f74fa6f0a900d70010f5fd37e6049f4de15270010f5fd3965ee9f4ee1527
  | 7, 4, 1 => 0x10f5fd37e5ee9f4e615270010f5bf2f73b85484302670010f5fd39c6bcbdd3e9dc70010f5fd3bf5ee770a909370010f5fd37e69e8e0ee1527001179fd35e5ee9f4ee0db70010f5fd37e5ee9f4a902d787afe9bf3425ee9f4ee15280010f5fab5e5ee9f4ee15270010f5fd37e6549f50a15270010f5fd37e5ee9f4de14970010f5fd3ba6fcbdcde15270010f5fd35e4fa770a90687000fe9af3024fa770a900d70010f5fd39b6fcbdd3e9dc70010f5fd37e5ee7d0a90867
  | 7, 4, 2 => 0x10f5fd37e5ee9f4a90b970010f5fd37e5ee9f0ee1527000fe9bf2f73b85484680d70010f5fd37e5ee9f4ee10e70010f5fd2f74ba770a904670010f615b7e638b153e9dc70010f5ed37e5ee9f4ee14970010f5fd3685ee9f4ee1527000fe9de37e5ae9f4ee15270010f5ed3ba6fcbdcee15270010f5fd37e5ae9f51a0f670010f5fd37e5f89f4ee1527000df93e9dc2a41840f80d7001151fd37e4ba770a906170010f61a3545ee9f4ee13270010f5fd37e5ee9f5190f67
  | 7, 4, 3 => 0x10f5fd37e5ee9f4ee09870010f5fd35e6749f4c795270010f61137e5ee928ee1527001129fd37e5ee9f4990b170010f5fd37e5b29f4ee15270010f5fd35e5ee6f0a908670010f5fd37e6429f4de10370010f5fd37e5ee9f4ee1537000bdd3e9dc2a40fc0f80d7001151fd2f74ba770a903f70010f5fd35e6a0bdcbc15270010c5fd37e5ee958ee15270010f5fd3b66fcbdcbc1527000fe9c4af7510770a900d7000fe9bf3024fa770a900970010f5bf2f74fa770a901f7
  | 7, 4, 4 => 0x10f5fd37e4fa5cca906170010f5ed35e5ee770a908670010f5fd37e5ee9f4dd15270010f5fd37e5ee9f4d295270010f5ed37e6429f4ee10370010fdbf2f74fa770a901970010f5fd37e5ee9f4cb95270010f5f4b7e5ee9f4ee13270010f5fd37e5ee9f4dc12e70010f5fd37e5ae9f4a90ab70010f5fd3b04fa66ca906170010f5f8b7e5ee9f4e795270010f5fd37e5ee9f50795270010f5fd37e4ba770a906170010f5fd37e5ee9f4ee12570010f5fd37e5ee5e0818fc7
  | 7, 4, 5 => 0x10f5fd37e5eeaa8de0fc70010f5fd37e5ee9f4e393270010f5fd2f74fa5cca903f70010f60ab7e5ee9f4d515270010f5bf2f74bc770a901f70010f5fd37e6a4bdcbc15270010f5bf1dc2a42183081f70010f5fd37e674bdd29152787afe9bf2f74fa770a907180010f5fd37e5ee9f4be15270010f5bf2f74fa5486381f70010f5fd2f74ba770a903f70010f5fd3cb5a69f4ee15270010f5fd37e5ee9e0ee0db70010f5fd37e5ee9f4ee1137000f69af2f74fa770d51527
  | 7, 4, 6 => 0x10f5ed39a6fcbdd3e9dc70010f5fd37e5ee5cca90fb70010f5f4b7e5ee9f4ee13d70010f5fd37e5eeaa0ee0fb7000f69bf35e5ee974ee15270010f5bf31c5ee9f4ee01f70010f57b9dc2a42181f81f70010f5ed37e5ee9f51015270010f5fd3a45ee9f4b815270010f5ed37e5eeaa8ee0fc70010f5fd37e5ee9f4cf15270010f5fd37e6529f4bc1527000fe9bf2f74fa4c85880d70010f5fd37e5ee9f4dc95270010f5fd2e64fa770a903f70010f5fd35e5ee9f4dc1527
  | 7, 4, 7 => 0x10f5fd3755ee9f4e79527000fe9af2f74fa5e0a900d70010f5fd37e6049f4bc15270010f5fd37e66ab2d3e95270010f5ed37e5ee9f4bc15270010f5fd37e5eea78ee13270010f5fd37e5da9f4ee15270010f5fd3795ee9f4ee13270010f5fd37e5ee9f4ee0e0787afe9bf2f74fa770a907080010f5fd37e6729f4c71527000f69bf2f74fa770a900a70010f5fd37e5ee9f4ee11c7001121fd35e5ee9f4ee15270010f5fd37e5ee9f50a17870010f5fd2f74fa770a90427
  | 7, 4, 8 => 0x10f5bf27d3b85482d81f70010f5ed37e5ee9f4fc95270010f5fd37e6429f5101037001165fd37e5ae9f4de15270010f5fd3bf6fcbdcd895270010f5fd37e652974b995270010f5fd37e4fa7707106170010f5fd37e64c9f4bc1527001015c4af74fa770a900d70010f5ed37e5ee9f4a90b870010f5fd37e5ee4c8588867001129fd37e5ee7709908670010f5fd3b06fcbdd29152787afe9bf32a6449f4bc15280010f5bf2f74fa7709001370010f5fd37e5eea8cee0fc7
  | 7, 4, 9 => 0x10f5fd2d74fa7706d83f70010f5fd2f74fa7707103f70010f5f6b7e5ae9f4ee15270010f5fd37e5ee9f4df95270010f5fd3ab738df97ba7d70010f5fd3715ae9f4ee15270010f5bf2f74fa8a8ee01f70010f5fd37e666bdd3e9527001165ed37e5ae9f4ee15270010f5fd37e5ae9f4eb95270010f61a3545a69f4ee15270010f5bf32a4fa5e0a901f70010f614b7e58a9f4ee15270010f5fd37e5ee9f4ee16170010f5fd37e5ee9f4bc14970010f5fd3ba6fcbdcbc1527
  | 7, 4, 10 => 0x10f5fd27d2a42c43083f7000001ed35e5ee974ee15260010f5fd3c76bc9f4ee15270010f5fd37e5ae9f4ee14d70010f5ed37e5ee974b995270010f5fd35e5ee5e0a90867000fe9bf2f73b84c84300d70010f5fd37e6429f4bc10370010f5fd37e5969f51a1dc70010f5fd37e5e29f4ee152700118ded37e5ee9f4eb95270010f5fd37e5dc9f4ee15270010f5fd37e4fa7709406170010f5fd37e5ee9f4ee0d570010f5fd37e5ee9f51713270010f5fd3cb668bdd3e9527
  | 7, 4, 11 => 0x10f5fd37e5ee9f4a90a77000fe9ed35e5ee9f4ee0db70010f60db7e5ee9f51315270010f5fd35e5ee7e4a9086700118ded37e5ee9f4ee14d70010f5fd37e5ae974ee13270010f5fd37e5ee9f4ee15970010f5fd2f74fa770a904670010f5f037e5ee9f4ee0db70010f5fd37e5ee974a90a170010f5f8b7e5ee9f4ee0db70010f5fd2f74fa7709403f70010f61137e5ee92cee15270010f5fd3cf57c9f4ee1527000fe9bf2f74fa770ad00d70010f5fd37e4fa770a90637
  | 7, 4, 12 => 0x10f5fd37e5ee9f4ee0de70010f5fd37e5ee9f4ee10a70010f5fd37e5e49f4eb95270010f5fd37e5ee980ee15270010f5fd37e5ee9e4ee152700108ded35e5ee9f4ee15270010f5fd35e6549f4ee1527000fe93e9dc2a41841f80d70010f5fd37e5ee770a907a70010f5fd37e5a69f4ee13270010f5af2f74fa770a901970010f5fd37e5c69f4ee15270010f5fd37e4fa770a906170010f5fd37e5eeaa8bc0fc70010f5fd37e61e9f4ee15270010f5fd3cb5ae9f4ee1527
  | 7, 4, 13 => 0x10f5fd37e5ee9f4ee13e70010f5ed37e5ee940ee15270010f5fd2f74fa7709a03f70010f5fd37e5ee9f50a17070010f5fd37e5ee9f4ee16370010f5fd35e5ee9f4ee1197000fe9c4af74fa79ca900d70010f5aa2f74fa770a900e70010f5fd3cd57c9f4ee15270010f5fd2d74fa770a90397001061fd35e5ee9f4ee15270000021ebfa6fcca93ea1460010f5fd37e5ee9f4de95270010f5fd37e5ee9f4ee0d670010f5fd35e5ee9c0ee15270010f5fd2f74fa770a903f7
  | 7, 4, 14 => 0x10f5fd37e64e9f4ee15270010f5fd37e5ee9f51695270010f5fbb7e5ee9f4ee1527001015bf2f74fa770a900b70010f6193545ee9f4ee1527000f69bf35e5ee9f4ee15270010f611b5e5ee92cee15270010f5fd37e5ae948ee15270010f5fd37e4fa770b405070010f5fd37e5e49f4ee14d7000f69af2f74fa770a902670010f5fd37e5ee81ca90b17001119fd37e5ee974ee15270010f5fd37e6a0a58ee15270010f5fd37e4fa548638617000fe9c4af74fa7706d80d7
  | 7, 4, 15 => 0x10f5fd2f74fa770a903c70010f5fd2f74fa770a904370010f5f0b7e5ee9f4ee15270010f5fd37e5ee5e0a902a7001165fd37e5ae9f4bc15270010f5fd37e6389f4ee06170010f5dfaf7482770a901f70010f5fd37e5ee974a90c870010f5fd37e5eeae8bc15270010f5af2f74fa7709901f70010f5fd1dc2a42183083f70010f5fd37e65c9f4ee15270010f5fd3d96fcbdcbc15270010f5fd37e6509f4ee15270010f5fd2f74fa5486383f70010f5fd3755ee9f4ee0db7
  | 7, 5, 0 => 0x10f5f2b7e5ee9f4ee13270010f5fd3bf5ee904d295270010f5fd35f5ee9f4ee1527000df97ba7d3785480f80d7001151fd37e5ee974de15270010f61a3545ae9f4ee15270010f5fd31c5ee9f4ee03f70010c5fd37e5ee9f4ee12b7000fe9bf2f740e770a900d70010f5fd3bf6fcbdcbc15270010f5fd37c5ee9f4ee15270010f5f2b7e5ee9f4e395270010f5fd37e5eea40ee15270010f5fd37e5ee9f51a0f570010f5fd35e5ee9b0ee15270010f5fd37e5ee5e0890fc7
  | 7, 5, 1 => 0x10f5fd37e668bdd3e9327000df98127d3b85480f80d7001041fd37e5ee974ee15270010f5bf2cb4fa770a901f7001151ed37e5ee974ee15270010f5fd37e5ee974d895270010f5fd37e6529f4b995270010f60db7e5ee948d515270010f5fd37e5eea4cbc15270010f5fd37e5eea30ee1527000fe9bf2f74fa770ae93270010f5fd37e5ee770a90897000fe9bf2d74fa770a900270010f5fd37e652974ee15270010f5fd35e5ee974a90b170010f5fd37e5eea20bc9527
  | 7, 5, 2 => 0x10f5ed3b05ee9f4cd95270010f5fd37e5eea04ee15270010f5feb7e5ee9f4ee15270010f5fd37e5ee9f4c295270010f5ed37e5ee974ee15270010f5fd37e5ee9f50a17370010f5f4b7e5ae9f4ee15270010f5fd37e5ee974de15270010f5ce37e5ee9f4ee01f70010f5fd37e5ee9f50717870010f5fd37e5ee9750a1dc70010f5fd3c7756df93e95270010f5f6b7e5d49f4ee15270010f5fd37e4fa770a906970010f5fd3715d49f4ee15270010f5bf27d3b85483401f7
  | 7, 5, 3 => 0x113dfd35e5ee9f4de15270010f5fd37e5ee5e0a905470010f5bf2f73785484301f70010f5ed3b86fcbdcee1527000001ed35e5ee9f4ee15260010f5fd27d3b85482d83f70010f5fd37e5ee9f46d8ab70010f5ed37e5ee9f4b995270010f5bf3505ee5e0a901f70010f5fd37e5ee9f4a90b370010f5fd37e6a0bdcbc10e70010f5fd37e5cc9f4de15270010f5fd37e5ee9491a1527000fe9af2f74ba770a900d70010f5fd37e604974ee15270010f5fd37e4fa8a8ee0617
  | 7, 5, 4 => 0x10f5fd37e5ee9f8ee15270010f5c4af74fa770a901f700113ded35e5ee9f4ee15270010f5fd37e5ee9f4eb15270010f5fd37e5ee974ee14970010f5fd37e5ee9f4a90a170010f5fd2f74fa8a8ee03f70010f5fd37e5ee5e0a90787000fe9bf2f750c770a900d70010f5fd37e67cbdd3e95270010f5ed37e5cc9f4ee15270010f5fd37e5ee9f4a904c70010f5fd37e5ae9f4e39527001091fd37e5ee9f4ee15270010f5fd32a4fa5e0a903f70010f5bf33a4fa63ca901f7
  | 7, 5, 5 => 0x10f60dbfa6fcbdd3ea147001101ed37e5ee9f4ee15270010f5fd37e642974ee10370010f5fd2f751a770a903470010f5bf2f74fa6e0a901f70010f5bf2f74fa770a901c70010f5fd3a15ae9f4ee112700118ded37e5ee9f4ee1327000fe9bf2f750a770a900d70010c5fd37e5ee964ee15270010f5fd37e648bdd3e95270010f5fd37e5eeaa8ee10e70010c5fd37e5ee9f4a90b170010f5fd37e5ee9f4ee1467000fe9bf2d74fa5485880d70010f5fd37e5ae9f4ee1327
  | 7, 5, 6 => 0x10f5fd37e5eeae0bc15270010f60db7e5ee9f4d51327000fe9bf2f74fa74ca900d70010f5fd37e5ee7d8a908670010f5fd35e5ee9f4c595270010f5bf2f74fa7a8a901570010f5fd37e5ae9f4ee13d70010f5fd37e5ee9a0e395270010f5fd37e4fa63ca904b70010f5fd37e5aea78ee15270010f5fd3795ae9f4ee1527000fe9ed37e5ee9f4de1327000f69af3545ee9f4ee15270010b5fd37e5ee9f4ee15270010f5fd3835ee9f4ee1527000fe9af2d74fa974ee1527
  | 7, 5, 7 => 0x1125ed37e5ee9f4ee15270010f5fd3cf5a69f4ee15270010f5ed37e690bdcee15270010f5fd37e5ee9751015270010f5fd37e5ee9f4ea15270010f5fd37e4fa7c0a905270010f60db7e660bdd3e95270010f5fe37e5ee9f4ee15270010f5fd37e5ee9f4c015270010f5fd37e5eea4cee0cc70010f5fd37e5ae9f4de0db70010f5fd37e5ee9f4de0e270010f5fd37e696bdcee15270010f5fd37e5ee9a0ee13270010f5fd37e5ae54858886700118ded3795ee9f4ee1527
  | 7, 5, 8 => 0xfe9bf2f75105485880d70010f5fd37f5ee9f4ee15270010f5fd37e5eeaecbc13270010f5fd37e5ee9f4a90c870010f5fd37e5eea20ee13270010f5fd37e5c49f4e395270010f5fd37e5ae9f51715270010f5fd37e5e49f4ee13270010f609b7e630bdd3e9dc70010f5fd37e5ee9d0e995270010f5fd37e5ee9f4970b17000df97ba7d2f05480f80d7001151fd37e5ee974bc15270010f5ed37e5ae9f4ee0db70010f5ed37e5ee9f4ee0e270010f5fd37e6a0ce8bc1527
  | 7, 5, 9 => 0x10f5fd35e5ee5e0a90fc70010f5fd37e5ee954ee15270010f5fd35e4fa7709906170010f5fab7e5dc9f4ee15270010f5fd3715ee9f4ee0db7000fe9bf2d73b85484300d70010f5fd3bb6fcbdcbc15270010f5ed37e4fa5485886170010f5fd37e5c49f4ee13270010f5fd3a16fcb2d3e9dc70010f5fd37e694bdca90b170010f5fd37e5ee9f4eb8db70010f5fd37e5ee9f4da95270010f5fd37e5ee964ee12e70010f5ee2f74fa770a903f70010f5fd37e5ee9f4de1287
  | 7, 5, 10 => 0x10f5fd37e5ee974a90b870010f5fd3795e49f4ee15270010f5fd37e5ee9b8ee152787afe9e7bbb5ee9f4ee15280010f5ed2f74fa5485883f70010f5fd37e6529f4ee15270010f5fd35e5ee9f4a90b170010f5fd37e5ee74ca908670010f5fd37e5ee9f51a0f07000fe9bf2d74fa770ae80d70010f5fd37e5ee974bc15270010f5fd3bf482770a906170010f5f6b7e5ee9f4ee0db70010f5fd37e5ee9f4ef95270010c5fd37e5ee770a908670010f5ed37e5ee9f4ee1287
  | 7, 5, 11 => 0x10f5fd37e5ee9f50a1dc70010f5fd37e5ee9f5141dc7000fe9bf2f74fa79cde15270010f5e3b7e4fa770a901f70010f5fd35e5ee770a908070010f5bf2f72f05484301f70010f5fd37e5eeaa8ee0ee7000fe9bf27d3785483080d70010f5fd37e5ee974fc9527000fe9bf2f74fa788a900d70010f5fd37e5ee9f4d89527000fe9bf2f74fa7709700d70010f5fd37e5ee9f4f095270010f5fd37e5cc9f4bc15270010f5fd37e5ee9f4bc09a70010f5fd35e5ee964ee1527
  | 7, 5, 12 => 0x10f5ed37e5ee9f4ee15270010f5fd37e5eea8cbc15270010f5fd37e4fa5e0a904d70010f5fab7e4fa770a90617000fe97ba7d3785481f80d7000f69af2f74fa928ee15270010f5fd37e5eeae8b995270010f5fd37e5ee9f4c41527000f69bf27d3b85483080d70010f5f737e5ee9f4ee15270010f5fd37e5ee9f4ec95270010f5fd37e5ee9f4de15270010f5fd36d5ee9b0ee1527001165fd37e5ae974ee1527000fe9bf34a5ee770a900d70010f5fd37e5ee770b58787
  | 7, 5, 13 => 0x10f5fd27d3b85483403f7000f69af2f75769f4ee1527000fe98127d3b85481f80d70010f5fd37e5ee9c0ee14570010f5fd2cb4fa770a903f70010f5fd3bf6fcbdcb995270010f5fd3ca5ae9f4ee1527000f697ba7d3b85481f80d7001179fd35e5ee9f4e995270010f5fd37e5ee98cee1527000fe9af2f74fa770a900d70010f5fd37e6049f4ee15270010f5fd39c6fc9f4ee06170010f5fd37e5ee9f5198f570010f5fd3cb5ee9f4ee0db70010f5bf2f73f25484301f7
  | 7, 5, 14 => 0x10f5fd37e5969f4ee0fc70010f5fd37e3785484306170010f5bf32a4fa770a901f70010f5fd37e5ee9f4ee14970010f5fd37e6a05e0a906170010f5fd37e5ee7709708670010f5fd37e5ee9f51a1ac70010f5fd3ba6fcbdcee15270010f5fd39c5ee9f4ee03f70010f5fd37e5ee9f50a0c770010f5fd37e5d49f4ee13270010f5faaf74fa770a903f70010f5fd37e64c9f4ee15270010f5fd37e5eeabcbc15270010f5fd37e6429f4ee10270010f5fd37e5ee9f4e79327
  | 7, 5, 15 => 0x1015bf2f74fa5485880d70010f5af2d74fa770a901f70010f602b7e5ee9f4ee13270010f5fd37e6549f4cb95270010f5fd3505ee5e0a903f70010f5fd3894fa770a906170010f5ed37e3b8548430617000fe9bf2f7510770ae80d70010f5fd37e5ee9f50115270010f5ed37e5ee9f4a90c770010f5fd3635ee9f4ee15270010f5bf2f74e0770a901f7001045ed35e5ee9f4ee15270010f5fd3c85ee9f4ee15270010f5fd2f74fa7706d83970010f5fd35e5ee9d0ee1527
  | 7, 6, 0 => 0x10f5fd35e5ee9f4ee15d70010f5fd37e5ee92cbc13270010f5fd37e5a89f4ee15270010f5ed2f73b85484303f70010f5fd37e5eea64ee15270010f5fd35e5ee770a908670010f5fd37e6429f4ee10370010f5fd35e5a49f4ee15270010f5fd37e5ae9f4bc0db70010f5fd37e5ee948ee0db70010f5fd37e5ee9f4bc0e270010f5fd37e638bdd3e9bc700113dfd36d5ee9f4de15270010f5fd33a4fa63ca903f70010f5fd37e6409f4ee10270010f5fd2f73785484303f7
  | 7, 6, 1 => 0x10f5fd37e668b5d3e95270010f5fd3a35ee9f4bc15270010f5fd37e6409f4ee10370010f5fd2f74fa6e0a903f70010f5fd37e4fa770a905a7000f69af2f74fa770de1527000fe9c2af74fa770a900d70010f609b5e5ee9f4ee12070010f5fd37e5ee9f4bc12870010f5fd35e5ee9f4e595270010f5fd37e5ee9f51a18b7000fe9c22f74fa770a900d70010f5f2b7e5ae9f4ee15270010f60937e5ee9f4ee11f70010f5fd37e4fa6e0a906170010f5ed37e638bdd3e9dc7
  | 7, 6, 2 => 0x10f5fd2f74fa5f4a903f70010f5fd37e5ee9f50a0f170010f5ed37e6549f4bc15270010f5ed37e4fa770a905b70010f5fd37e6a08e0a90b170010f5fd37e5ee9f5151bc7000fe9bf27d2f05483080d70010f5fd37e5bc9f4ee15270010f5fd37e6549f50a17870010f5bf2f74ba5485881f70010f5fd37e4fa6f0a905b70010f5fd39a6fcbdd3e9dc70010f5fd37e5ee9f51015270010f5bf2f74d8770a901f70010f61a3545ee9f4ee0db70010f5fd37e5eeaa8ee0fc7
  | 7, 6, 3 => 0x10f5b4af74fa770a901f70010f5fd37e5ee9f4a90b87001015bf2f73b85484300d70010f5fd37e5eea44ee1527000f69af2f74fa92cee1527000fe97ba7d2f05481f80d70010f5fd37e5c09f4ee1527000fe9bf2f74ba770a908070010f61a3fa78e9f4ee15270010f5ed37e5ee9f5151dc70010f5f2b7e5ee9a0ee15270010f5fd37e5ee5e0a911b70010f5fd37e5ee9f4bc15270010f5fd3bd6bcbdcbc15270010cded37e5ee9f4ee15270010f5f4b7e5ee9f4ee0db7
  | 7, 6, 4 => 0xfe9bf2f74fa36c5880d7000fe9bf350470770a900d7001165fd37e5ae9f4ee15270010f5fd2bf4fa770a90277001151fd37e5ee974b9952700113dbf2f74fa6f0a901f700118ded37e5ae9f4ee15270010f5fd37e5ee9f4f393270010f5fd37e5ee9f4a08b170010f5fd37e5eea24ee15270010f5fd37e5ee9f4e38db7001015bf2f74fa770ae80d7000fe9d5b7e5ee9f4a900d70010f5fd35e5ee9e0ee15270010f5fd37e5ee9f4fc9527000df97ba5d3b85480f80d7
  | 7, 6, 5 => 0x10f5fd37e5969f4ee12070010f5fd37e3f25484306170010f5eeb7e4fa770a906170010f5fd2f72f05484303f787afe9e7b7e5ee92cbc15280010f5fd37e5ee974b995270010f5fd37e5ee770b5086787b04dfd3c76fc9f4ee152887afe9bf2f74fa62ca907680010f5fd3b05ee974cd9527000fe9ed37e5ae9f4de15270010f5fd36d5ee9f4a90b170010f5fd37e5ee9f50b15270010f5fd37e2f05484306170010f5f2b7e5c49f4ee15270010f5fd3cf57e9f4a90b17
  | 7, 6, 6 => 0x10f615b7e58a9f4a90b170010f5fd37e5ee9f5071dc70010f5fd3ab6fcbdca908670010f5fd37e5eea78ee0db70010f5fd37e696b2cee15270010f5fd37e5fa9f4ee15270010f5fd37e5ee8d1038f670010f5fd3795ee9f4ee0db70010f5fd37e5ae9a0ee1527000fe9bf2f74fa770a080d70010f5fd2f74be770a903f70010f5fd37e5cc974ee15270010f5fd37e638bdd3e97870010f60db7e5ae9f4d515270010f5fd3c74fa770a903f70010f5bf2f74fa770a901d7
  | 7, 6, 7 => 0x10f5fd37e4e0770a906170010f5fd37e5aeaecbc15270010f5fd37e5aea20ee1527000f69af2f74fa770bc15270010f5bf2f74fa62ca901f70010f601b7e5ee9f4ee1527000fe9b6af74fa770a900d70010f5fd37e5ee36c5888670010f5fd37e5ee9f4d315270010f5fd37e5ee5e0a90ff70010f5bf2f74fa7709902670010f5fd3bf6fcbdca90c770010f5fd37e698bdcbc15270010f5fd2f73f25484303f7000fe9e7abf4fa770a900d70010f5bf27d3b8548308197
  | 7, 6, 8 => 0x10f5fd37e5ee770a088670010f5fd37e4fa5e0a905b70010f5fd37e62c9f4ee15270010f60737e58a9f4ee15270010f5fd37e5ee9f5170db70010f5fd3bf5ee904de15270010f5fd3b76fcbdcee15270010f5fd35e5ee9f4de13270010f5fd32a4fa770a903f700118ded37e5e49f4ee15270010f5fd37e4fa670a90617000f69bf2f74fa770a904670010f5fd39f5ee9f4ee11270010f5fd37e5ee93cee15270010f57ba7d3b85481f81970010f5fd3bf6b2bdcee1527
  | 7, 6, 9 => 0x10f5fd37e5ee9f5151787000fe9bf2f73b836c4300d7000fe9bf2f74fa79cae80d70010f5fd37e5ee940ee15270010f5fd37e5b6770a908670010f5fd37e5ee9f4a28b170010f5ed3bf5ee904ee15270010f5fd37e5ee988a90b170010f611b7e496770a9061700112dfd37e5ee974bc15270010f5ed35e5ee9f4ee13270010adbf2c54fa770a900d7000fe9ed37e5ee974ee13270010f5f837e5ee9f4ee1527000fe9bf2f73ce5484300d70010f5fd2f74e0770a903f7
  | 7, 6, 10 => 0x10f5bf2f74fa5485881f70010f5fd37e5969f4de1527000f69bf2f74fa6f0a900d70010f5fd37e5ee9f4870b170010f5fd37e5ee7709908d70010f5fd37e5ae974ee0db70010f611af7496770a903f70010f5fd37e5ee974ee0e270010f5fd37e5ee9f4e594170010f5fd36d5ee770a908670010f5bf2f72f05487e01f70010f5bf27d3b84c83081f7000fe9af2f74fa770a902670010f5fd37e6889f4ee15270010f5fd3cf57e770a908670010f5fd37e5ee9f4ee13f7
  | 7, 6, 11 => 0xf69bf3024fa770a900d70010f5fcb7e5ee9f4ee15270010f5ed37e5969f4ee15270010f5fd39c6fcbdd3e9bc7000f69af2f757e9f4ee15270010f5fd37e5eeadcbc15270010f5fd37e5c49a0ee15270010f57ba7d3b84c81f81f70010f5bf2f74b2770a901f70010f5fab7e5ee9f4de152700112dfd37e5ee9f4de15270010f5bf2f74fa770a902170010f5f8b5e5ee9f4ee15270010f5fd37e4fa6f0a906870010f5fd37e4d8770a90617000fe9bf3024fa6f0a900d7
  | 7, 6, 12 => 0x10f5fd3735ee9f4ee1527000f69bf2f74fa8c4ee15270010d5fd37e5ee9f4ee15270010f5ed39c6fcbdd3e9dc70010f615b7e58a770a908670010f5fd2f74d8770a903f70010f5fd37e5ae9f4e795270010f5fd37e5ee920ee15270010f5fd37e5ee974ee12870010f5fd37e5a69f4ee0db7000fe9bf2f74fa770a280d70010f5bf2f73b85484001f70010f5fd3bf6fcca8bc15270010f5ed37e4fa770a906870010f5fd37e4ba548588617000f69d735e5ee9f4ee1527
  | 7, 6, 13 => 0x10f5fd3ba738df97b9dc7001131fd37e5ae9f4ee15270010f5ed37e6a0bdcbc1527000001ed2f74fa770a904660010f5fd37e5ee770b495270010f5fab7e5ee9f4ee1497001129fd37e5ee9f4e39327000df97ba7d3b85480f80d70010f5fd37e5ee9f4e41527001151fd37e5ee974ee15270010f5fd37e4fa770a90667000fe9bf2f74fa7708700d70010f5fd2f74ba5485883f70010f5fd37e5ee81ccd95270010f613bfa79e9f4ee15270010f5fd37e6a0bdd0a1787
  | 7, 6, 14 => 0x10f5ed3895ee9f4ee1527000fe9bf2f74fa65ca900d70010f5fd37e5ee770a909b70010f5fd37e5ee9f4ee0317000fe9bf25d3b85483080d70010f5fd3694fa770a906170010f60ab7e5ee9f4b895270010f602b7e5ae9f4ee15270010bdfd37e5ee9f4ee15270010f5fd37e5ee9f4ee15570010f5ed37e6749f4c795270010f5fd3895ee9f4de15270010f5fd37e5ee9f4ee15c70010f5fd37e5ee9f4ee0ea70010f5ed37e5ee6f0a9086787afe9e137e5ee9f4bc1528
  | 7, 6, 15 => 0x10f5fd37e5ee9f4ee12f70010f5af2f74fa7706d81f70010f5fd37e5ee9f4d915270010f5fd37e634b5d3e9dc70010f5fd2f74fa7b8a903270010f5fd3b05ee9f4cd95270010f5fd37e5ae92cbc1527000f69af2f74fa904ee15270010f5fd37e5ee770a288670010f5fd37e5ee974ee15270010f5bf2f74e8770a901f70010f5fd3896049f4ee15270010f5fd36f5ee9f4ee152700113dfd37e4fa6f0a90617000fe9bf2f74fa694a900d70010f5fd3a15ee9f4ee1117
  | 7, 7, 0 => 0x10f5fd3905ee9f4a90a670010f5fd35e5ee9f4bc132787afe9e5af74fa770a906180010f5bf2f73b85484301f70010f5fd37e5d09f4ee15270010f5fd37e5ee7708708670010f5ed37e5ee9f4dc1527001149fd35e5ee9f4ee152700113dfd2f74fa6f0a903f70010f5fd37e5cc9f4ee15270010f5fd37e5ee9f4ee09a70010f5fd37e5ee9f4cc15270000021ebfa6fcbdcbc11b60010f5fd3b86fcbdcee1527000fe97ba5d3b85481f80d70010f5fd37e5ee9f4b99527
  | 7, 7, 1 => 0x10f5fd37e5ee9f4ee05170010f5fd37e5ee9f4ee13c7000fe9bf2f74fa850bc00d70010f5fd37e668bdd3e8db70010f5fd37e5ee694a908670010f5fd37e674b313e95270010f5bf2f74fa72ca901f70010f5fd37e5ee9f4fa95270010f5fd37e5ee65ca908670010f5fd37e4fa770a904d70010f5fd37e5ee974a90c770010f618b545ee9f4ee1527000f69af3215ee9f4ee15270010f5f2b7e5ee9f4ee0db70010f5fd3bf5ee904bc15270010f5bf2f74fa770ae81f7
  | 7, 7, 2 => 0x10f5fd37e4fa5e0a90687001179af2f74fa770a901f7000fe9bf3024fa5e0a900d70010f5fd37e5dc9f4a90b170010f5fd37e5ee818ee15270010f5fd35e5ee9f51a0f670010f5fd37e5969f4bc1527000f69bf2f74fa5e0a900d70010f5fd37e5ee9f46a8b170010f602b7e5eea20ee15270010f5fd37e638bdd2e9dc70010f5fd37e5ee9f4bd15270010f5fd37e4fa62ca906170010f5fd37e5ee5e0a904970010f5fd37e5ee9f4a90ba7000f69bf2f74fa974ee1327
  | 7, 7, 3 => 0x10f5fd37e5ae9f4ee0db70010f5fd37e5ee9f4ee0e270010f5fd37e690bdcee15270010f609b7e5ee9f4ee0e670010f5fd37e5ae9f4f395270010f5fd37e69abdcbc1527000f69af2f74fa770a911170010f5fd37e5ee974fd15270010f5fd37e5ee9f51812870010f5fd39c6fcbdd3e97870010f5fd37e5ee9f4f015270010f5fd2f74fa62ca903f70010f5fd37e5ee9f51710370010f5fab7e5ee9f4bc15270010f5fd36c5ee9f4ee15270010f5fd37e5ee9f4ee1517
  | 7, 7, 4 => 0xfe9bf2ee4fa770a900d70010f5fd37e5ac9f4ee1527000fe9ed3795ee9f4ee1527000fe9bf2f74fa7706a80d70010f5fd3c76fc9f4de15270010f5fd37e5ee5e0a90917000fe9c4af74fa770a900a70010f5fd37e2f05487e06170010f5fd37e6749f4a90c270010f5fd37e5ee850bc08670010f5fd37e5ae9f4ee11b70010f5fd37e5d29f4ee15270010f5fd37e5ee9f50617870010f5fd37e5ee9f4f915270010f5fd2f74fa5485884670010f5fd35e5ee9f4a90ab7
  | 7, 7, 5 => 0x10f5fd37e4b2770a90617000fe9af2f74fa770a900b70010f5fd37e5ee9f4ee12870010f5ed3c76fc9f4ee15270010f5fd3c56bc9f4ee15270010f60937e5ee9f4ee12070010f5fd3895ee9f4bc15270010f5fd37e654974bc15270010f5bf2f74fa770a902270010f5ed37e5ee5e0a908670010f61537e58a9f4ee15270010f5fd37e4fa5485886170010f5fd37e5ec9f4ee15270010f5fd37e4ba770a905b70010f5bf2f74f0770a901f700118ded37e5ee9f4ee0db7
  | 7, 7, 6 => 0x10f5fd2f74b2770a903f70010f5bf2f74fa6f0a901970010f5fd3c7774df8ee15270010f5fd37e69cb5cbc1527000fe9bf2f74fa770ac80d7000fe97ba7d3b85482300d70010f5ed37e5ee7e4a908670010f5fd37e5dc9d0ee15270010f5fd2f74fa5485883f70010f5fd37e3b85484006170010f5fd3a35ee9f4ee15270010f5fd37e5ee9f5181527001065ed35e5ee9f4ee15270010f5fd37e5ee975151dc70010f5fd2f72f05487e03f70010f5fd27d3b84c83083f7
  | 7, 7, 7 => 0x10f5fd37e5ee9c0de152700106ded35e5ee9f4ee15270010f5fd37e5ee7706a8867000fe9bf27d3b85483080d70010f60837e5ee9f4ee12070010f5fd2f73b85484003f7000fe9bf2f74fa770710d570010f5fd3785ee9f4ee152787afe9bf2f758a92cbc15280010f5fd37e6549f4de15270010f5bf2f75165e0a901f70010f5fd37e5ee9a0ee0db70010f5fd37e6549f50a1dc70010f5fd37e5ee9f4bb95270010f60db7e5ee9f4d50db70010f5bf2d74fa770a90267
  | 7, 7, 8 => 0x10f5fd37e5ee8b90115270010f5ed37e5ee9c0ee1527000fe9bf2f74fa7709900570010f5fd37e5e49f4ee0db70010f5fd37e5ee9f4ec15270010f611b7e5ee92cd895270010f5ed37e5ee9f4ee12670010f5fd35e5ae9f4de15270010f5fd37e5eea20f395270010f5fd37e5ee9f4ee13170010f5fd37e5ee9f4ee15270010f5fd37e5ee770a90777000f69bf35e5ee9f4a90b1787afe9bf2f740e770a90b180010f5ed37e6549f4ee15270010f5fd37e5dc770a90867
  | 7, 7, 9 => 0x10f5fd37e5ee9f4ee02f70010f5fd35e4fa7706d86170010f5fd2f73b85484304670010f611b7e5ee92cde15270010f5fd37e5c49f4ee0db70010f5fd37e5ee9f4f795270010f5ed35e5ae9f4ee15270010f5fd2f74fa7708902e70010f5fd37e4e8770a90617000fe9ed37e5ae974ee15270010f5fd37e5ee9f4ee13470010f5fd37e5eeaecbc0db7000fe97ba7d3b85481f80d70010f5fd37e5eea20ee0db70010f5fd38b6fc9f4ee15270010f5fd37e5ee9f5089787
  | 7, 7, 10 => 0x10f5fd37e5ae770a908d7000f69af2f757c9f4ee15270010f5fd37e5ee9f4a90c770010f5fd2f74e8770a903f70010f5fd37e5ee9f4ee0dc7001165ed35e5ee9f4ee15270010f5fd37e5ee9f4ee15e70010f5fd35e5ee9f4eb95270010f5bf2f74fa6f09901f7001129f2b7e5ee9f4ee13270010f60dbfa6fcbdd3ea2a70010f5fd37e5ee81cee13270010f5fd37e5ee9f52295270010f5fd37e5ae9f4ca95270010f5fd37e5eea40a90b170010f5fd37e5ee9f50f9527
  | 7, 7, 11 => 0x10f5fd37e4fa72ca906170010f5fd35e5ee9f4ee14d70010f5fd2f73b85484303f70010f5ed37e5ee9b0ee15270010f5f8b7e5ee9f4ee1457001081fd37e5ee9f4ee13270010f5ed37e5a29f4ee15270010f56ba7d3b85481f81f70010f5fd37e4fa770ae86170010f60137e5ee9f4ee15270010f5fd37e5ee9b0de1527000fd5bf35e5ee9f4ee15270010f5fd37e5ee978ee1527001179fd35e5dc9f4ee15270010f5f6b5e5ee9f4ee15270010f5fd37e3b8548430617
  | 7, 7, 12 => 0x10f5fd37e5ee94cee15270010f5bf2f74fa770a901e70010f5fd37e5ee9f4ee14b7000fe9bf2f75105e4a900d70010f5fd3c76fc9f4bc15270010f5fd35e5ee974ee13270010d218b545ee9f4ee15270010f5fd37e5eea1cee15270010f5ed37e5ee974a90b170010f5fd3cb694bdcee1527000fe9dfb7e5ee5e0a900d70010f5fd2f74fa770ae83f70010f5fd37e5ee9f4ef152700111dfd37e5ee9f4ee13270010f5fd37e638bdd3e9dc70010f609b7e4fa770900617
  | 7, 7, 13 => 0x10f5fd37e5ae9f4990b170010f5fd3645ee9f4ee0db70010f5fd2f74fa7b0a903f7001129fd37e5ae9f4ee1327000f69af2f74fa770a901f70010f5fd37e4fa770b30617000fe9c4b5e5ee9f4ee15270010f5fd37e5d49f4ee0db7001179fd35e4fa770a90617000f69bf35e5ee770a908670010f5fd37e5ee9f50997870010f5fd37e5ee9f4fd15270010f5fd37e5ee9f4e78db7000001ed35e5ee9f4a90b160010f609af74fa7709003f70010f5fd2f74fa72ca903f7
  | 7, 7, 14 => 0x10f5fd37e4ba770a906870010f5fd37e5ee99cee1527000fe9bf3024ba770a900d70010f5fd37e674bdd0395270010f602b7e5ee9f4ee0db70010f5fd37e4fa770a905b70010f5fd37e596974ee1527000f69bf2f74ba770a900d70010f5bf2f74fa5e0a901970010f5ed3695ee9f4ee1527000f69af2f75889f4ee15270010f602b7e5ee9f4f395270010f615bfa7969f4ee15270010f5bf2c54fa770a90107000fe9bf2f74ba6f0a900d70010f5fd3695ee9f4de1527
  | 7, 7, 15 => 0x1fab5e5ee9f4ee15260010f5fd3af5ee9f4cd95270010f5fd37e5ee92cbc0db70010f5fd37e5ee9ecee15270010f5fd37e4f0770a9061700112dfd37e5ee9f4b995270010f5fd37e5ee9c0bc15270010f5fd37e5ee9f5151dc70010f5fd39c6fcbdd2e9dc70010f5fd3745ee9f4ee15270010f5fd37e5ee9f4ee04f70010f5fab7e5ee974ee152700113ded37e5ee9f4de152700112dfd37e5ee974ee15270010f5fd37e632bdd3e9dc70010f5fd37e6549f4bc1527
  | 7, 8, 0 => 0x10f5fd37e5ee9f5171127001129fd37e5ee9a0ee13270010f5fd37e5ee9f4e993270010f5fd37e5ee9f4ba95270010f61a3545ee9f4ee12e70010f5fd37e5ee9f4ee11870010c5fd37e5ee9f4ee13270010f5fd35e5ae9f4bc1527000fe9bf2d74fa7709900d70010f5fd35e5ee948ee1527000e257ba7d3b85480f80d7000fe9bf2f74fa5485080d70010f5fd37e5d69f4ee15270010f5fd3755ee9f4ee14570010f5fd37e5ee9f4dd95270010f5fd37e5c89f4ee1527
  | 7, 8, 1 => 0x10f5fd37e4fa770b386170010f5fd37e5ee9f4ff15270010f609bfa6fcbdcbc0fc70010f5fd3cb4fa770a910370010f5bf2f74fa5e09901f70010f5fd37e5ee9f50a18b7000f69bf2d74fa974ee15270010f5fd37e6a0bdcd895270010f5fd3895ee974ee1527001165fd37e5ae9c0ee15270010f5baaf74fa770a901f70010f5fd37e4fa770a903770010f611b7e5ee92cbc15270010f5fd37e674974c79527001161ed37e5ee9f4ee15270010f5fd2f74f0770a903f7
  | 7, 8, 2 => 0xfe9bf2f7510770a900870010c5fd37e5a09f4ee15270010f5fd37e5ee9a4ee15270010c9ed35e5ee9f4ee15270010f5fd37e5ae7709908670010f5fd37e5ee974dc15270010f5fd37e5ee5485088670010f5fd37e5f69f4ee1527001129fd37e5c49f4ee13270010f5fd37e5ee9b0bc15270010f5ed37e5ee9f4c595270010f5fd37e5ee9f4a90c670010f5fd37e5ee9f4d115270010f5fd37e5ee9f4c915270010f5fd37e6a0bdd0a1dc7000001ed35e5ee770a90866
  | 7, 8, 3 => 0x10f5fd37e5ee9f4f38db70010f5fd37e5ee9a0ba15270010f5fd37e4fa6f09906170010f5fd37e5ee9f5179b170010f5fd37e5ee850bc0fc70010f5fd37e5ee9ccee15270010f5ee37e5ee9f4ee15270010f5fd35d5ee9f4ee15270010f5bf2f74fa8d07b01f70010f5bf2f74fa770a902470010f5f4b5e5ee9f4ee1527000fe9af2f74fa770a900170010f5bf2f74fa770b001470010f5fd3be6fcbdcbc15270010f5fd37e5ee9f4ee11e70010f5fd37e3b8604a90617
  | 7, 8, 4 => 0x10f5fd2f7482770a902a70010f5fd3695ee9f4bc15270010f5fd2f74fa6f09903f700115dfd37e5ae9f4ee15270010f5bf2f74fa5485581f70010f5fd37e5ee964de15270010f5fd35e5ee9f4e395270010f5fd37e5ee9f4f215270010f5fd37e4fa770a906070010f5ed37e5ee5e0a90fc70010f5ed37e4fa7709906170010f5fd37e694bdcee13270010f5f6b7e5ee9f4ee14170010f5fd37e5ee9f50a0b170010f5fd3715ee9f4ee1417000fe9bf2f75107709900d7
  | 7, 8, 5 => 0x10f5fd37e6549f4b81527000fe9bf2f74fa6c4a900d70010f5ed2f74fa7709903f70010f5ed37e5ee964ee15270010f5fd3bf5ee904ee15270010f5fd3a86fcbdd3e95270010f5fd37e5ee6f0a90807000fe9af2f74fa5485880d70010f5ffb7e5ee9f4ee15270010f5fd37e6049f4a90b170010f5fd37e5ee5e0a90fa70010f5fd35e5ee9f4ee13270010f5fd37e4fa770a905f70010f5fd3614fa770a906170010f5ed37e5ee9f4a90b17000fe9bf2f74ba5e0a900d7
  | 7, 8, 6 => 0x10f5fd37e628bdd3e9dc7000fe9ed35e4fa770a906170010f5fd3635ee9f4a90b170010f5bf2f74fa7706d82670010c5fd37e5a69f4ee15270010f5fd37e5eeaa4ee0fc70010f5fd37e5eeaa8c58fc7000fe9bf2f74fa6f0a900d70010fdaf2f74fa770a901f7001115fd37e5ee9f4de1527000fe9bf2f74fa850ee00d70010f5fd37e5ee9f4a48b170010f5fd3ba6fcbdca90b170010f5fd37e664b5d3e95270010f5f8b7e4fa770a906170010f5ed37e5ee770a90807
  | 7, 8, 7 => 0x10f5fd37e5ee974cb15270010f5fd35e5ee9f4de0db7001175fd35e5ee9f4ee15270010f5fd37e5ee9d0de15270010f5fd35e5ee5485888670010f5fd39c6fcbdd3e9dc70010f5fd37e6429f4818b170010f5fab7e5ee9f4ee15270010f5fd3c76fc974ee15270010f5fd35e5ee9f4ee13d70010f5fd37e4fa770a90687000fe9bf3024fa770a900d70010f5fd37e5969f4ee1527000f69bf2f74fa770a900d70010f5fd35e5eea78ee15270010f5f8af74fa770a903f7
  | 7, 8, 8 => 0xfe9c4a7d3b85483080d70010f5fd37e6749f4c795270010f5fd35e5ee9f51715270010f5fd37e5ee6f0a908670010f61a3ab6a8bdd3e95270010f5fd37e5ee850ee08670010f5fd37e6a0bdcbc15270010f5ed35e5ee9f4ee0db70010f5fd37e5ee9f4ee14270010f5fd37e5ee9f5061dc70010f5bf2d74fa6f0a901f70010f5ed37e5ee9d0ee15270010f5fd37e5ae81cee1527000fe9bf2f74fa770a480d70010f5fd37e5ee6c4a90867000fe9dd37e5ee770a900d7
  | 7, 8, 9 => 0xfe9bf3214fa7708180d70010f5fd37e6429f4ee0ec70010f5fd3895ee9f4ee15270010f5fd37e654974ee15270010f5ed37e5ee770a908670010f5fd37e5ee9d0ee1497001081fd37e5ae9f4ee152787afe9bf3545969f4ee15280010f5fd37e5eeaa87e0b170010f5bf27d3b836c3081f70010f615bcb58a9f4ee1527001015bf2f74fa7709900d70010f5bf2f74ba770a901970010f5fd37e5ee9f4de15d70010f5fd37e5ee9f4ee10c70010f5fd37e5ee7707e0767
  | 7, 8, 10 => 0x10f5fd37e5a69f4ee12e70010f5b8af74fa770a901f70010f5fd37e638b2d3e9dc7000fe9af2f74fa770ae80d70010f5fd37e6049f4ee15d70010f5fd3754fa770a9061700111dfd37e5ae9f4ee1527000f69cf37e5ee9f4ee15270010f5fd37e6549f4b995270010f609b7e5ee9f4de12070010f5bf2f74fa75ca901f70010f5fd37e5ee8f8ee15270010f5ed37e5ee9f4ee15d70010f5fd37e5ee7706d88d7000fe9af2f73b85484300d70010f5fd37e604770a90867
  | 7, 8, 11 => 0x10f60237e5ee9f4ee15270010f5fd2f74fa5e09903f70010f5fd37e6709f4c715270010f5fd37e5ee964bc1527001015ed37e5ee9f4ee1527000fe9bf2f74fa880a900d7000fe9bf2f75547707e00d70010f5bf2f74fa770a681f7001179fd35e5ee9f4de15270010f5fd37e5ee9f4dc15270010f5fd37e5ee770a488670010f5fd35e5ae974ee15270010f5ed37e5ee9f4e595270010f5fd37e4fa5e09906170010c5fd3cf5ee9f4ee15270010f57ba7d3b836c1f81f7
  | 7, 8, 12 => 0x10f5fd37e5ee5e0990fb70010f5fd37e5ee9f4be95270010f5fd37e4fa8d07b06170010f5fd37e5ee9f4a90bd70010f60dba76fcbdd3e95270010f5fd37e5ee9f5089dc70010f5fd37e5ee9c8ee15270010f5fd37e6427708188670010f5fd3ab6fcbdd3e93270010f5bf2f74ba7709901f7001109fd37e5ee770a908070010f5fd37e5ee5e0a908070010f5fd37e5ee948d51527001179ed35e5ee9f4ee15270010f5fd35e5a69f4ee15270010f5fd37e5eea44a90b17
  | 7, 8, 13 => 0x10f5fd37e5ee9e0de15270010f5fd3bb5ee904ee15270010f5fd37e4fa770a90297000fe9bf2f74fa5e0a900d7001179fd35e5ee9f4ee14970010f5fd37e5ee974d815270010f60dbfa6fcca93e95270010f5fd37e5ee7e4a908070010f5fd38f6fcbdd3e95270010f5fd27d3b85488283f70010f5fd37e5ee9f4f195270010f5e5af74fa770a901f7001165fd37e5ae9f4a90b170010f611b7e5ee928ee15270010f5fd37e6a08e0ee13270010f5fd37e5ee9f4bc09f7
  | 7, 8, 14 => 0x10f57ba7d3b85481c81f7000fe9bf2f74fa7e4a900d7000f69af2f75ae9f4ee15270010f5fd37e5ae9f4e995270010f5ed37e5ee9e0ee15270010f5fd3be6fcbdcb995270010f5fd37e5ee880a90867000fe9bf2f74fa5485c00d70010c5fd37e5ae9f4ee15270010f5fd37e4fa548558617001071fd37e5ee9f4ee15270010f5fd37e5cc9b0ee15270010f5fd37e5ee958ee15270010f5f4b6d5ee9f4ee15270010f5fd2f74fa8d07b03f70010f5fd3b05ee9f4cd1527
  | 7, 8, 15 => 0x10f5fd37e5eea791a1dc7001145fd37e5ae9f4ee15270010f5fd3695ee974ee15270010f5fd36d5ee9f4ee13270010f5bf2d74fa5e0a901f70010f5bf2f74a4770a901f70010f5fd37e5c29f4ee15270010f5fd3805ee9f4ee15270010f5fd3cf57e9f4ee13270010f5fd2f74fa5485583f70010f5fd35e5ee9f4bc0db787b0d1fd3cf5ee9f4bc15280010f60737e5ee9f4ee12070010f5fd37e5ee9d0bc1527000fe9bf2f74fa79c9900d7000f69cfb5e5ee9f4ee1527
  | 7, 9, 0 => 0x10f5fd37e5ee9f5099dc70010f609b7e5ee9f4ee11f70010f5fd37e5ee9f4bc15d70010f5fd37e5ee5e0a907d70010f5ed37e5ee95cee1527000fe9bf2f74ba5cca900d70010f5fd37e5ee97cee15270010f5fd37e5ee968ee15270010f5bf2f74fa7707e81f700113dfd37e5ee974de15270010f5f2b5e5ee9f4ee15270010f5fd3c76fc9f4ee15270010f5fd37e69ebdcbc15270010f5fd37e694cd17b95270010f5fd37e5ee5e0a908670010f60bb7e5ee9f4d51527
  | 7, 9, 1 => 0xf69bf2f74fa770a900070010f5bf2f74fa770a902070010f5fd37e5ae9f4ee12e7001165fd37e5ae770a908670010f5fd3885ee9f4ee15270010f615b7e58a9f4ee13270010f5fd37e5ee9f4a90ac70010f609b7e5ee9f4bc120700113dfd37e5cc9f4de15270010f5fd37e5ee7e4a908670010f5fd37e612bdcbc15270010f5eeb7e5ee9f4ee15270010f5fd35e668bdd3e9527000fe9bf2fd4fa770a900d70010f5fd37e5ee9f4cb15270010f5fd37e5ee5485c0867
  | 7, 9, 2 => 0x10f5fd37e5ee9c0ee15270010f5fd37e5ee5e0a910e70010f5fd37e5ee9f4ee12670010f5fd37e5ee9f4bb15270010f5ed37e5ee9f4de13270010f5fd37e5de9f4ee15270010f5fd37e694b5cee1527001179fd35e5ee9f4bc15270010f5fd37e6549f4ee152787b03dfd37e5ee9f4bc152800118dbf2f74fa770a9026700114ded37e5ee9f4ee1527000fe9bf2d7510770a900d70010f5bf2f74fa770a901970010f5fd36d5ee9f4ee13d700100dbf2f74fa770a900d7
  | 7, 9, 3 => 0x10f611b7e5ee92cee15270010f5fd37e5eea54bc15270010f5fd27d3b836c3083f70010f5f6b7e4fa770a906170010f5fd36e5ee9f4ee15270010f5fd3714fa770a906170010f5fd2f74fa770a904470010f5ed2d74fa770a903f70010f5fd37e4fa75ca906170010f5fd35e5ae9f4ee15270010f5fd37e5ee9f4ce15270010f5fd37e5ee9f4ee11970010f5fd37e5ee974c595270010f5fd37e5ee9f4fc15270010f5fd37e5eea00ee15270010f5fd2d74fa6f0a903f7
  | 7, 9, 4 => 0x10f5f6af74fa770a903f7000df97ba7d2a42c40f80d70010f5fd37e5ee9f50417870010f5fd3b26fcbdd3e9527001151fd37e5ee974a90b170010f5fd37e4fa770a686170010f5bf2f74fa7709901f70010f5fd37e5ee770a908570010f5fd37e5ee9f4b915270010f5fd37e5ee9e0bc15270010f5fd2f74fa75ca903f70010f5bf2f74fa71ca901f70010f5f8b7e5ee9f4de15270010f5fd37e6a0bdcb9952700118ded35e5ee9f4ee15270010f5fd37e6549f4a90c77
  | 7, 9, 5 => 0x10f5fd37e5ee974a90b170010f5fd35e5ee9a0ee15270010f5fd37e5ee9f4d293270010f60abfa6fcbdd3ea1470010f60db5e5ee9f4d515270010f5fd37e5ee9f4d815270010f5fd2f74fa770a683f70010f5fd37e5ee9f4cb93270010f5fd37e5ee9f4e10db70010f5f7b7e5ee9f4ee15270010f5fd3ce57e9f4ee15270010f5d0af74fa7708901f70010f5fd37e4ba7709906170010f5fd37e5ee9b0ee15270010f5fd37e5a29f4ee1527000fe9ed35e5ee9f4de1527
  | 7, 9, 6 => 0xfe9c4af74fa6f0a900d7000fe9bf2f74fa770ae00d70010f5fd35e5e49f4ee15270010f5fd37e5ee770bc11b70010f5fd37e5ee850ee0fc70010f5bf2f74fa7709e81f70010f5fd37e5cc9f4a90b170010f60c37e5ee9f4d515270010f5fd37e5eeac53e95270010f5fd2f74fa6f8a903f70010f5bf2f753c770a901f70010f5fd37e5eea813e9dc70010f5fd2f74ba7709903f70010f5bcaf74fa770a901f70010f5fd37e5eea78ee10e70010f5fd3cb4fa770a90617
  | 7, 9, 7 => 0x10f5fd3755ee9f4de1527000fe9bf2f74ba770a900d70010f5fd37e5ee9f4a90c070010f5fd3695ee9f4ee1527000fe9c4b024fa770a900d7000f69c4af74fa770a900d70010f5fd35e5c49f4ee15270010f5fd27d3b85483083970010f5fd37e5ee9f4a909970010f5bf2f74fa6f06d81f70010f5fd37e6189f4ee0db7001015bf2d74fa770a900d70010f5fd37e5ee81cee0db70010f5fd35e5eeaecbc15270010f5bf2f72a42c44301f70010f5fd35e5eea20ee1527
  | 7, 9, 8 => 0x10f5fd37e5ee9f4ee15770010f5fd37e69c8dcee1527000fe9bf2e64fa770a900d70010f5fd37e5ee7e4a9079787afe9bf2f74fa7709907080010f5fd3916fcbdd3e9dc70010f5ed3755ee9f4ee15270010f5fd37e5ee9f4fb95270010f5fd37e4a4770a906170010f5bf2f74fa8b8a901f7000fe9bf2f74fa5cca900d700113dfd37e5ee9f4de15270010f5fd37e5f29f4ee15270010f5fd3a45ee9f4cd95270010f5fd37e5ee5e0a90ee7000fe9d82f74fa66ca900d7
  | 7, 9, 9 => 0x10f5fd37e5ee9f4e51527001151fd37e5ee974e595270010f5fd3ab6fcb5d3e95270010f5bf2d74ba770a901f70010f5fd37e5ee9c0ba95270010edfd37e5ee9f4ee15270010f6193535ee9f4ee15270010f5fd35e5ee974ee0db7000df97ba7d3b85740f80d70010f5fd2d74fa5e0a903f70010f5fd2f74a4770a903f7000fe9bf2f74fa770ae80670010f5fd3a05ee9f4ee11170010f5ed37e5ee9f4bc1327000df97b9dc2a42180f80d7000f69af2f74fa770a91327
  | 7, 9, 10 => 0x10f5fd37e69ebdcb995270010f60a37e5ee9f4bc15270010f5fd35e5ee9f4e795270010f5fd37e5ee5cca908670010f5fd37e5ee974ee15d70010f5f8b7e5ee9f4bc15270010f5fd37e5ee9f4ee12b70010f5fd37e5ae9f46d8b170010f5fd37e5ee9f4710b170010f5fd3b05ee66ca908670010f5fd37e5ee85cbc1527001129fd37e5ee9f4ee0e27000fe9ec37e5ee9f4ee15270010f61a3544fa770a9061787afe9bf2f74fa770a90738000fe9bf2f74fa770a900c7
  | 7, 9, 11 => 0xfe9ed35e5ee9f4bc15270010f60437e5ee770a907d70010f609b7e5ee974ee12070010f5fd37e5ee974e595270010f5fd3996fcbdd3e9dc70010f5fd37e5ee9f4c595270010f5fd37e5dc9f4ee13270010f5fd37e5cc770a908670010f5fd37e5ee9f4ee0d47000f69de37e5ee9f4ee1527001015bf2f7510770a900d70010f5bf2d34fa770a901f70010f5ed37e5ee9f51a0f670010f5fd37e4fa5e0a90c570010f5fd35e5d49f4ee1527000fe9bf2f74fa5e8a900d7
  | 7, 9, 12 => 0xfe9bf2f74fa7707100d70010f615b7e668b153e95270010f5ed37e5ee9f4a90ab70010f602b5e5ee9f4ee1527001165f8b7e5ae9f4ee1527000fe9bf2d74fa79ca900d70010f5fd3af5ee9f4cd15270010f61a2f74fa770a904870010f5fd37e5ae9f4ee14170010f5fd3705ee9f4ee1527001085ed35e5ee9f4ee15270010f5fd37e69c8e0ee15270010f5f4b7e4fa770a906170010f5fd37e5ee9f4940b170010c9fd35e5ee9f4ee15270010f5fd37e5ee9f4ee15f7
  | 7, 9, 13 => 0x10f5fd37e5ee5e0a90fc70010f5fd37e4fa7709906170010f5fd37e6a0bdca90c770010f5ed3c56fc9f4ee15270010f5fd36d5ae9f4ee15270010f5fd35e5ee92cbc15270010f5fd2f74fa7708203f70010f5fd37e4fa71ca906170010f5fd37e5ee9f4e98db70010f60d37e5ee9f4d495270010f5f4af74fa770a903f70010c5fd37e5ee9f4ee0db7001179fd35e5ee974ee15270010f5fd2f74fa770990467000fe9bf2d74fa7706d80d70010f5fd37e5ee7d4a90867
  | 7, 9, 14 => 0x87afe9e7b7e5ee9f50a17880010f5fd37e5ee9f4e295270010f5fd37e6309f4ee10370010f5fd37e5ee9f5179dc70010f5fd37e5ee9f4ee14070010f5fd37e5ee9f4a90b170010f5bf2f74fa5e06d81f70010f5fd2f74fa71ca903f70010f609b986fcbdd3e9dc7000fe9bf2f74fa79ca900770010f5fd35e5ee9f4ee12d7000fe9bf2f74fa7709400d7000fe9c4af74fa5e0a900d70010f5fd37e5ee9f4a90aa70000021ebfa6fcbdcbc10e6000fe9bf27d2a42c43080d7
  | 7, 9, 15 => 0xf69af2f74fa8e0ee15270010f5fd36a5ee9f4bc15270010f5fd3794fa770a906170010f5fd37e5ee7c8a908670010f5fd37e5eead8bc15270010f5fd37e5ae7706d88670010f5fd37e5ee7707108670010f5fd37e5ee770a90807000fe9af2f75ae974ee15270010f5fd3755ee9f4bc1527000fe97ba7d2a42c41f80d70010f5fd2f74fa7709903f70010f5fd37e5ee964ee15270010f5fd3a14fa7708906170010f5fd3c7738df93e9dc7000fe9bf2f7510974ee1527
  | 7, 10, 0 => 0xfe9bf2f74fa770a900d70010f5fd37e5ee9f51693270010f5ed37e5ae9f4de15270010f5fd37e2a42c44306170010f5fd37e5ee770a908a70010f5fd37e5ee81cee10370010f5fd37e5ee9f4ee10f7000f69bf35e5ee9f4ee13270010f5bf3345ee9f4a901f70010f5fd37e5ee9f50a19b70010f5fd37e4fa7709e861700113dfd37e5ee9f4a90b870010f5fd37e5ee9e8ee15270010f5fd37e5ee9f4ee09f70010f5fd37e53c770a906170010f5fd37e5ee9f4ee10b7
  | 7, 10, 1 => 0x10f5ed37e4fa7706d86170010f5fd37e5ee81ca90f670010f5fd37e5ee808a912070010f5fd2f74fa770a903e7000f69bf2f754e9f4ee15270010f5fd37e694bdcee0db70010f5fd2f74fa7709e83f7000fe9bf2f75107706d80d70010f5fd2f753c770a903f70010f5fd37e4fa6f06d86170010f5fd37e5ee770940867001105fd37e4fa770a905b7001165fd3755ae9f4ee15270010f5fd37e5ee9f4da1527000fe9bf2f751079ca900d7000f69af3535ee9f4ee1527
  | 7, 10, 2 => 0x10f5fd3bf6fcbdcbc13270010f5fd37e5ee9d0ee15270010f5fd37e5ee770a908770010f5fd2f74fa6f06d83f70010f5fd35e5ee9f4f395270010f5fd37e5ee9f46389f70010f5fd37e4fa8b8a90617000fe9bf27d3b85483405b70010f5f6b7e5ee9f4de15270010f5fd37e5eea78ee0fc70010f5fd37e638bdd3e8b170010f5fd3715ee9f4de15270010f5fd37e59a9f4ee15270010f5fd2f72a42c44303f70010f5fd37e5ae9f4ee14570010c5ed35e5ee9f4ee1527
  | 7, 10, 3 => 0x10f5bf2d74fa770a901f70010f5fd37e624bdcbc1527000fe9bf1dc2a42183080d70010f5fd37e5ae9f4ee10e70010f5fd35e5ee9f4ee11b70010f5fd3945ee9f4ee15270010f5ed2f74fa7706d83f7000fe9bf2f74fa5486380d70010f5fd37e5ee5e0a907070010f5fd37e610bdcee15270010f5ed3715ee9f4ee15270010f5fd35e5ee9f4ee0db70010f5fd37e6a0ca8bc15270010f5ed37e5ee9f4eb95270010f5fd37e5ee9f4ee11770010f5fd37e5ee9f4c20db7
  | 7, 10, 4 => 0xfe97b9dc2a42181f80d70010f5fd37e5ee974de13270010f5fd37e5ee9f4ee15d70010f5ed37e5ee9f4ee14d70010f5fd37e5ba9f4ee0db70010f5fd37e5ee770a908670010f5fd37e4fa770a9064700114dfd37e5ee974ee15270010f5fd2f73b85fca903f70010f5fd37e5a49f4ee1527000f69af2f74fa770a90b17000fe9bf27d3b85743080d7001009bf2f74fa770a900d70010f5fd2f74fa8b8a903f70010f5fd3ce57c9f4ee15270010f5fd37e5ee9f4de14d7
  | 7, 10, 5 => 0x10f5af2f74fa770a90267000001ed35e5ee9f4ee13260010f5fd37e5d49f4ee14170010f5fd2d74ba770a903f7000fe9bf2f750e770a900d70010f5fd37e4fa5485885b70010f609b7e5ee9f4ee12070010f5fd3cb5ee9f4de15270010f5fd37e5ee9f4e595270010f5ed37e5ee974ee13270010f6032f74fa770a90387000f69af2f74fa900ee1527000fe97ba7d3b85741f80d70010f5fd37e5ae9f4d29527000fe9bf31c5ee9f4ee00d70010f5fd37e5ae9f4cb9527
  | 7, 10, 6 => 0x10f5fd37e5ee9f4ca15270010f5fd37e5ee9f4ee16670010f5f8b7e5ee974ee15270010f5fd2f74fa6f0a90397000f69dfb5e5ee9f4ee15270010f5fd2d34fa770a903f7001179fd35e5ee9f4ee15270010f5fd37e5ee9f4ee14470010f5bf2f74d0770a901f70010f5fd37e5ee9f4990a170010f5fd37e5ee54863886787b055fd37e654bdd3e95280010f5fd37e5ee9f5150b170010f5fd37e5ee9f4f615270010f60d37e5ee9f4d515270010f5ed3cb5ee9f4ee1527
  | 7, 10, 7 => 0x10f5fd37e5ee948de15270010f5fd37e5ae9f50a1787000fe9ed35e5ee974ee15270010f5fd37e5ee9e0bb95270010f5fd37e5ee9f4e495270010f5bf2f24fa770a901f7000fe9bf32a4fa5e0a900d70010f5fd3bd6fcbdcbc1527001015bf2f74fa7706d80d70010f5ed2f74fa770a903970010f5f5b7e5ee9f4ee1527000fe9bf27d3b85482d80d70010f5fdb7e5ee9f4ee15270010f5fd37e638bdcee08670010f5fd37e5eea78c29527001015bf2f74fa79ca900d7
  | 7, 10, 8 => 0x1119fd37e5ee9f4ee13270010f5fd37e5ee9f5041dc70010f5fd35e5ee770a908d70010f5fd37e4fa5e06d86170010f5fd37e5ee9e0ee15270010f5fd37e5ee9f4ee0d170010f5af27d3b85483081f70010f5ed37e5ae9f4bc15270010f5ed37e5ee948ee15270010f5bf2e24fa770a901f70010f5fd3a16acbdd3e9dc7000fe9bf2f74fa8a8ee00d787afe9bf2d74fa770a907080010c5bf3545ee9f4ee15270010f5bf2f75765e0a901f70010f5bf2f7510770a901f7
  | 7, 10, 9 => 0x10f5fd37e5eea0cee15270010f5fd37e5d89f4ee15270010f5fd37e5ee5cca90fc70010f5fd37e5eeaa0ee0fc70010f5fd37e6545e0a908670010f5fd37e5eeaa9039dc70010f5fd37e3b85484305b7000fe9c4af74ba770a900d787afe9bf2f74fa770a906f80010f5f2b7e4fa770a906170010f5fd2f74fa5e06d83f70010f5fd37e5ee9f4ee14f70010f5f6b7e5ee9f4bc15270010f61a3545ee9f4de15270010f5fd3715ee9f4bc152787b09dfd37e5ee9f4bc1528
  | 7, 10, 10 => 0x10f5f4b7e5ee9f4de15270010f5fd3755ee974ee15270010f5fd37e6a08e0ee0db7001149fd37e5ee974ee15270010f5fd37e5ee9f4ee16770010f5f2af74fa770a903f70010f5fd37e5ee9f4bc14d70010f5fd37e5ee95cee15270010f5fd37e5ee9f4d715270010f5fd37e6689f4a906170010f5fd37e5ee8a8ee08670010f5fd37e5eea2cbc15270010f5fd37e5ae9f4ee0d570010f5fd37e5ee9f4e794570010f5fd3ab6fcbdd3e8db70010f5bf2f74ba7706d81f7
  | 7, 10, 11 => 0x218b545ee9f4ee15260010f5fd3cb5ee9f4bc15270010f5fd2d74fa770a904670010f5fd37e5ee770c095270010f5fd3bf5ee904a90b170010f5fd37e5ee9f4ee1307000f69e7b5e5ee9f4ee15270010f5fd35e5ee9f4990b170010f5bf2ea4fa770a901f70010f5fd37e4fa770a906270010f5bf2f74fa73ca901f7001129fd35e5ee9f4ee13270010f5fd3345ee9f4a903f70010f61a3ba6a8bdcee15270010f5fd37e5ee974bc13270010f5fd37e5ee770a90837
  | 7, 10, 12 => 0x118ded37e4fa770a906170010f5fd37e5969f4a90b17000f69bf2f74fa5485880d70010f5fd37e5ee81cee11270010f5fd2f74fa5e0a903970010f5ed37e5ee9f4ee13270010f5fd36d5ee9f4ee0db70010f5fd37e5ee9751a0f67000fe9bf2f74fa790a900d70010f5fd3cf57e9f4ee0db70010f5ed37e5ee9f4e395270010f5fd37e5ee9f4de1327000fe9bf2f74fa79c6d80d70010f5fd37e5eea5d3e9dc70010f5fd3a15ee9f4ee0e970010f5fd37e5ee9f4d89327
  | 7, 10, 13 => 0x10f5fd39c6fcbdd3e8b170010f5fd3615ee9f4ee15270010f5fd37e642b2d3e9dc70010f5fab7e5ee9f4a90b170010f5f1b7e5ee9f4ee1527000fe9dfaf7482770a900d70010f5fd2f74fa770b203070010f5fd37e4fa5485886870010f5fd2d74fa770a903f70010f5fd3a15ee9f4de11270010f5fd37e5eea74ee15270010f5bf2f74965e0a901f70010f5fd3865ee9f4ee1527000fe9bf3024fa5485880d7000fe9af2f74fa7709900d70010f5fd37e6049f4ee1327
  | 7, 10, 14 => 0x10f5f8b7e5ee9f4ee15270010f5f9b7e5ee9f4ee15270010f5fd37e5ee9f4de13d7000f69af2f74fa974ee15270010f5fd37e5eea78de15270010f5fd37e5ee9f4f315270010f5fd37e5ee974a90ab70010f5fd3795ee9f4de15270010f5fd3ba6fcbdcee1327000f69e6b5e5ee9f4ee152700118ded2f74fa770a903f70010f5fd37e68ebdcee15270010f5fd3ba6fcbdcd015270010f609bfa6fcbdd3ea2e70010f5fd37e5ee948bc15270010f5ed3a15ee9f4ee1127
  | 7, 10, 15 => 0xfe9ed35e5ee9f4ee1527000fe9bf27d3b85483400d70010f5ed37e5ee9f4ee13d70010f5fd37e5ee998ee1527000fe9bf2cb4fa770a900d70010f5fd37e4d0770a906170010f5f037e5ee9f4ee15270010f5ed37e5eea78ee15270010f5fd37e4fa770a90c570010f60db7e4fa6a8a906170010f5ed3795ee9f4ee15270010f5fd37e5ee9f4ee10670010f60a37e5ee9f4ee1527000f69bf35e5ae9f4ee15270010f5fd37e5ee9f4f995270010f615b7e58a9f4ee0db7
  | 7, 11, 0 => 0x10f5fd37e5e89f4ee15270010f5ed37e5ee9f4ee12c70010f5fd3bf6fcb5cbc15270010f5fd37e5ee9f4fe1dc70010f5fd2f74d0770a903f70010f5fd37e5ee9f5190f570010f5ed37e5ee9f4de0db70010f61a3545ee9f4bc15270010f60daf74fa6a8a903f7000fe9ce37e5ee9f4ee00d70010f5fd35e5ee770990867001175ed37e5ee9f4ee15270010f5fd3895ee9f4a90b170010f5ed37e5ee5485888670010f5fd37e686bdcbc1527000fd5bf2f74fa770a900d7
  | 7, 11, 1 => 0x10f5fd2f75765e0a903f7000fe9bf2f74fa6f0ae80d70010f5fd2f7510770a903f70010f5fd37e5ee964dc15270010f5fd2f24fa770a903f7000fe9bf33a4fa63ca900d7000fe9bf2f73785484300d70010f5fd38e6fcbdcbc15270010f5ed37e5ee9f51715270010f5fab7e5ee9d0ee1527000fe9bf3505ee5e0a900d70010f5fd35e5ee960ee15270010f5fd37e4fa548638c570010f5fd37e674bdd3ea1470010f5fd37e5765e0a906170010f5fd37e510770a90617
  | 7, 11, 2 => 0x10f5bf2f74fa7706d81f7000f69bf2f74fa770ae80d70010f5ed37e5ee9f4d795270010f5fd37e3b85484306870010f5fd37e5ae974de15270010f5fd2e24fa770a903f7000fe9bf3023b85484300d7000fe9c4af74fa770a900d70010f5bf2f74fa79ca901f70010f5fd37e596770a90867000f69bf2f73b85484300d70010f5fd37e642a78ee10370010f611b7e68cbdcee15270010f5fd37e5ee9f51013270010f5f4b7e5ee9f4bc15270010f615b7e4fa770a906c7
  | 7, 11, 3 => 0xfe9bf2f74fa6e0a900d70010f5fd37e4ba7706d86170010f609b7e5969f4ee12070010f5fd37e5ee770a908f70010f5fd3755ee9f4ee152787afe9bf2f74fa7e4a90b180010f5ed37e5ae974ee1527001151f6b7e5ee974ee15270010f5bf2f74fa7708d81f787afe9e7b7e5ee9f50a1dc80010f5fd39c6fcbdcee0867001151fd3715ee974ee15270010f5fd37e5ee9b4ee1527000fe9bf3024fa770ae80d70010f5fab7e5ee770a9086700115dfd35e5ee9f4ee1527
  | 7, 11, 4 => 0x10f5fd37e5ee9f4ee0da70010f5fd3715ee974ee15270010f5fd37e67463ca9086787b039fd3cf6fc9f4ee15280010f5fd3815ee9f4ee15270010f5fd37e5ee9f4d291b70010f5fd37e5eea791015270010f5fd37e5ee5487e0c770010f5fd37e5ee974eb95270010f5fd36a5ee9f4ee15270010f5fd37e5ee9f4d28db70010f5fd37e5ee9f4bc13270010f5fd37e5ee9f4cb8db7000001ed35e5ae9f4ee15260010f5fd37e5a69f4de15270010f5fd37e5ee9f4ee1277
  | 7, 11, 5 => 0x10f5fd37e4fa770a910570010f615bc26fc9f4ee15270010f5fd37e5ee9f4ee15670010f5fd37e5ee9f4fc93270010f5fd3895ee770a908670010f5fd37e4fa73ca906170010f5fd3a15ee9f4bc11270010f5fd37e5ee9f4990b87000fe9af2f74fa770a903970010f5fd37e5ee9f4ee0df70010f5fd3be5ee904ee15270010f5fd2f74ba7706d83f70010f5f6b7e5ee974ee1527001011bf2f74fa770a900d70010f5fd37e5ae9f4a90a170010f5ed37e5a69f4ee1527
  | 7, 11, 6 => 0x10f5fd37e5ee9f51a12270010f5fd37e5ee9f51a0f670010f5fd2f74fa73ca903f70010f5fd37e5eea78bc15270010f5fd37e5f09f4ee15270010f5fd3795ee9f4bc1527000fe9bf2f74fa78ca900d70010f5fd37e5ee9f4cf0db70010f5fd37e5ee9f4a90a97001165fd37e5ae9f4ee13270010f5fd37e5eead0bc15270010f5fd37e5ee974ee14d70010f5fd37e5ee9f4ee14c70010f5ed3ca5ee9f4ee15270010f5fd3895ee9f4ee15d7001179fab5e5ee9f4ee1527
  | 7, 11, 7 => 0x10f5fd37e4fa608bc15270010f5fd37e5ee974b993270010f5fd3c76fc9f4a90b170010f5fd3b05ee9f4a90bf70010f5af2f74fa6f0a901f70010f5fd3b45ee9f4ee15270010f602b7e4fa770a906170010f5fd37e5ee910bc15270010f5fd35e5ee81cee1527000f69bf2f75ae9f4de15270010f5fd37e5ee9f4bc13d70010f5fd37e5ee6e0a908670010f5fd37e5ee9f4a90ae70010f5fd37e5eea68ee15270010f5fd2ea4fa770a903f700113dfd37e5ee9b0de1527
  | 7, 11, 8 => 0x10f5fd2f74ba770a903970010f5fd3c56fc9f4ee15270010f5bf2f73b85484681f70010f5fd37e6545e0a90fc70010f5fd2f74965e0a903f70010f5f2b7e5ee9f4de1527001081fd35e5ee9f4ee15270010f5fd37e5ee9bcee15270010f5ed37e5ee9f4bc0db70010f602af74fa770a903f7000f69af2f74fa770a90db70010f5fd37e5eead4bc15270010f5fd37e5ee9f4a90ab70010f5fd37e4965e0a906170010f5fd37e6a0770a909570010f5fd3cb5ee974ee1527
  | 7, 11, 9 => 0x10f5fd37e5dc9f4ee0db7000fe9bf2f73f25484300d70010a1fd35e5ee9f4ee15270010f5fd37e694bdcc995270010f5fd37e5ae974bc15270010f5fd37e5ee9c0a90b170010f5ed37e668bdd3e9527000fe9bf2f74fa5e0ae80d70010f5fd37e5e69f4ee15270010f5fd37e61abdd3e9dc70010fdfd35e5ee9f4ee15270010f5fd37e6549f4a90b17000fe9e3b7e4fa770a900d70010f5fd37e662bdd3e9527000fe9bf2f72f05484300d70010f5bf2f74fa548588197
  | 7, 11, 10 => 0x10f5fd37e5ae9f50a1dc7000fe9bf32a4fa770a900d70010f5fd37e5eeae4bc15270010f5fd39d5ee9f4ee11270010f5fd37e5a69f4bc15270010f611b7e5ee92ca90b170010f5fd37e5ee9f50a9527000df97ba7d3b85480c80d70010f5fd37e5ee7e0a908070010c5fd37e5ee9f4ee12e70010f5fd37e5ae9f4d89527000fe9c42f74fa770a900d70010f5fd3bf5ee900ee15270010f5fd37b5ee9f4ee15270010f5fd35e5ae9f4a90b170010f5bf2f74fa6a8a90127
  | 7, 11, 11 => 0xf69af2f74fa770c795270010f5ed37e5ae9f4ee15270010f5fd37e4fa79ca906170010f5fd37e5ee964b91527000fe9bf2f74e0770a900d7000f69af2f758a9f4ee15270010f61a3545ee974ee15270010f5f937e5ee9f4ee15270010f5bf2f74fa4c85881f7001101fd2f74fa770a903970010f5fd3c76fc770a90867001129bf2f74fa7709901f70010f5fd2f74fa7706d84670010f5fd37e5ae9f4de15270010f5fd37e6749f50c15270010f5fd35e5ee9f4d19527
  | 7, 11, 12 => 0x10f5f4b7e5ee974ee15270010f5fd37e5ae9f4ee14970010f5fd3ba6fcb5cee15270010f5fd3715ee9f4ee152700108dbf2f7496770a900d70010f5fd2f74fa79ca903f70010f5fd37e5ee9d0bb15270010f5fd37e5ee9f4eb95270010f5fd37e4fa7708d86170010f5fd35e5ee9f4e995270010f5fd37e5ee9f50e15270010f5fd37e5ee9b0a90b170010c5fd35e5ee9f4ee15270010f5fd37e4fa7706d8617000fe9af2d74fa770a900d700118ded37e5ee9f4de1527
  | 7, 11, 13 => 0xfe9bf2f74d8770a900d70010f5fd37e5ee9f4ee14d70010f5f4b7e5cc9f4ee15270010f5fd37e5ee9a0de15270010f5fd37e654770a908670010f5af2f74fa5e0a901f7000df97ba7d3b84c80f80d7001151fd37e5ee974ee13270010f5fd2f74fa7708d83f70010f5fd37e6089f4ee15270010aded35e5ee9f4ee15270010f5bf2f73b85484301970010f5fd37e5ee810ee15270010f5fd2f74fa7706d83f70010f5bf3054fa770a901770010f5f6b7e5ee9f4ee1527
  | 7, 11, 14 => 0x10f5fd3b05ee9f4cd93270010f5ed37e5ee928bc1527000fe9bf2f74ba5485880d70010f5f2b7e5ee9f4bc15270010f5fd37e5ee974ee13270010f5fd3695ee9f4a90b170010f5bf27d3b85483082670010f5fd35e5ae770a908670010f5f437e5ee9f4ee1527000f69bf35e5ee9f4ee0db7001179fd2f74fa770a904670010f5ed37e5ee9a0ee15270010f9fd37e5ee9f4ee15270010f5fd37e5ee934bc15270010f5fd37e5ee7e0a908670010f5fd37e5ee974e39527
  | 7, 11, 15 => 0x10f5ed37e5e49f4ee15270010f5fd37e5cc9f4ee132787afe9e7abf4fa770a90618000fe9bf2f74fa6f0a900470010f57ba7d3b85481f82670010f5fd2f74fa770a904170010f619b545ee9f4ee15270010f5fd3cb5ee9f4ee15270010f5fd37e5949f4ee15270010f5fd37e5ee9f4b993270010f5fd37e5eea20de15270010f5fd3a26fcbdd3e95270010f5fd37e5eeaed0a17870010f5fd37e5e49f4de15270010f5fd2f72f05481f83470010f5fd37e5ee9f4df1527
  | 7, 12, 0 => 0x10f5fd37e5ae9f51015270010f5fd37e5aeaa8ee0fc7000f69af2f74fa770cd95270010f5fd3bf6fcbdcbc0db7000fe9af2f7510770a900d70010f5fd37e5ee9f4bc95270010f5fd37e604a20ee15270010f5bf2f73b84c84301f70010f5fd37e6a0bdcc595270010f5ed37e5eeaecbc15270010f5fd35e4fa6f0a906170010f5ed37e5eea20ee15270010f5fd37e636bdd3e9dc70010f5fd3a15ee974ee11270010f5fd37e5c49f4de15270010f5fd35e5ee9f4ee12e7
  | 7, 12, 1 => 0x10f5fd3825ee9f4ee15270010f5fd37e63a9f4ee10370010f5fd37e5ee974ee10d7000fe9b4af74fa770a900d70010f5fd37e5eea4cbc0db7000f69bf3375ee9f4ee15270010f5fd3795ee974ee1527000f69af2f74fa770a91037000fe9bf35e5ae974ee15270010f5ed35e4fa770a906170010f5fd37e5ee9f50495270010f5fd35e694bdcee15270010f5fd3bf6fcbdcbc11b70010f5fd37e5ee9f4f295270010f5ed37e5c49f4ee15270010f5fd37e5ee9f4fd9787
  | 7, 12, 2 => 0x10f5fd37e5ee9f51519b70010f5fd37e5ae9f4bc15270010f5fd37e5ee948ee15270010f5fd37e5cc9f4ee13d70010f5fd37e5ee9f4c515270010f5fd37e5ee974de0db70010f60fb7e5ee92cee15270010f5fd37e3b85484686170010f5fd37e5ee9f4e015270010f5ed37e5929f4ee1527000f69bf2f74fa6f0a913270010f5fd37a5ee9f4ee1527000f69e637e5ee9f4ee15270010f5fd37e5ee974ee13d70010f5fd2f74fa770a903970010f5fd37e5ee9f5198f67
  | 7, 12, 3 => 0x10f5fd37e5eea48a90a170010f608b7e5ee9f4ee11f70010f5fd37e5ee9d8ee15270010f5fd37e5ae9f4fc95270010f5fd37e5ee9f4e91527000001ed35e5ee9f4ee0db600118ded37e5ee9f4bc15270010f5fd37e5ae9f4a90b870010f5fd2f73b85484683f70010f5fd37e5ee9751715270010f5fd37e5ee9f4ee0fd70010f5fd3cb638bdd3e9dc70010f5ed37e5ee974ee0db70010f53e9dc2a41841f81f70010f5fd37e5ee818ee13270010f5fd37e5ee814de1527
  | 7, 12, 4 => 0x1129fd37e4fa7709906170010f5fd37e5eea88ee15270010f5fd37e5ee770a90557000fe9bf2f74fa62ca900d7001139fd37e5ee9f4de1527001131fd37e5ee9f4de15270010f5fd37e5ee7dca908670010f61a3545ee9f4ee152700113dfd37e5ee6f0a908670010f5ed37e5d49f4ee1527000fe9bf2f74ba770ae80d70010f5ed37e5ee9f4e795270010f5fd37e5ee9f46d8a17001125fd37e5ee9f4ee13270010f5fd3695ee770a908670010f5fd37e5d49f4de1527
  | 7, 12, 5 => 0x10f5fd37e5ee964a90b170010f5fd37e5a6974ee1527001129fd2f74fa7709903f70010f5f4b7e5ee9f4ee1527001015af2f74fa770a900d70010f602b7e6049f4ee15270010f5fd37e5ee92d0a17870010f5fd37e5ee770bc10e7001139ed37e5ee9f4ee1527000001fd35e5ae974ee15260010f5fd37e5ee974c495270010f5fd37e5ae974b995270010f5fd37e5ee9a0bc15270010f5fd37e5ee9acee15270010f5fd37e4fa4c85886170010f602b7e5ee9f4de1527
  | 7, 12, 6 => 0xfe9bf27d3b84c83080d70010f5fd37e5eea9cee0fc70010a5ed35e5ee9f4ee15270010f5fd37e5c49f4bc15270010f5ed37e634bdd3e9dc70010f5fd37e5ee5485888070010f5fd37e5eea20bc15270010f5fd37e5eeae4b995270010f5ed37e5ee92cbc15270010f5fd37e5ee9f4ee16570010f5bf2f740e770a901f70010f5fd37e5e49f4bc15270010f60037e5ee9f4ee15270010f5fd37e5ee9f4ee10470010f5fd38d6fcbdcee15270010f5fd2f74fa4c85883f7
  | 7, 12, 7 => 0xf69bf2f75ae974ee15270010f5fd37e6a08f0ee1527000fe97ba7d3b84c81f80d7000fe9bf2f74b2770a900d70010f5fd37e5ee9f4e195270010f611bb66fcbdcee15270010f5fd37e5ee9f4ee0dd7000fe9bf2f74fa5485880d70010f5fd37e5ee9f4ee1327000df97ba7d3b85481301970010f5fd37e5ee9f4d015270010f5fd37e58e9f4ee15270010f5fd37e5ee62ca908670010f5fd37e5ee9f4e39527000fe9bf2f72f05487e00d70010f5fd35e4fa5e0a90617
  | 7, 12, 8 => 0x10f5fd37e5ee9f4ee14870010f5fd35e6a08e0ee15270010ddfd37e5ee9f4ee152787afe9bf2f74fa770a907480010f5fd37e5ee9d0a90b170010f5fd2f74fa7b4a903f70010f5fd37e5ee974bc0db70010f5fd37e5ee9f5091bc70010f5fd37e5ee9f4ee0d770010f5fd37e5ee9f50f93270010f5fd37e5ee9f51a0f370010f5fd3ab6bcbdd3e95270010f5af2f74ba770a901f70010f5fd3a15ee9f4ee1127000fe9bf2f73b85484000d7000fe9ed2f74fa770a90467
  | 7, 12, 9 => 0x10f5fd37e5ee938ee15270010f5fd37e5ee9f4a90b570010f5f2b7e5ee974ee15270010f5efb7e5ee9f4ee15270010f5fd37e5ee9f4ee13d70010f5fd37e5ee9f4d88db70010f5bf2d74fa5485881f70010f5fd37e5ee9f4ee10d70010f5fd37e3b84c84306170010f5fd37e5eea78ee15270010f5f8b7e5ee9c0ee15270010f5fd35e5ee9f4db95270010f5fd37e5ee9f4990c770010f5fd3795ee9f4ee1527000f69af2f75549f4ee15270010f5fd35e5ee9f46d8b17
  | 7, 12, 10 => 0x10f5fd37e5ee9f4ee12c70010f5fd37e5fc9f4ee15270010f5fd35e5ee9f4ee14170010f5fd37e5ee9f4de11b70010f60abfa6fcca93e95270010f5ed37e5ee9f4f395270010f5fd37e668bdd2e95270010f5fd2f73b84c84303f70010f5fd37e5ee9f4ae8b17000fe9bf2f74fa770990d570010f5fd37e5ee9f4de0db70010f5fd37e5d49f4bc15270010f5fd37e4fa770c115270010f5fd37e5a09f4ee15270010f5fd37e5ee8510397870010f5fd37e5ee548588867
  | 7, 12, 11 => 0x1151fd37e5ae974ee15270010f5fd37e5ee770bf95277f4df97bad74fa770a905b80010f61a3c25ee9f4ee15270010f5fd37e5ee9f51715270010f5ed37e5ee9f4ee11b70010f5fd37e5ee98cee0db70010f5fd37e5ee9f4ee14e7000fe9af2f74fa7706d80d70010f5fd37e6049f4ee0db70010f609b7e5ee9f4900b170010f5ed37e5ee9f4ee0db70010f5fd3725ee9f4ee1527000fe9bf2f74e8770a900d7000fe9af2f74fa79ca900d70010f5fd37e6049f4f39527
  | 7, 12, 12 => 0x10f5fd37e5ee9f4ee0d87000fe97ba7d3b85482303970010f615b7e694b14ee15270000021ebfa6fcbdd011526001111fd37e5ee9f4ee0d570010f5fd37e5ee9f4ee15b7001179fd35e5ee9f4a90b17000fe9bf2f74fa770ae80d70010f5fd37e5ee9f4d795270010f5fd3ba6fcbdcee0db7000fe9bf2f73b85484300d70010f5bf2f74fa74ca901f70010c5bf2f74fa770a901f7001165fd37e5ae9f4e795270010f602b7e5ee9f4bc1527000df96ba7d3b85480f80d7
  | 7, 12, 13 => 0x10f5fd35e5ee7706d88670010f5fd37e5ee9f4a90a370010f5fd37e5ee9f4c495270010f615b5e58a9f4ee15270010f5fd3755ee9c0ee15270010f5fd37e5ae9f4b995270010f5fd37e6549f4bc13270010f5fd37e4fa7709905b70010f5fd37e5ee9f4e6952700104dbf2f74fa7709000d7000fe9bf2f74fa72ca900d70010f5fd3b05ae9f4cd95270010f5fd37e5ae974ee1527000f69af2f74fa770a911270010f5bf2f74fa6f0a90267000001ed37e5ee9f4de1326
  | 7, 12, 14 => 0x10f5fd3a96bcbdd3e95270010f5fd3956fcbdcbc15270010f5fd3ca5ee9f4ee15270010f5fd37e5ee770ae88670010f60cb7e5ee9f4d495270010f5fd3625ee9f4ee15270010f5ed35e5ee9f4de15270010f5fd37e5ee9e0a90b1787afe9e5af74fa92cee15280010f5fd37e5ee9f4d695270010f5bf2d73b85484301f70010f5fd37e5a69f4ee15270010f5fd37e5ee9f4b709d70010f5fd3c46fc9f4ee15270010f5fd37e692bdcee152700118ded37e5ee974ee1527
  | 7, 12, 15 => 0x10f5fd3b16fcbdd3e9dc70010f5fd37e63e9f4ee1027001179fd35e5ee9d0ee15270010f5fd37e6749f4c715270010f609b7e5ee7709008670010f5fd37e6029f4ee15270010f5fd35e5ee9f4ee14570010f5fd37e5ee72ca90867000df97ba883b85480f80d70010f5fd37e5ee9f50917870010f5fd37e682bdcee15270010f5bf27d3785483081f70010f60db7e5ee974d515270010f5fd37e5ee9f5100db70010f5bf2f74fa7709701f70010f5fd37e40e770a90617
  | 7, 13, 0 => 0xfe9bf2f74f0770a900d70010f5ed37e5ee770a908d70010f5fd37e6729f4c795270010f57ba7d3785481f81f70010f5fd3065ee9f4ee15270010f60db7e5ee9f4d495270010f5fd37e5ee9f4a90337000f69af33a5ee9f4ee15270010f5fd2f740e770a903f70010f5ff37e5ee9f4ee15270010f5fd37e5ee9f4f495270010f5bf34a5ee770a901f70010f5fd37e5ee6f0a908d70010f5fd37e5ee9f5188f670010f5fd37e5eea3cee15270010f5fd37e5eeaa8ee0fb7
  | 7, 13, 1 => 0x10f5fd35e4ba770a906170010f5fd37e5ee9fcee15270010f5fd37e5ee9f4bc11b70010f5fd37e5c4974ee15270010f5fd37e690b5cee15270010f5bf2d84fa770a901f70010f5fd37e5ee9f4bc0db70010f5fd37d5ee9f4ee15270010f5f3b7e5ee9f4ee1527001179fd35e5ee770a908670010f5bf2f74fa770a902370010f5af2f74fa770a901f70010f5fd37e5e4974ee1527000fe9bf3025ae9f4ee15270010f5fd37e6549f4c795270010f5fd35e5ee9f4ee10e7
  | 7, 13, 2 => 0x10f5fd37e5ee9dcee1527000fe9e637e5ee974ee15270010f5fd37e5ee770a90cd70010f5fd37e5ee975091737001135fd35e5ee9f4ee15270010f5fd37e5ee9f4fc8db70010f5f2b7e5ee9f4ee1527000fe9bf2f7506770a900d70010f5fd35e5ee9f4d295270010f5fd37e5ee9f46d8b870010f5fd35e5ee9f4cb95270010f5fd2f74fa770a903d70010f5fd3875ee9f4ee15270010f5fd37e5ae9f4ee0e270010f5fd37e63e9f4ee10370010f5fd37e5ee994ee1527
  | 7, 13, 3 => 0x87afe9e7b7e6549f4bc1528001129ed37e5ee9f4ee13270010f5fd37e5ee9f50c9dc7000f69bf2f74ba770a913270010f5fd37e668bdd3e95270010f5fd2f74fa770a902870010f5fd37e6549f4b7952787afe9e9b7e5ee9f4bc15280010f5fd37e5ae9f4ee12870010f5fd37e5ee9f4ee13670010f5fd37e5dc9f4e995270010f61a39c6a8bdd3e9dc70010f5fd37e5ee770a90817001165fd37e5ae9f4ee0db7001129fd37e5ee9f4de13270010f615b7e5889f4ee1527
  | 7, 13, 4 => 0x10f5fd2d74fa5485883f70010f5fd3bf5ee904ee13270010f5bf2f74fa5e0a902670010f5fd37e5ee9f4fd9dc7001151fd37e5d4974ee1527000f69d835e5ee9f4ee15270010f5ed37e5ee9f4990b17
  | 8, 0, 0 => 0x113e1ebfa6fcb5d3e9dc2a500021ebfa6fcd793e9dc2a418600043d7f4df97ba7d3b86a86dc00087afe9bf2f752c9f4ee15280000021ebfa6fcb5d3e9dc2a4e0021ebfa6a0bdd3e9dc2a40fe00045687afe9bf2f74fa770a9400087adf97ba7d3b8580a901f80010f5fd37e5ee974ee18f2a500021ebda6fcbdd3e9dc2a444a00043d7f4d797ba7d3b854823400087afe9bf2f758a974ee152800117a1ebfa6fcbdd3e95216300021ebfa6fcd413e9dc2a418600043d7f4df97ba7d37854889400087afe9bf2f755e9f4ee1528
  | 8, 0, 1 => 0x10f5fd37e6a8b5d3e9dc2a500022f43d7f4df97ba743b854a00043d7f4df99d2f74fa6f0a940008a90f5bf2f74fa770a901f80010f5fd37e5eeaa93e9782a500021ebfa6fc9f51a1dc2a418600043d82afe9bf2f74fa770a940008b30f5fd3755ee9f4ee15280010f5bf2f74fa770a901f02b00021ebfa6bcbdd3e9dc2a40fe00043d7f4df97bad74fa54858c0008bcfe9bf2f74fa770a900d80010f615bfa6fcbdd2e9dc2a50000004637b4df97ba7d3b8549c0043d7f4df97ba7d3b854867400087afe9bf2f74fa92cee1328
  | 8, 0, 2 => 0x21ebfa6fcbdd441dc2a4e0021ebfa6fcbdd3e9dc2a446e00043d7f4df93e9dc2a41842840000010f5fd37e5e49f4ee15270010f5fd37e5ee974ee19b2a500021ebfa77ad797ba7d3b854a00043d7f4df97ba7d3b85486dc0008bd0f5fd37e5ee770a908680010f5fd3075ee9f4ee15207f0001fd37e5eeb5d3e9dc2a403600043d7f4d797ba7d3b854890400087afe97ba7d468770a903f80010f5ed37e674bdd3e9dc2a500000043d7f4df97ba683b8549c0000087b06dbf2f74fa6a8a9380087afe9c837e5ee9f4a90b18
  | 8, 0, 3 => 0x10f5bf2f74fa770a901f02900021ebfa6fcbdd3e9dc2c854a00043d7b4ec1bf2f74fa770a9400087afe9bf27d3b85484306180010f6173fa6fcbdd3e9dc2a500021ebfa6fcbdd6b9dc2a421a00043d7f4df97ba7d2f054889400087afe9d837e5ee9f4de15280010f609bfa6bcbdd3e9dc2a500021ec387f4df97ba7d3b854a00044d87afe9bf2f74fa770a940000010f5fd35e4fa770a906170010f5fd37e5ee9f4ee17826500000043d7f4df97127d3b8549c0043d7f4df97ba5d3b854881c0000010f5fd37e5eeaecbc1527
  | 8, 0, 4 => 0x10f5fd37e5ee9f4ee18f2a500021ebfa6fcbdd3e9dc2a42ae00043d7f4df9a62f74fa770a940008810f5fd2f74fa770a903f80000021ebfa6fcbdd3e9cf2a4e0021ebda6fcbdd3e9dc2a418600043d7f4df97bac54fa770a9400087afe9bf2f74fa6f0a90618000fe9bf2f74fa770a900d01100021ebfa5ee9f4ee15210c0fe00043d856fe9bf2f74fa77094443d7f4f3dbf2f74fa92cee152900118e1ebfa6fcbdd3e95216300021ebfa6fcbdd3ea343b83da00043d742df97ba7d3b85480fc0000010f5fd37e5ee974ee0db7
  | 8, 0, 5 => 0x10f5fd37e5ee9f4ee16f2a500000043d7f4df97ba4b2f0549c0043d7f4bdd3e9dc2a40fc1840000010f602b7e5ee9f4ee15270010f615bfa6fcbdd3e9dc2a500021ec367f4df97ba7d3b854a00043d7f4df99d2f74fa5e0a9400087afe9bf2f75609f4ee15280010f611bfa6fcbdd3e9dc1b7000231bfa6fcbdd3e9dc2a403600043d7f4df96babb4fa770a9400087afe9ed37e5ee9f4a90b180010f5c537e5ee9f4ee15203f00021ebfa6fcbdd5fa7d3b84ca00043d7f4df97ba7d3b85487fc0000010f5fd37e5d49f4ee1527
  | 8, 0, 6 => 0x11521ebfa5ee9f4ee15207f00021ebfa760df97ba7d2f054a00043d7f4df97ba7d2a44c858c000894fe9bf2f74fa770a913280010f5fd37e5eeadd3e9dc2a500021ebfa6fcb5d3e9dc37854a00046387afe9bf2f73b85484340008a90f5fd37e4fa770a906180010f5fd37e5ee9f5209dc26500021ebfa7eadf97ba7d3b854a00043d7f4df98e2f758a9f4ee443d7f4f3dbf2f74fa770bc15290010f5fd37e5ee9f4ee15220500021ebfa6fcbdd3e9dc34e54a00043d6fcbdd3e9dc2a43f00fc0007f4f69bf2f74fa770a900d8
  | 8, 0, 7 => 0x10f604bfa6fcbdd3e95216300021ec346fcbdd3e9dc2a407e00043d826fe9bf2f74fa8d0ee400087b06dfd37e5ee948ee15280010f5fd37e5ee9f5249dc2a500021ebda6fcd417ba7d3b854a00043d6fcbdd3e9dc2a43d80fc00087adf97ba7d3d4770a901f80010f5fd37e5ee9f4ee1d72a500021ebfa7b4df97b9dc2a421a00043d7f4df9a82f74fa6f0a9400087afe9bf2f7554974ee15280010f5fd37e5ee9f4ee15220700021ebfa6fcc857ba7d3b84ca00043d7f4df97ba7d2dc54858c00087afe9bf2f74fa770cd9528
  | 8, 0, 8 => 0x10f5fd3a16fc9f4ee1520c3000227c3d7f4df97ba7d3b836e00043d82cfe9bf2f74fa770a9400087b019fd2f74fa770a903f80000021ebfa6fcbdd3e9dc236e0021ebfa6fcbdd3e9dc26444600043d7f4df97ba7d378668a9400087af69bf35e5ee9f4ee15280000021ebfa6fcbdd3e9dc1b6e0021eb7e60abdd3e9dc2a407e00043d7f4df96ba7d496770a940000010f5fd37e5ee9f4f395270010f5fd37e6bcbdd3e9bc2a500021ebfa6fcc817ba7d3b84ca0003fa6fcbdd3e9dc2a44c806c00087afe9bf2f74fa5e0a90618
  | 8, 0, 9 => 0x10f5fd37e5ee9f51c15216300021ebfa79ebdd5fa7d3b854a00043d6fcbdd3e9dc2a44800fc00087afe9bf2f74fa770a904980000021eb7e5ee9f4ee15204ce0021ebfa6fcd517ba7d3b836e00043d7f4df97ba984fa770a9400087afe9d0af74fa770a903f80010f5bf2f74fa770a903f03f00021ebfa6fcbdcee15226421a00043d7b4df97ba7d468770a9400087afe9bf2f74ba770a911280010f5fd3bf5ee9f5209dc2a500021ebfa6fcd417ba383b854a00046387afe9bf2f74f0770a9400087afe9bf2f74fa8d0de1528
  | 8, 0, 10 => 0x10f615b7e5eeb153e9dc2a500021ebfa75edf97ba7d37854a00000087adf93e9dc2a41840fb80087afe9bf2f74fa770a909180010f5fd37e5ee9f4de15210d00021ebfa6fc9f4ee1521f818600043d7f4df99d2f74ba770a9400087afe9bf3505ee9f4bc15280010f5fd37e5ee9f4ee15202300000043d7b4d797ba7d3b8549c0043d7f4df97ba7d446770a9400087afe9bf34d5ee9f4ee15280010f60dbfa6fcbdd3e9dc26500000043d7f4d797ba7d378549c0043d852fe9bf2f74fa770a9400087afe9bf2d74fa770bc1528
  | 8, 0, 11 => 0x10f5bf2f75169f4ee15203f00021ebfa6fcb5d5fa7d3b854a00043d7f4df9a72d74fa770a9400087afe9bf35e5ee9f4bc15280010f5fd37e5ee9f4ee15203300000043d5ee9f4ee15207e07dc0043d7f4df97baaa4fa770a940008b30f5fd37e5ee9f4ee13280010f5fd2f74fa770a90fc07f00021ebfa74edf97ba7d3b854a00043d7f4bdd3e9dc2a40fc1b400087afe9bf2f74fa770a90e68000fe9bf2f74fa8e0ee15201b00021ebda6fcbdd3e9dc2a421a00043d826df97ba7d3b85480fc0000010f5fd37e5ee770a908d7
  | 8, 0, 12 => 0x21ebfa6fcbdd3e932162f0f61a4137f4df97ba7d3b854a40043d846fe9bf2f7496770a94000001129fd37e5ee9f4ee13270010f5fd37e5ee9f4ee1c72a500021ec1b7f4df99d2f74fa54a00043d7f4df97ba383b854843400087b0d1fd37e4fa770a9061800111a1ebfa6fcbdd3e9dc2a500021eb7e5ee9f4ee15203e05e00043d7f4ec1bf2f74ba770a9400087afe9bf2f74fa8d0bc15280010f5ed37e5ee9f4ee15223f00021ebfa6fc9f4ee1521ec18600043d7f4df97ba7d3b854880443d7f4df97bac54fa92cee1529
  | 8, 0, 13 => 0x1fd37e5ee9f4ee13201ae0022a43d7f4df97ba7d37854a00044a87afe9af2f74fa770a9400087afe9bf2d74fa904ee15280010f5fd37e5ee9f4ee152225000233c3d7f4df97ba7d3b854a00043d7f4df97ba5d3b854830c00087afe9df37e5ee974ee15280010f5fd3bf6fcbdd3e95216300021ec127f4df97ba7d3b854a00043d868fe97ba7d3b85481fc00087afe9bf2f74fa7709901f8000fe9bf2f74fa770a900d00f0001fd37e5ee9f4ee15216203600043d7f4bdd3e9dc2a43d81fc00087afe9bf2f75769f4ee0db8
  | 8, 0, 14 => 0x10f5fd37e5ee9f5171dc2a500021ebfa6fcbdd3e9dc33e54a00043d6fcbdd3e9dc2a407c0b400087b04dfd3a16fcbdd3e9dc80010f5fd35e5ee9f4ee15201b00021ebfa6fcbdd3e9782a421a00043d7f4df97ba7d3b86f06dc00087afe9bf3215ae9f4ee1528000fe9dfb7e5ee9f4ee15201b00021ec1b7f4ec1bf2f74fa54a00043d844fe9bf2f74ba770a9400087afe9bf2f73b85485888680010f5fd37e4fa770a906107f00021ec107f4df97ba7d3b854a00045487af69bf2f74fa770a940000010f5fd35e5ee9f4bc1527
  | 8, 0, 15 => 0x10f5fd35e5ee9f4ee1aa2a500021ebfa742df97ba7d37854a00043d826fe9bf27d3b854830c00087afe9bf2f74fa92cee0db80010f60ebfa6fcbdd3e9dc2a500021ebfa79edf97ba7d2a42c600043d7f4df97ba7d4e0770a9400087afe9bf2f74fa770a902780010f5fd3bf6fcbdcee15210d00021ebfa6fcc757ba7d3b854a00043d7f4bdd3e9dc2a44801fc00087afe9bf2f74fa770a900980010f5fd37e674bdd3e9dc2a500000043d7f4df97b9dc264219c0043d7f4df97ba7d3f254843400087afe9bf27d3b8548900618
  | 8, 1, 0 => 0x11521ebfa6fcbdd3e9782a500021ebfa6fcd797ba5d3b854a00043d7f4df97ba7d3b854897400087b04dfd37e5ee9f4ee0fc8000fe9e7b7e5ee9f4ee15201b00021ebfa760df97ba7d3b854a00043d7f4df98baf74fa770a9400087b08dbf2f74fa92cee15280010f5fd37e5eebb93e9dc2a500021ec087f4df97b9dc2a421a00043d826fe97ba7d3b85481fc00087b0e9fd37e5ee9f4ee15280010f5fd37e6a0bdd2e9dc2a500021ebda742df97ba7d3b854a00000087afe93e9dc2a41841fb80087afe9bf2f74fa770a90528
  | 8, 1, 1 => 0x10f5ed37e5ee9f4ee1521f900021ec0a7f4df97ba7d3b854a00043d7f4f3dbf2f73b85484340000010f5bf2f74fa6f0a901f70000021ebfa6fcbdd039dc2a4e0021ebfa6fcbdd3e9bc2a43f200043d7f4df97ba7d3b85e06dc0008850f5fd37e5ee9f4ee15280010f5fd37e5ee9751a1dc2a500021ebfa6fcbdd3e9dc2a418600043d7f4ef9bf2f74fa770a9400087afe9bf2f74fa974a90b180010f60dbfa6fcb5d3e9dc2a500021ebfa6fcbdd3e9dc2a402a00043d7f4df97b9dc2a42183c400087afe9bf2f74fa9b0ee1528
  | 8, 1, 2 => 0x10f61a3fa6fcbdd3e9bc2a5000231c3d7f4df97ba7d3b853600043d836fe9bf2f74fa8d0a9400087afe9bf2f757e9f4ee0db80010f5fd37e5ee9f4de1521ed00021ebfa742df97ba7d2f054a00000087afe9af2f74ba770a938008c70f5fd37e5ee9f4eb95280010f5fd37e668bdd3e9dc2a500021ebfa6fcbdd3e9dc2a43ea00043d7f4df96babe4fa770a940008b30f5fd37e5ae9f4ee15280010f5fd37e5ee9f4ee15223b0001fd37e5ee9f52e9dc2a403600043d844fe9bf2f74fa770a940008c90f5fd37e5ee9f4ee1528
  | 8, 1, 3 => 0x10f5fd37e5ee9f5209dc1b70000004317f4df97ba7d3b8549c000007f4df96ba7d3b854806b80087b04dfd37e5ee9f4ee120800118a1ebfa6fcbdd3e9dc2a500021ebfa6fcd417ba7d3b854a00043d7f4df93e9dc2a41842dc00087afe9bf2d75889f4ee15280010f611bfa6bcbdd3e9dc2a500022f43d7f4df97ba7d3b84ca00043d7f4df96ba7d3b85480fc00087b0d1ed37e5ee9f4ee15280010f5fd37e69ebdd2e9dc2a500021ebfa6fcbdd2e9dc2a421a00000087afe9bf2d74fa54858b80087af69bf2f74fa770a90f68
  | 8, 1, 4 => 0x10f5fd37e5eeaecee1782a500021ebfa6fcbdd3ea593b854a00043d7f4df97ba7d37854890400087afe9bf3215ee9f4ee0db80010f5fd37e5ee9f4ee19a2a500021ebfa6fcbdd3e9521b62c600000087adf97ba7d2f05480fb80087afe9bf2f74fa5e0a90fc80010f5fd37e5eeb5d3e9dc26500021ebda6fcbdd3e9dc2a40fe00044a87adf97ba7d3b85480fc00087afe9bf35e5ee9f4ee15280010f60db7e5ee9f4ee1aa2a500021ebfa6fcbdd3e9bc2a40fe00000087afe9bf2f74fa74ca93c3d846fe9bf2f74fa770a90869
  | 8, 1, 5 => 0x21ebfa6fcbdd3e9dc25ce001fd37e5ee9f4ee1521b603600045987afe9bf2f74fa73ca9400087adf97ba7d3b85480f80d80011521ebfa6fcbdd2e9dc2a500021ebfa6fcbdd3e9dc2a401a00043d7f4df97ba7d3b84c87dc00087afe9bf2f74fa770a914180010f5fd37e5eea853e9dc2a500021ebfa73adf97ba7d3b854a00043d7f4df983af74fa770a9400087af69bf2f74fa770a912080010f5fd37e5ee9f4ee15210100000043d7f4df96b9dc2a4219c0043d7f4df97ba7d468770a940008b70f5fd37e5ee9f4ee1528
  | 8, 1, 6 => 0x21ebfa6bcbdd3e9dc2a4e0021ebfa6fcbdd3ea743b854a00043d7f4e5dbf2f74fa770a9400087b04ded37e5ee9f4ee15280000021ebfa5ee9f4de15207ee0000043d7b4df93e9dc2a4185c0043d7f4df97ba7d3b854828400087b0d1fd37e5ee9f4bc15280000021ebfa6fcd297b9dc2a4e0021ec137f4df97ba7d37854a00043d7f4df97ba7d3b84c87ac0008ab0f5fd37e5ee9f4ee15280010f5fd37e5ee9f4bc1521ed0000003fa6fcbdd441dc2a4035c0000087afe9bf27d37854830b80087afe9bf2f74fa868ee1528
  | 8, 1, 7 => 0x10f615bfa6fcbdd3e952163000220c3d7f4df93e9dc2a418600043d7f4ebdbf2f74fa770a940008c70f5fd37e5ee9f4ee13280010f5fd37e5ee9f4ee1520fb00021ebfa6fcd3d7ba7d3b854a00043d7f4df97ba7d3b854843400087afe9bf2f74fa770e795280010f5fd37e5ee770a90db10d00021ebfa6fcc7d7ba7d3b854a00043d7f4df97ba7d31e54858c00087afe9bf2f74fa548588ab800113e1ebfa6bcbdd3e9dc2a500021eb7e5ee9f4ee1aa2a407e00043d7f4df97bac54fa54858c0000010f5ed2f74fa770a903f7
  | 8, 1, 8 => 0x10f5fd37e5ee9f4ee15223f000231c3d7f4de57ba7d3b854a00043d7f4df9812f74fa770a9400087afe9bf2f7496770bc152800112e1ebfa6fcbdd3e9782a500021ebfa6fcbdd3e9dc2a43e200043d7f4f69bf2f74fa77099400087b06dfd37e5ee9f4ee0db80010f5fd37e5ee9f4ee15228b0001fd37e5ee9f4ee18f2a403600043d7f4e85bf2f74ba770a9400087afe9af3545ee9f4ee1528000fe9bf2f758a9f4ee15201b00021ebfa6fcc257ba7d3b854a00044087afe9bf2f74fa770a9400087afe9bf2f74fa5e0a903f8
  | 8, 1, 9 => 0x11661ebfa6fcbdd3e9dc1b700021ebfa6fcbdd4aa7d3b854a00044a87afe9bf27d3b854830c00087afe9bf2f74fa66ca90b180010f5fd37e5eeb14ee15210d00021ebfa7e2df97ba7d3b854a00043d7f4df93e9dc2d054830c00087afe9bf2f74fa8d4ee15280010f5fd37e5ee9f4ee1602a50000004056fcbdd3e9dc2a4035c0044987afe9bf2f74fa770a94000856fe9bf2f74fa770a900d80010f5fd37e5ee9f4ee15221d00021ebfa6fcbdd3e9782a448200043d7f4df97ba7d3b854818400087b039fd37e5ee9f4ee1528
  | 8, 1, 10 => 0x10f615bfa6fcbdcee15210d00022a43d7f4df97ba7d3b854a00000087afe97ba7d2f05481fb80087afe9bf2f74fa6f0c715280010f5fd2f74fa770a903f07100022543d7f4bdd3e9dc2a40fe00043d7f4df9b6af74fa770a9400087b04dfd37e5ee9f4bc15280010f5fd37e5ee9f4ee15202b00021ebfa6fcc857ba7d3b840e00043d7f4df97ba7d4f0770a9400087afe9e7b7e57e9f4ee15280010f5fd37e656bdd3e9dc2a500000043d7f4df93e9782a4185c0043d7f4df97ba7d2a440c58c00087afe9bf2f73b863ca90868
  | 8, 1, 11 => 0x10f5fd37e5ee9f5199dc2a500021ebfa6fcbdd3ea142f054a00043d7f4df99c2d74fa770a940000010f5fd37e5ee9f46d8b170010f5fd37e5ee9f4f39dc2a500022f43d7f4df96ba7d3b854a00000087afe9bf350470770a938007f4df97ba7d3b85488180d80010f5fd37e5ee9f4ee1521d900021ebfa6fc9f4ee1520c203600043d7f4e91bf2f74fa5e0a940000010f5fd3ab6fcbdd3e9527000fe9bf2f74fa770cd95201b00021ebfa6fcbdd3e9dc2a434200000087adf97ba5d3b85480fb80087afe9bf2f74ba770a90fc8
  | 8, 1, 12 => 0x10f5fd37e5ee9f4ee1521dd00021ec067f4df97ba7d3b854a00043d7f4df97b9dc33654843400087afe9bf2f74ba770a90f680010f5fd3ab6fcd517ba7d2a500021ebfa6fcbdd25a413b854a00043d846df97ba7d3b85480fc000000fe9bf2f74fa79ca900d70010f5fd37e63cbdd3e9dc2a500000043d7f4df97ba7d3b8505c0043d7f4df97ba7d3b85483cc00087afe9af2f75769f4ee15280010f5fd3c06fcbdd3e9dc2a500021ebfa5ee9f4ee15207e03600043d7f4df97ba7d3b854880c00087afe9bf2f74fa7706d81f8
  | 8, 1, 13 => 0x10f5fd3a16fcbdd3e9dc2a5000227c3d7f4db57ba7d3b854a00043d7f4df97baa94fa770a9400087afe97ba7d3b86a8a903f80010f5fd37e5eeaa93e98b2a500021ebfa6fcbdd3e9dc2a40520004597f4df97bad74fa770a9400087afe9bf2f74fa770a90d5887afe9bf2f757e9f4ee1520c320000043d7f4db57ba7d3b8549c0043d7f4f45bf2f74fa770a940000010f5fd3cf57e9f4ee15270010f5fd37e5ee770a910310d00021ec347f4df97ba5d3b854a00043d7f4df93e9dc35454830c000000fe9bf2f74fa7706d80d7
  | 8, 1, 14 => 0x10f5fd37e5ee974ee15224100021ebfa6fccfd7ba7d3b854a00000087afe9bf2f74fa770a2b80087b0cdfd37e5ee9f4ee15280010f5fd37e5eeaa93e95216300021ebfa6fcbdd3e9dc2a41da00000087af69bf2f74fa6f0a9380087afe9bf2f74fa8e0ee13280010f5fd37e5ee974ee15207f00021ebfa714df97ba7d3b854a00000087afe9bf2f73b836c43380087afe9bf2f74fa860ee15280000021ec2b6fcb153e9dc2a4e0021ebfa6fcbdd3ea173b854a00043d7f4d797ba7d3b86f0a9400087afe9bf3505eeaa8ee1528
  | 8, 1, 15 => 0x10f5fd37e5ee9f4ee13216300000043d7f4df97ba7d32e549c0043d7f4df97ba7d3786a4a940000010f5fd37e4ba770a9061700113e1eb7e5ee9f4ee15203f00023043d7f4df97ba7d3b854a0003fa6fcbdd5527d3b854806c0008c70f5fd37e5ae9f4ee15280000021eb7e5ee9f4ee15203ee0000043d7f4df97ba7d3b8439c0043d7f4df97ba7d3b85487e400087afe9bf2f74fa770a903680010f603bfa6fc9f4ee1520c300021ebfa6fcc2d7ba7d3b854a00043d7f4d797ba7d496770a9400087b0a9fd37e5ee9f4ee1528
  | 8, 2, 0 => 0x10f5fd37e5ee9f4ee15224500021ebfa6fcbdd3e9dc2a43da00043d7f4df97ba7d3d4770a9400087afe9bf3215ee9f4ee11280010f5bf3545ee9f4ee15203f00021ebfa6fcbdd3e9522242c600000087afe97ba5d3b85481fb80087afe9cc37e5ee9f4ee15280010f5fd3da6fcb5d3e9dc2a500021ebda6fcbdd3e9dc35254a00043d7f4df9872f74fa770a9400087afe9bf2f756c9f4ee15280010f5fd37e5ee9f5109dc2a500021ebfa6fcc557ba7d3b854a00043d826fe9bf2f74ba770a940000010f5fd37e5ee9f4d29527
  | 8, 2, 1 => 0x10f5fd37e624bdd3e9dc2a500022543d7b4df97ba7d3b854a00043d7f4df97ba7d3b854838400087b08dfd2f74fa770a903f8000fe9bf2f74fa770a911201b00000043d7f4df97ba7d4285e1c0046387afe9bf2f24fa770a9400087afe9bf2f74fa770a904680010f5fd37e60abdd3e9dc2a500021ebfa77edf97ba7d3b84ca00044a87afe9bf2f74fa6f0a9400087b08dfd37e4fa770a906180010f5fd35e5ee9f4ee1782a500021ebfa6fcbdd551dc2a421a00043d868fe9bf2f74fa770a9400087afe9f6b7e5ee9f4ee1528
  | 8, 2, 2 => 0x21ebfa6fcbb93e9dc2a4e0021ebfa75cd797ba7d3b854a00043d7f4df98127d3b854806c0000010f5fd37e5ee9f4ee0d570010f5fd37e5ee770a911210d00021ebfa6bcbdd5fa7d3b854a00043d7b4df97ba7d3b854806c00087b069fd37e5ee9f4de15280010f612bfa6fcbdd3e9dc2a500021ebfa6fcbdd3e9bc2a403600043d7f4df97ba7d3b85481fc00087afe9bf2c557e9f4ee15280010f5fd37e674bdd3e95216300021ebfa6fcbdd7327d3b854a00043d7f4df96ba7d3b85489940000010f5ed37e5ee9f4bc1527
  | 8, 2, 3 => 0x21ebfa6fc9f4ee1520c2e0021ebda6fcbdd3e9dc35454a00043d7f4f3dbf2f74fa77099400087afe9bf2d74fa8dcee15280010f5fd3b06fcbdd3e95216300021eb7e5eeaed3e9dc2a407e00043d7f4df97ba7d3786a8a9400087afe9deb7e5ee9f4ee15280000021ebfa5ee9f4ee15208ce001fd37e5ee9f4ee15201a02600043d7f4df97ba7d3b85489040007f4df99d2f74fa770a900d80010f5fd37e5ee9f5189dc2a500022f43d7f4df97ba7d3b836e00043d7f4df97ba7d3b85480840008970f5fd37e5ee9f4ee1528
  | 8, 2, 4 => 0x10f60bbfa6fcbdd3e9dc2a500021ebfa7d2df97ba7d3b854a00043d7f4df97ba8b4fa770a9400087afe9af3215ee9f4ee152800113e1ebfa5ee9f4ee15207f00021ebfa748df97ba7d3b854a0003fa760df97ba7d3b854806c0008950f5fd37e5ee9f4bc15280010f5fd37e5ee9f4a90b10c300000043d7f4bdd3e9dc2a40fdc0043d7f4df99d2f73b854843400089f0f5fd37e4fa770a906180010f61a3fa6a8bdd3e9dc2a500021ec137f4df97ba7d3b854a00043d7f4d797ba7d482770a9400087afe9bf2f75ae9f4ee0db8
  | 8, 2, 5 => 0x10f5fd37e5ee9f4bc15201b10f5fd37e5eeaed3e9dc2a41c240043d7f4d517ba7d3b85481fc0007f4df97ba7d3b85483080d80010f5fd37e5ee9f52e9dc2650001fd37e5ee9f4ee15201a02a00043d7f4df97ba7d3b85480bc43d826fe9bf3545ee9f4ee15290010f5fd37e672bdd3e9bc2a500021ebfa6fcbdd3e9dc2a424e00044887afe9bf2f74fa770a9400087afe9bf2d74fa8e0ee15280010f5fd37e5ee9f50a1dc2a500021eb7e5ee9f4ee1bc2a407e00043d7f4df9aa27d3b854830c000000f69bf35e5ee9f4ee1527
  | 8, 2, 6 => 0x10f5fd37e5ee9f5291dc2a500022143d7f4df97b9dc2a421a00043d7f4df97ba7d3545e0a9400087afe9e737e5ee9f4ee15280010f5fd37e6429f4ee15220700021ebfa6fcb5d3e9dc2a42c600046387afe9bf2f74fa7706dc00087afe9bf2f73b85484306180000021ebfa6fcbdd2e9bc2a4e0021eb7e5ee9f5259dc2a407e00043d7f4d797ba7d3b854888c00087afe9bf2f75569f4ee15280010f5fd37e5ee9f4ee15229300021ebfa6fcbdd3e9dc2a412200043d7f4ec1bf2f73b85484340000010f5fd3bf6fcbdcbc1527
  | 8, 2, 7 => 0x10f5fd37e5ee9f4ee1d32a500021ec1b7f4d797ba7d3b854a00043d846fe9bf2f74fa6f0a9400087afe9bf2f74fa770c715280010f5fd37e686bdd3e9dc2a500021ebfa6fcbdd551dc2a43f200000087afe9bf2d74fa77099380087afe9bf2f74fa770a901680010f5fd3da6fcbdd3e9dc1b700000043d7f4df97ba7d2a4285c0043d7f4f2d7bac54fa770a9400087b08dfd37e5ee9f4d895280010f5fd37e6a0bdd3e9521630000000007b4d797ba7d3b854980043d7f4df93e9dc2a41842c40000010f5ed37e5ee974ee1527
  | 8, 2, 8 => 0x10f5ed37e5ee9f4ee15204d00021ebfa6fcbdd3e9dc2a429200043d7f4df9952f74fa5e0a9400087afe9bf2f7572974ee15280010f5fd37e5ee9f4ee1520b700021ebfa5eeaed3e9dc2a40fe00043d6fcbdd3e9dc2f05480fc0008bf0f5fd37e5ee9f4ee15280010f5fd38e6fcbdd3e9dc2a500021ec187f4df97ba7d3b854a0003fa6fcd417ba7d3b854806c00087afe9d337e5ee9f4ee15280010f611bda6fcbdd3e9dc2a500021ebfa6fcaed3e9dc2a418600043d7f4efdbf2d74fa770a9400087afe9bf35e5ee9f4a90b18
  | 8, 2, 9 => 0x10f5fd37e5eeaa12e9dc2a500021ebfa6fcbdd3e9dc2a444200044a87afe9bf2f74ba770a940007f4df97ba7d468770a900d80010f5fd37e4fa770de1520c300021ebfa6fcbdd3e9dc2a43ce00043d868fe9bf2f74fa6e0a9400087afe9bf3505ee770a908680010f5fd37e5ee9f4ee15217f00021ebfa6fcbdd3e9dc26436e00043d7f4df97ba7d3b854853400087b099fd37e5ee9f4ee15280010f5fd35e5eeaf93e9dc2a50001fd37e6bcbdd3e9dc2a403600045987afe9af2f74fa770a9400087afe9bf2f74fa8d0a90b18
  | 8, 2, 10 => 0x10f5fd2f74fa7b8ee15207f00021ebfa5ee9f4ee15207e0ca00044487afe9bf2f74fa7706dc00087afe9af2f74fa770a901f80010f5fd37e5eea793e9dc2a500000043d7f4df97ba7d362549c0043d7f4e49bf2f74fa770a9400087afe9bf35e5ee770a908680010f5fd37e5eead13e9dc2a500021ebfa6fcbdd3e9fd3b836e0003fa6fcbdd3e9dc2a40340340000010f5fd35e5ee9f4a90b170010f5bf2f757e9f4ee15203f00021ebfa5ee9f4ee1bc2a40fe00043d7f4df97ba7d3b8664a940000010f5fd37e5ee974bc1527
  | 8, 2, 11 => 0x10f5fd37e5ee770a908610100000043d7f4df98127d3b8549c0043d846fe9bf2f74fa5e0a9400087afe9bf2f756a9f4ee152800113e1ebfa6fcbdd3e9bc2a500021ebfa6fc9f5259dc2a418600000087af69bf2f74fa770a9380087afe9f2b7e5ee9f4ee15280010f5fd37e5ee8d0ee15210d00021ec137f4df965a7d3b854a00043d7f4df97ba5d3b854806c0000010f5fd37e5ee9f4de15270010f5fd37e5ee9f4a90b110d00021ebfa6fcbdd3ea443b854a00000087afe9bf2f74fa850ee380087afe9e7b7e5ae9f4ee1528
  | 8, 2, 12 => 0x10f5fd37e5ae9f52e9dc2a500021ebfa6fcbdd2e9dc35454a00043d856fe9bf2f74fa77099400087afe9bf3545ee9f4de15280011621ebfa6fcbdd3e9dc2a500021ebfa6fcbdd3e9dc2d654a0003fa6fcbdd3e9dc2a421806c0000010f5fd37e5ee9f4ee14970000021ebfa774df97b9dc2a4e0021ebfa5ee9f5259dc2a40fe00043d6fcbdd3ea413b85480fc00087afe9bf2f74fa770c7932800113e1ebda6fcbdd3e9dc2a500021ebfa6fcbdd3e9dc2a433200043d7f4df97bac54fa770994000000fe9af2f74fa770a900d7
  | 8, 2, 13 => 0x87afe9bf2f75ae9f4ee1520c320021ebfa6fcbdd3e9dc26440a00043d7f4ee9bf3545ee770a9400087afe9bf2f74fa770a906880010f5fd37e5eeae53e9dc2a500021ebfa6fcbdd3e9dc31a54a0003fa6fcc097ba7d3b854806c00087afe9bf2f75969f4ee15280010f5fd37e5ee9f4ee1a92a500021ebfa6fcbdd3ea383b836e00000087afe9af2f73b85484338000010f5fd37e6429f4ee10370010f5bf3215ee9f4ee15203f000220c3d7f4df97ba7d3b854a00043d846fe9dfb7e5ee770a9400087af69bf3545ee9f4ee1528
  | 8, 2, 14 => 0x112a1ebfa6fcbdd3e9dc2a500021ec1b7f4df97ba7d35454a00043d7f4eadbf2f74fa770a9400087afe9bf2f74fa7709910380010f5fd37e5ee9f4ee1682a500021ebfa6fcce97ba7d31e54a00043d7f4df97ba7d3b866c99400087afe9bf3095ee770a908680010f5fd2f74fa770bc15207f00022a43d7f4df97ba7d2a42c600000087afe9bf2f74fa880a938000010f5fd37e5eeaa8ee0fc70010f5fd37e5eeab53e9dc2a500021ebfa6fcbdcee15210c1f60004637f4f69bf2f74fa770a9400087afe9bf27d3b85e0a90618
  | 8, 2, 15 => 0xfe9bf2f74fa79cee15201b0000004597f4df96ba7d3b8549c0043d7f4bdd3e9dc2a40fc1a400087af69bf2f74fa928ee15280010f5fd37e5eea78ee15220700021ebfa6fcafd3e9dc2a418600043d7f4df97ba7d3b85485440000010f5fd37e5ee9f4fc95270010f5fd37e5ee9f5269dc2a500000043d7f4df97ba7d2a42e1c0044f87afe9bf2f74fa5e0a940008a8fe9bf2f74fa770a900d80000021ebfa6fcbdd3e9782a4e0021ebfa6fcbdd3e9dc1b62c600043d7f4df97ba7d3b85481c400087afe9bf2f75509f4ee1528
  | 8, 3, 0 => 0x10f5fd3bf6fcbdd3e9dc23700021ec1b6fcbdd3e9dc2a407e00000087afe9bf2f74ba5cca9380087afe9dfb7e5ee9f4ee0db80010f5fd37e6a8bdd3e9782a500021ec1a7f4df97ba7d3b854a00043d7f4df989af74fa770a9400087af69bf2f75769f4ee152800110e1ebfa6fcbdd3e9dc2a500021ebfa6fcbdd3e9dc2a413a00043d7f4bdd5fa7d3b85481fc0008bd0f5fd37e5ee9f4e995280010f5fd37e5ee9f4ee15201b00021ebfa6fcbdd3e9dc2a41ba00044587afe9bf2f74fa770a9400087afe9bf2f75769f4de1528
  | 8, 3, 1 => 0x11661eb7e5ee9f4ee15203f00021ebfa73cdf97ba7d3b854a00043d7f4df97ba7d3b85485e400087b08dfd37e5ee974ee15280010f5fd37e5ee9f4ee1aa2a500021ebfa6fcb5d3e9dc2a436e00043d7f4df97ba7d3b85487140008a90f5fd37e5ee9f4e595280010f5fd37e5ee9f4ee0db1a500021ebfa6fc9f5209dc2a418600045987afe9bf2f74fa770a2c00087b045ed37e5ee9f4ee15280010f5fd37e674bdd3e99b2a500021ebfa6fcbdd49a7d3b836e00045487afe9bf2f73b854843400087afe9d0b7e5ee9f4a90b18
  | 8, 3, 2 => 0x10f5fd37e5ee9f5341dc2a500021ebfa6fcbdd3e9521f82c600045e87afe9af2f74fa770a9400087afe9bf30b5ee9f4a90b180010f5fd3215ee9f4ee15207f00021ebfa740df97ba7d3b854a00043d7f4ec1bf2f74fa66ca9400087b015fd37e5ee9f4ee15280010f5fd3c76fcbdd3e9dc2a500021ebfa6fccd17bac54fa54a00043d7f4df97b9dc2a42183cc00087afe9bf3214fa770a906180010f5ed37e5ee9f4ee1bc2a500021ebfa6fcbdd3e9dc2a44a20003fa742df97ba7d3b854806c00087afe97ba7d482770a903f8
  | 8, 3, 3 => 0x10f5fd37e5ee9f4ee1a52a500021ebfa6fcbdd3e9dc32e54a00043d7f4df97ba7d3b85484ac00087afe9bf2d74fa770c795280010f5fd37e5eeaed3e9782a500021ebfa6fcbdd4427d3b854a00043d7b4df97ba7d496770a9400087afe9bf2d758a9f4ee15280010f5fd37e680bdd3e9dc2a500021ebfa6fcca97ba7d3b854a00043d7f4df99caf74fa770a9400087afe9bf2f74fa92cde15280010f5fd37e5eeaa93e9dc26500021ebfa79edf97ba7d3b836e00043d7f4e85bf2f73b85484340000010f5bf2f74fa5485881f7
  | 8, 3, 4 => 0x10f5fd37e638bdd3e9dc2a500000043d7f4ec17ba7d336549c0043d824fe9bf2f74fa77099400087afe9bf2f74fa8a8ee1aa80000021ebfa6fcbdd2e9dc2a4e0021ec347f4df97ba593b854a21ebfa6fcce97ba7d3b854825c80087b0d1fd37e5ee9f4a90b180010f5fd37e5ee9f4a90f616300021ec2b7f4df96ba7d3b854a0000006fcbdd3e9dc2a407c06b800001151fd37e5ee974ee15270010f603bfa6fcbdd3e9dc2a500021ebfa73ed797ba7d3b854a0003fa6fcbdd3e9dc2a43f006c00087afe9af2f75ae9f4ee1528
  | 8, 3, 5 => 0x10f5fd37e5ee9f5231dc2a500021ebda6fcbdd3e9dc2f054a0004347f4df97ba7d3b854806c00089f0f5fd37e5cc9f4ee1528000fe9bf2f74fa770a90f601b00021ec1b7f4df93e9dc2a418600000087adf97b9dc2a42180fb80087afe9bf2f74fa6f0bc15280010f5fd37e5ee770a90fc10d00021ebfa6fcbdd3ea143b85e200000087afe9bf2e64fa770a9380087afe9bf2f74fa77099112800113e1ebfa6fcbdd2e9dc2a500021ebfa6fcb5d3e9dc2a440a00000087afe9bf2f74fa5cca9380087afe9bf2f74fa974ee0db8
  | 8, 3, 6 => 0x10f5fd37e5ee770a90f610d00021ebfa6fcbdd3e9dc2a409a00043d7f4df97ba7d454770a940008b30f5fd37e4fa770a906180010f5fd37e5ae9f4ee15220700021ebfa6fcbdd3e9521620fe00043d7f4df9aa2f74ba770a9443d7f4df99d2f74fa770a90b190010f611bfa6fcbdd3e9dc2a500021ec1b7f4bdd3e9dc2a40fe00043d7f4df97ba7d3b836c64c00087afe9bf2d74fa770cd952800114e1ebfa6fcbdd3e9dc2a500021ebfa6fc9f4ee1520c215a00043d7f4df97ba7d3785485c400087afe9bf2f74fa770a90008
  | 8, 3, 7 => 0x21ebfa6fc9f4a90b10c2e0021ebfa6fcbdd3ea3237854a00043d7f4df97ba7d3b836c67400087afe9ed35e5ee9f4ee15280010f5ed37e5eeafd3e9dc2a500022843d7f4df97ba7d3b854a00000087afe9bf2d74fa7706db8000010f5fd37e5ee9f4ee0e27000fe9bf2f74fa770a903f01b00022cc3d7f4bdd3e9dc2a40fe00043d7f4df97babf4fa6f0a9400087afe9bf2f74fa548900b180010f61a3fa6fcbdcee15210d00021ebfa6fcce97ba7d3b84ca00046387afe9af2f74fa770a9400087afe9bf2f74fa92cbc1528
  | 8, 3, 8 => 0x10f5fd37e5ee9f5209bc2a500021ebfa5eea353e9dc2a40fe00043d7f4df9a8af74fa770a9400087afe9bf2f73b85484303f80000021ebfa5ee9f4a90b107ee0021ebfa6fcd657ba7d3b854a00043d7f4e55bf2f74fa770a9400087afe9bf2f754c9f4ee15280010f609bfa6fcc857ba7d3b900023343d7f4df97ba7d3b854a00043d7f4df93e9dc2a41840fc00087afe9bf2f74fa8d0cd9528000fe9bf2f74fa770a912001b00021ec137f4df97ba7d2a42c600000087afe9bf2f74fa77094380087afe9bf2f74ba770a908d8
  | 8, 3, 9 => 0x113e1ebfa6fcbdd3e9dc2a500021ebfa6fcbdd3e9dc26418600043d7f4df990af74fa6f0a94000000fe97ba7d3b85481f80d700114a1ebfa6fcbdd3e9dc2a500021ebfa6fcbdcee15224021a00043d7f4df97babb4ba770a940000010f5fd37e5ee9f4ee15270010f5fd37e5eea493e9dc2a5000209bfa6fcbdd3e9dc2a403600043d7b4df97ba7d482770a94000000fe9bf27d3b85483080d70010f5fd3895ee9f4ee15201b00021ebfa6fcbdd2ea4a3b854a00043d7f4bdd3e9dc2a40fc0fc00087afe9d837e5ee9f4ee1328
  | 8, 3, 10 => 0x10f5fd37e5ee9f4ee15224700021eb7e5ee9f4ee15203e06200000087afe9bf31c5ee9f4ee38008bd0f5bf2f74fa770a901f80010f5fd37e5ee9f4ee15202500000043d7f4bdcee15210c0fdc0043d7f4ef1bf2f74fa770a9400087afe9bf2f757e9f4bc15280010f5fd37e5aeaa93e9dc2a500021ebfa6fcd517ba7d3b854a00043d826fe9bf2f73b85484340000010f5fd37e3b85484306170000021ebfa6fcbdd3e95218ee0021ebfa77edf97b9dc2f054a00043d7b4df990af74fa770a9400087afe9af2f74fa770a91328
  | 8, 3, 11 => 0x10f5fd37e5ae9f4ee15222500000043d7f4df99527d2f0549c0043d832f69bf2f74fa770a9400087afe9bf2f74fa770a908d80000021ebfa6fc9f4ee1520b6e0021ebfa6fcbdd3ea412f054a00043d856fe9bf2f74fa7706dc00087afe9bf2f74fa770a900b80010f5bf2f75ae9f4ee15203f00021ebfa6fcbdd3e9dc2a428600043d7f4df97ba7d3b863c6dc00087afe9bf2f74fa5e0b895280010f5fd37e5eeb153e9dc1b700021ebfa6fcbdd3e9bc2e654a00043d7f4e71bf2f74fa770a9400087afe9bf2f74ba770de1528
  | 8, 3, 12 => 0x10f5fd37e5ee9f5251dc2a500021ec1b7b4df97ba7d3b854a00043d7f4df97bac14fa770a9400087afe9bf3215ee9f4bc15280010f5fd35e5ee9f51c1dc2a500021ebfa6fcbdd3e95216229200043d818fe9bf2f74fa770a9400087b06dfd37e5ee9f4de15280010f5fd37e5ee9f4ee1520d910f5fd3cf6fcbdd3e9dc2a418640043d7f4df9a82f74fa77099400087afe9bf2f74fa770a905880000021ebfa6fcbdd3ea2a3b8e0021ebfa6fcbdd3e9782e054a00043d7f4df97ba7d478770a9400087afe9bf2f74ba92cee1528
  | 8, 3, 13 => 0x11661ebda6fcbdd3e9dc2a500021ebfa6fcce96ba7d3b854a00043d7f4df97ba7d46877099400087afe9bf2f74fa770818db80011661ebfa6fcbdd3e9bc2a500021ebfa6fcbdd53a7d3b854a00043d7f4df97babc4fa770a9400087afe9bf2f74fa770cd8db80011521ebed6fcbdd3e9dc2a500021ebfa6fcbdd5da7d3b854a00045487afe9b8af74fa770a9400087afe9af3535ee9f4ee15280010f5fd3bf6fcbdd209dc2a500021ebfa6fcbdd3e95216229a00043d7f4df9af2f74fa77099443d7f4df97ba7d468770a90b19
  | 8, 3, 14 => 0x10f5fd37e5ee9f4ee1bc2a510f5fd37e5ee9f4ee15216221a40043d7f4d797ba7d480770a9400087afe9bf27d3e0770a9061800112a1ebfa6d2bdd3e9dc2a500021ebfa71cdf97b9dc2a421a00043d7f4df97ba7d3b86c4a9400087afe9bf2f74fa770d9952800118e1eb7e5ee9f4ee15203f00021ebfa6fcbdd3e9782e654a00043d7f4d797ba7d3b854858c00087afe9bf2f74ba770bc152800117a1ebfa6fcbb93e9dc2a5000230c3d7f4df97ba7d3b854a00043d7f4f09bf2f74fa770a9400087b045fd37e5ee9f4ee1528
  | 8, 3, 15 => 0x1fd37e5ee9f4de15201ae0021ebfa6fcbdd3e9dc26421a00043d7b4df97bac44fa770a940008bd0f5fd2f74fa770a903f80010f5fd3bf6bcbdd3e9dc2a500021ebfa718df93e9dc2a418600043d7f4ec1bf2d74fa770a9400087afe9bf2f74fa7b8ee15280010f5ed37e5ee9f4ee15203f00021ebfa6fcbdd3e9dc2a40ca00000087afe9dfaf7482770a9380087afe9c4b7e5ee9f4ee152800117a1ebfa6fc9f4ee1520c300000043d7f4d797ba7d3b84c9c0000087af69bf2f74fa54858b80087afe9bf2f74fa6f0a901f8
  | 8, 4, 0 => 0x10f5fd2f75ae9f4ee15207f00021ebfa6fcbdd4fa7d3b854a00043d7f4df97ba7d3b85483dc0000010f5fd39c6fcbdd3e9dc70010f5fd37e5ee9f5259dc2a500021ebfa6fcb5d3e9dc2a418600000087afd5bf2f74fa770a938000010f5fd37e4fa770a906870010f605bfa6fcbdd3e9dc2a50000003fa6fcc093e9dc2a4035c0000087afe9bf2cb4fa770a93800000f69bf2f74fa770a900d70010f6163fa6fcbdd3e9dc2a500021ebfa6fcce97ba7d46854a00043d836fe9bf2f74fa5e0a9400087afe9bf2f757e974ee1528
  | 8, 4, 1 => 0x112a1ebfa6fcbdd3e95216300021ebfa6fcbdd5527d3b836e00043d864f69bf2f74fa770a9400087afe9ce37e6a8bdd3e9dc80010f5fd37e5ee9f4ee15200500021ebfa6fcbdd3ea203b854a00000087afe9c4af74fa770a938000010f5ed37e5ee770a908670010f5fd37e5ee9f4ee15221100021ebfa6fcbdd2ea413b854a00043d6fcbdd3e9dc2a44c80fc0000010f5fd37e6749f4c795270000021ebfa6fcbdcde15210ce0022cc3d7f4df97ba7d2f054a00000087afe9bf3505ee5e0a9380087afe9bf2f74fa7709911f8
  | 8, 4, 2 => 0x1129fd37e5ee9f4ee15201b00021ebfa6fcbdd3e9f93b854a00043d7f4df97ba7d3b85485c400087afe9bf2f74fa548588a880010f5fd37e5ee9f5039dc2a500021ec2b7f4f3dbf27d3b854a00043d7f4df97ba7d3b8630a9400087afe9bf2f74fa5e0a901f80011521ebfa6fcbdd3e9dc26500021ebfa6fcbdd3e9dc2f054a00043d7f4f3daf2f74fa770a9400087afe9bf35b5ee9f4ee15280010f5fd37e5ee9f4ee15200300021ebfa6fcbdcee16b2a421a00043d7f4df990af74ba770a940000010f5fd37e5ee9f4dc1527
  | 8, 4, 3 => 0x10f5fd3da6fc9f4ee1520c300021ebfa6fcd397ba7d3b854a00043d7f4d797ba7d4ba770a9400087afe9bf2f74ba770b995280010f5fd37e5ee9f4ee15206900021fc3d6fcbdd3e9dc2a407e00043d7f4f35af2f74fa770a940008c70f5fd2f74fa770a903f80010f5fd37e5ee9f4ee1121b7000221c3d7f4df97ba7d2a42c600043d7f4df97ba7d2f054863c00087afe9bf2f74fa8ccee13280010f5fd37e6a0b5d3e9dc2a50000003fa6fcbdd3e9782a4035c0046387afe9bf27d3b854830c00087afe9bf2f74fa5485880d8
  | 8, 4, 4 => 0x10f5fd37e5ee9f4ee1712a500021ebfa6fcbdd54a7d3b84ca00000087afe9e3b7e4fa770a938000010f5fd37e5ee5e0a908670011761ebfa6fcbdd3e9dc2a500021ebfa7b4bdd3e9dc2a40fe00043d6fcbdd3ea383b85480fc00087afe9bf2f74fa6a8a90b1800112a1ebfa6fcbdcee15210d00021ebfa79edf93e9dc2a440e00043d7f4ecdbf2f74fa770a9400087afe9d737e5ee9f4ee152887afe9bf2f758a9f4ee1520c320021ebfa6fcbdd3e9dc2a425a00043d7f4df97babf4fa770a9400087afe9bf35e5ae9f4ee1528
  | 8, 4, 5 => 0x10f5fd3c76fcd513e9dc2a500021ebfa6fcbdd3e9782a43c600000087afe9bf32a4fa770a9380087afe9bf2f74fa770ae80d80010f5fd37e5ee9f5209dc2a500021ec307f4df97ba7d3b854a00000087adf97ba7d3b85480cb8007f4df97ba7d3b86a8a900d80010f5fd37e5ee770a908601b00021ebfa6fcce97ba7d3b836e00043d836fe9bf2f74ba770a940000010f5fd37e5ee7e4a9086787b0adfd37e5ee9f4ee1520c320021ebfa6fcb5d3ea343b854a00043d7f4e85bf2f74fa77099400087afe9bf2f74fa8c8ee1528
  | 8, 4, 6 => 0x87afe9bf2f74fa770a91030c320021ebfa6fcc7d6ba7d3b854a00045e87af69bf2f74fa770a940000010f611b7e5ee92cee1527001015fd37e5ee9f4ee15201b00021ebfa6fcda57ba7d3b854a00045987afe9bf2f74ba770a9400087afe9bf3215ee9f4ee15280010f5fd2f74fa770a913207f00022f43d7f4df97ba7d37854a00000087afe9af2d74fa770a9380087adf97ba7d3b85485881f80000021ebfa6fcbdd381dc2a4e0021ec1e7f4df97ba7d3b854a00043d7f4df93e9dc2a44c830c00087afe9bf2f74fa770b81528
  | 8, 4, 7 => 0x10f5fd37e5ee9f52a1dc2a5000227c3d7f4df97ba6c3b854a00000087afe9bf2f74ba54858b80087b08dfd37e6a0bdcee1528000fe9bf2f75109f4ee15201b00021ebfa6fcbdd6ba7d37854a00043d77edf97ba7d3b85480fc0000010f5fd37e5ee9b0ee15270010f5fd37e640bdd3e9dc2a500022f43d7f4df97ba7d3b852600043d7f4ec1bf2f74fa7706dc0000010f5bf2f74fa7709901f70010f5fd37e5ee9f4ee1321f900021ebfa6fcb5d3e9dc2a421a00043d7f4bdd3e9dc2a40fc1cc00087afe9bf2f73b86a8a90868
  | 8, 4, 8 => 0x10f5fd37e5ee9f4ee15d2a500000043d7f4da57ba7d3b8549c0043d814fe9bf2f74fa7706dc00087b0d1fd37e5ee9f4ee13280010f5fd37e5ee9f4ee1321ed00021ebfa6bcbdd3e9dc2a436e00043d7f4df97ba7d3b85cca9400087afe9dfb7e5ee9f4d295280010f5fd37e5ee9f4ee0db0c300021ebfa6fcbdd2e9dc2a407e00043d7f4ec17ba7d3b866ca9400087afe9bf3455ee9f4ee15280010f5ed37e5eeb5d3e9dc2a500021ebfa6fcbdd3e9dc2a444600043d7f4df9a52f74fa770a9400087afe9bf2f75489f4ee1528
  | 8, 4, 9 => 0x10f5fd37e5ee9f4ee13207f000211bfa6fcbdd3e9dc2a403600043d7f4df97ba7d3b85482b40008bd0f5fd37e5ee9f4bc15280010f5fd2f74fa8e0ee15207f00021ebfa6fcd297bac53b854a00043d836fe9bf2f74fa770a9443d7f4df97bad74fa770a906890011521ebfa6fcb5d3e9dc2a500021ebfa6fc9f51c1dc2a418600043d826df97ba7d3b854890400087afe9bf2f74fa6f0a90f5800000227bfa6fcbdd3e9bc2a4e0021ec237f4df97ba7d2a42c600043d832fe9bf2f74fa770a94000000fe9bf2f74ba770a900d7
  | 8, 4, 10 => 0x10f5fd37e5ee9f51d1dc2a500021ebfa7b4df97ba7d37854a00043d7f4df97bad74fa5e0a9400087b0adfd35e5ee9f4ee15280010f5fd37e6a0bdd3e9dc1b700021ebfa6fcbdd3e9dc26448200043d7f4df93e9dc2a42c430c00087afe9bf2f757c9f4ee15280011661ebfa6fcbdd3e9dc2a5000231c3d7b4df97ba7d3b854a00000087afe9bf2f74fa62ca9380087b0adfd37e58a9f4ee152800118e1ebfa6fcbdd3e9bc2a500021ebfa6bcbdd3e9dc31e54a00043d7f4d797bac54fa770a9400087af3dbf2f74fa770a901f8
  | 8, 4, 11 => 0x21ebfa6fcbdd2c9dc2a4e0021ebfa77edf93e9dc2a418600043d7f4df97ba8d4fa770a9400087afe9bf3504fa8e0ee15280000021ebfa6fcbdd3e952162e0021ebfa6fcbdd4927d2a42c600043d7f4e85bf2d74fa770a9400087b0d1fd37e5a69f4ee15280010f609bfa6fcbdd3e9dc26500021eb7e5ee9f52e9dc2a407e00000087afe9bf2f72f05487e38000010f5fd37e4fa7709906170010f5fd37e6bcbdd3e9dc1b710f5fd37e5eeafd3ea4b3b854a40043d7f4bdd3e9dc2a42c41fc00087b08dfd37e5ee770a90868
  | 8, 4, 12 => 0x10f5fd3cc6fcbdd3e9dc2a500021ebfa6fcbdd3ea2e2a448200043d7f4df97bace4fa770a9400087afe9bf3375ee9f4ee15280010f5fd35e5ee9f4ee15220700021ebfa77ebdd3e9dc2a40fe00043d7f4df97bac44fa770a9400087afe9bf2f74fa770a900480010f5fd35e5ee9f4ee19b2a500021ec1f7f4df97ba7d3b854a00043d7f4df97ba7d4687706dc0000010f5fd37e5ee770a9080700113e1ebfa6fcbdd3e95216300021ebfa6fcbdd3e9dc2a407e00043d7f4df962a7d3b854881c0000010f5fd2f74fa7709903f7
  | 8, 4, 13 => 0x21ebfa6bcbdd3e9dc1b6e00231c3d7f4df97ba7d2f054a00043d868fe9e7af74fa770a9400087b0a9fd37e5ae9f4ee15280000021ebfa6fcbdd3a1dc2a4e0021ebfa6fcbdd3e9dc2a445a00045487afe9bf2ea4fa770a9400087afe9bf27d3b85483085480010f5fd37e5ee9f4ee1521e9000227bfa6fcbdd3e9dc2a403600043d7b4df97ba7d3b85489940008bcfe9bf35e5ee9f4ee15280010f5fd37e6a8bdd3e95216300021ebfa6fcbdd3e9dc2a431e00043d7f4df97ba7d378548994000000fe9bf2f74fa770a900d7
  | 8, 4, 14 => 0x21ebfa6fcbdd3e9cb2a4e0021ebfa79edf93e9dc2a418600043d7f4df94727d3b854830c00087b0c9fd37e5ee9f4ee152800113e1ebfa6fcbdcee15210d00021ebfa7b4df97ba7d2f054a00043d7f4ed5bf2f74fa770a9400087afe9bf2f74fa548588a180010f5fd37e5ee9f4ee1520f900000043d7f4df97ba7d3b8575c0043d7f4df97ba7d3b836c4340000010f5fd37e5ee770a90867000fe9bf3545ee9f4ee15201b00021ebfa6fcbdd3e9dc2a403a00000087adf96ba7d3b85480fb80087afe9bf2d74fa770a90fc8
  | 8, 4, 15 => 0x10f61a3fa6fcb5d3e9dc2a500021ebfa6fcbdd3e9dc2a43c600043d7f4df9aa2f73b8548434000001179fd35e5ee9f4ee15270010f607bfa6fcbdd3e9dc2a500021ebfa6fcb5d3e9dc2a43da00043d7f4df97ba7d3b85484ec00087afe9e7af74fa770a903f800117a1ebfa6fcbdd2e9dc2a500021ebfa6fcd197ba7d3b854a00043d7f4df99527d3b85e0a9400087afe9bf2f75869f4ee152800113a1ebfa6fcbdd3e9dc2a500021ec217b4df97ba7d3b854a00000087b04dbf2f74fa7709038008990f5fd37e5ee9f4ee1528
  | 8, 5, 0 => 0x10f5fd37e5ee9f51a1dc20700021ebfa5ee9f52e9dc2a40fe00043d7f4d797baaa4fa770a9400087afe9bf2f74fa894ee15280010f5ed37e5ee9f51c1dc2a500000043d7f4df97ba783b8549c0043d7f4df97baa54fa770a9400087afe9bf2f74fa5e0a913280010f5fd37e4fa974ee1520c300021ebfa6fcbdd6ba5d3b854a00043d7f4df97babb4fa54858c00087afe9bf2f74fa8e0de15280010f5fd37e5ee9f4ee1521f300021ebfa6fccb57ba7d3b854a00043d6fcbdd3e9dc2a436c0fc0007f4df97ba7d3b85480680b8
  | 8, 5, 1 => 0x10f5ed37e5ee9f4ee15216300021eb7e5ee9f4ee18f2a407e0003fa7b4df9af2f74fa770a9400087adf97bac54fa770a901f80010f5fd37e5ae9f4ee15224100021ebfa6fcbdd3e9bc2a42c600043d7f4df97ba7d3b854816400087afe9bf2f74fa8d0a90f680010f5fd37e5ee974ee1521f700021ebfa6fcbdd3e9dc1b63420003fa6fcbdd5da7d3b854806c00087afe9bf2f74fa8fcee15280011521ebfa6fcbdd3e9dc1b700021ebfa6fcb5d3e9dc2a40fe00043d7b4df9a9af74fa770a9400087afe9bf2f75a69f4ee1528
  | 8, 5, 2 => 0xfe9c4b7e5ee9f4ee15201b00021ebfa77edf97ba7d37854a00000087afe96ba7d3b85481fb8008c70f5fd37e5ee974ee15280010f5fd37e5ee9f4f81dc2a500021ebfa6fcbdd3ea263b854a00000087af69bf2f74fa77099380087afe9bf2f74fa770a90f28000fe9bf2f74fa770de15201b00021ec137f4df96ba7d3b854a00043d7f4df97baba4fa6f0a9400087afe9af2f74fa770a911280010f615b7e5ee9f4ee15203f00000043d7f4df97ba7d3784c9c0043d7f4df97ba7d35466ca9400087afe9bf2f7576770a90868
  | 8, 5, 3 => 0x10f5fd37e6749f4ee18f2a500021ebfa6fcbdcee1bc2a421a00043d7f4df99b2f74fa770a9400087afe9bf3505ee770bc15280010f5fd3da6fcbdd2e9dc2a500021ebfa718df97ba7d3b854a00000087afc5bf2f74fa770a9380087afe9bf3755ee9f4ee15280010f5fd37e5ee9f51c1782a500021ebfa6fcce17ba7d3b854a00043d7b4efdbf2f74fa770a9400087afe9bf2f74fa770a9018800117a1ebfa6fcbdd3e9dc2a500021ebfa742df97ba7d3b836e00043d7f4df97ba7d49654858c00087afe9bf2f74fa7706d8d58
  | 8, 5, 4 => 0x10f5fd37e5ee9f4bc15216300021ebfa720df97ba7d3b854a00043d7f4df97baaa4fa8d0ee400087afe9bf2f74fa770dc15280011961ebfa6fcbdd3e9dc2a500021ebfa5ee9f4ee1521b60fe00043d7f4eb1bf2f74fa770a9400087afe9cfb7e5ee9f4ee15280010f5fd37e6aebdd3e9dc2a500021ebfa6fcbdd6ba7d3b854a00043d7f4df93e9dc2a436c30c00087afe9af33a5ee9f4ee15280010f5bf2f74fa770a910303f0001fd37e5ee9f5259dc2a40360000007f4f69af2f74fa770a9380087adf97ba7d3b866ca901f8
  | 8, 5, 5 => 0x10f5fd37e5ee8d1039dc2a500021ebfa6fcbdcee15210c1ee00000087afe9baaf74fa770a9380087afe9bf2f74ba770a913280010f5fd3cf6fcbdd3e9bc2a500021ebfa79cdf96ba7d3b854a00044a87afe9bf2f74fa71ca9400087afe9e0b7e5ee9f4ee15280010f5fd37e5ee9f4ee1521f700021ebfa6fcbdd259dc2a421a00043d7f4df97bac24fa770a9400087afe9bf3105ee9f4ee15280000021eb7e5ee9f4ee0db03ee0021ebfa6fcbdd3e9dc1f836e00043d7f4df97ba7d3b8548a6c000000fe9c4af74fa770a900d7
  | 8, 5, 6 => 0x10f5fd37e5ee9f4ee0f61b700021ebfa6fc9f4ee18f2a418600043d7f4efdbf2f74fa5e0a9400087afe9bf2d74fa770c715280010f5fd37e5eebc93e9dc2a500021ebfa6fcb153e9dc2a418600043d7f4df97ba7d3b854804400087afe9bf30e5ee9f4ee0db8000fe9bf2f74fa770bc15201b00021ebfa5ee9f4ee1642a40fe00043d7f4f55bf2f74fa770a940000010f5fd37e5ee9f4bc13270010f5fd37e5ee9f4ee1521eb00021ebda79edf97ba7d3b854a00043d7f4ec1af2f74fa770a940008950f5fd37e5ee9f4ee1328
  | 8, 5, 7 => 0x10f5fd37e5ee770bc15210d00021ebfa6fcbdd2ea373b854a00043d7f4df97ba7d4ba6f0a940008c70f5fd37e5ee9f4ee15280010f615bfa6fc9f4ee1520c300021ebfa6fcd417ba413b854a00043d7f4bdd3e9dc31e5481fc0000010f5fd37e5ee9f51a0f670010f5fd37e5ee9f4ee13201b00021ebfa6fcbdd3ea343b844a00043d868fe9bf2f74fa7706dc00087afe9bf2f757e9f4a90b180010f5fd2f758a9f4ee15207f00021ebfa6bcbdd3e9dc2a418600043d7f4df97babd4fa770a9400087afe9bf2f75c49f4ee1528
  | 8, 5, 8 => 0x10f5fd37e5ee9f4ee0db07f00021ebfa6fcbdd3ea412a42c600043d7f4df9b8af74fa770a9400087afe9bf2f74fa770d513280010f5fd37e5ee9f4ee1321c500021ebfa7b4df97ba7d3b854a00043d7f4df97b9f93b854843400087afe9d6b7e5ee9f4ee1528000fe9bf2f757e9f4ee15201b00021ebfa742df97ba7d3b840e00043d856fe97ba7d3b85481fc00087afe9bf2f74fa8d8ee15280000021ebfa6fcbdd3e952156e0021ebda6fcbdd3ea5d3b854a21ebfa6fcbdd5527d3b85483b48008b30f5fd37e5ee9c0ee1528
  | 8, 5, 9 => 0x11721ebfa6fcbdd3e9dc2a50001fd37e5ee9f5209dc2a403600043d7f4e81bf2f74fa77099400087afe9bf2f74fa770900db80010f5fd2f74fa770cd95207f00021ebfa6fcbdd5f9dc2a421a00043d7f4df990af74fa54858c00087afe9e7b7e5ee9f4bc15280010f5fd37e5ee9751c1dc2a500021ebfa6fc9f4ee15220618600043d7f4df93e9dc33654830c00087adf97ba7d3b85480f81980010f5fd37e660bdd3e9dc2a500021eb7e5eeaa93e9dc2a407e00043d7f4df97baea4fa770a9400087afe9bf2f75649f4ee1528
  | 8, 5, 10 => 0x10f5fd37e5ee9f4ee1521e100021ebfa6fcbdd3e9dc2a40e600000087afe9bf2f74fa75ca9380087b04dfd37e5ee9f4ee0db8000fe9bf3215ee9f4ee15201b00021ebfa6fcbdd3e9dc2dc54a00000087afe9bf27d3b836c30b80087afe9bf2f74fa770a913280000021ebda6fcb5d3e9dc2a4e0021ebfa6fcbdd3e9dc2063f200043d7f4d79a82f74fa770a940000010f5fd37e5ae9f4de15270010f5fd3cb6fcbdd3e9dc2a500021ebfa76cdf97ba7d3b854a00045787afe9bf2f74fa770a9400087afe97ba7d3b85488183f8
  | 8, 5, 11 => 0x21ebfa6fcbdd3e9dc29ae0021ebfa6fcbdd3e9fd3b854a00043d812fe9bf2f74fa770a9400087afe9af2f74fa770cd15280010f5fd37e5ee9f52e9782a500021ebfa6fcbdd209dc2a421a00045e87afd5bf2f74fa770a9400087afe9bf2f74fa770a900580000021ebfa5ee9f4ee0db07ee0021ebfa6fcbdd2e9dc2a42c600000087afb5bf2f74fa770a9380087afe9bf3525ee9f4ee15280000021ebfa6e2bdd3e9dc2a4e0021ec277f4df97ba7d3b854a00043d7f4e857ba7d3b854889400087adf97ba7d3b85488901f8
  | 8, 5, 12 => 0x113dfd37e5ee9f4ee1bc2a500021ec346fcd517ba7d3b854a00000087afe9e5af74fa770a9380087af69bf2f74fa770a90db80010f5fd37e5ae9f4ee1520d100021ebfa6fcbdd3ea373b854a00043d842fe9bf2f74fa770a9400087afe9bf3215ee770a908680000021ebfa6fcbdd2e9dc264e0021ebfa6fcbdd3e9bc2a436e00044a87af95bf2f74fa770a9400087afe9af2f74fa8d0ee15280010f61e3fa6fcbdd3e9dc2a500021ebfa6fcbdd2ea403b854a00043d7f4df97ba7d3b85489ec0008890f5fd37e5ee9f4ee1528
  | 8, 5, 13 => 0x21ebfa6fcbdd291dc2a4e0022543d7f4df96ba7d3b854a00043d850fe9bf2f74fa770a9400087b08dfd37e5ee9f4ee13280000021ebfa5ee9f4ee152072e0021fc3d7f4df97ba7d3b854a0003fa6fcbdd3e9dc2ba54806c00087afe9dd37e5ee9f4ee15280010f60dbfa6fcbdd3e95216300021ebfa6fccbd7ba7d3b854a00043d6fcce97ba7d3b85480fc00088f0f5fd37e5ee9f4ee15280010f5fd37e5ee9f4ee15205d00021ebfa6fcbdd3e9dc35854a00043d7f4efdbf2f74ba770a9400087b081fd37e5ee9f4ee1528
  | 8, 5, 14 => 0x10f5fd37e5ee9f4ee12020700021ebda6fcbdd62a7d3b854a00043d760df97ba7d3b85480fc00087afe97baaa4fa770a903f80010f5fd37e5ee9f4de18f2a500021ebfa6fcd4d7ba7d3b854a00043d7f4df97ba7d3b854825c0008b50f5fd37e5ee9f4ee15280011661ebfa6fcbdd3e95216300021ebfa6fcbdd62a7d37854a00041b7f4df97ba7d3b854806c00087afe9bf2f74fa770c595280010f5fd35e5ee9f4ee15210d00021ebfa6fcbdd3ea383b854a00043d7f4df95527d3b854830c0000010f5fd37e5ae9f4bc1527
  | 8, 5, 15 => 0x10f5bf2f74fa770a906103f00021ec2b7b4df97ba7d3b854a00043d7f4df97b9dc2f05487e400087afe9e7b7e5ee974ee1528001165fd37e5ee9f4ee15201b00021ebfa6fcde57ba7d3b854a00043d856fe9bf2f74fa6f0a940008950f5fd37e5ee9a0ee15280010f5fd37e5eeaa93e9dc1f900021ec317f4df97ba7d3b854a00043d7f4df96ba7d3b854806c0000010f61a3545ee9f4ee15270010f60abfa6fcbdd3e9782a500021ebda6fcbdd3e9dc31e54a00043d7f4e85bf2f74fa77089400087afe9bf2f74fa770a90138
  | 8, 6, 0 => 0x10f5fd3d96fcbdd3e9dc2a500021ebfa6fcbdd6627d3b854a00043d7f4bdd3e9dc2a44481fc0000010f5fd37e5ee9f4e395270010f5fd37e5ee9f5201dc2a500021ebfa6fcb5d3e9dc35454a00044a87afe9bf2e24fa770a9400089f0f5f4b7e5ee9f4ee15280010f5fd37e4fa770a91120c300021ebfa6fcbdd3e95216207e00043d7f4df97ba7d3b854803c00087afe9bf2f74fa5e0a90db80011461ebfa6fcbdd3e9dc2a500021ebfa6fcbdd3e9dc2a42c600000087afa5bf2f74fa770a9380087b06dfd37e5ee770a90868
  | 8, 6, 1 => 0x10f5fd3bf6fcbdd3e9dc2a500000043d7f4e857ba7d3b8449c0043d7b4df97ba7d3b866ca9400089f0f5fd37e5ee9f4ee13280010f5fd37e5eea20ee15201b00021ebfa6fcbdd3e9dc32254a00043d7f4df97ba7d3b84487e400087afe9bf2f74fa6f0a91038000fe9bf2f74fa770a901f01b00022a43d7f4d797ba7d3b854a00043d7f4df97ba7d3b854815400087afe9bf2f74fa6f0cd95280011661ebfa6fcbdcee15210d00021ebfa6fcbdd5d27d3b854a0000007f4df97ba7d2a42c406b8000010f5fd37e5ee9f4ee1327
  | 8, 6, 2 => 0x10f5fd37e5ee9f4c79782a500021ec087f4df97ba7d3b854a00043d7f4df97ba7d3b85486140000010f5fd37e5ee5485888670010f5fd37e6a8bdd3e9dc26500021ebfa6fcbdd3e9dc2a434a00043d7f4df97bac54fa5e0a940000010f5fd37e5ee9f4ee13d70010f5fd37e6749f4ee1520c300021ebfa724df97ba7d3b836e00000087afe9bf2f753c770a938000010f5fd3795ee9f4ee15270010f5fd37e5eea4d3e9dc2a500021ebfa6fcbdd3ea5d2e654a00043d7f4e4dbf2f74fa770a9400087af69bf2f74fa770a91038
  | 8, 6, 3 => 0x10f5fd37e6a0bdd3e9972a500021ebfa6fcbdd3e9dc2a41e200043d7f4df97ba7d3b836c66400087b0adfd37e5ee9f4bc15280010f5fd37e5ee9f4ee1cb2a500021ebfa6fc9f4ee1520c214a00000087afe9bf2f74fa8b8a9380087afe9bf2f74fa770a905480010f5fd37e5ee9f4ee15200700021eb7e6a0bdd3e9dc2a407e00000087af69bf2f74fa7706db80087afe9bf3505ee9f4ee10e80010f5fd33a5ee9f4ee15207f00021ebfa6fcbdcee15210c07e00044f87afe9bf2f74fa7709ec0000010f5fd37e5ee9f4de0db7
  | 8, 6, 4 => 0x10f5fd37e6acbdd3e9dc2a500000043d7f4df969a7d3b8549c0043d6fcbdd3ea343b85480fc00087afe9d82f74fa770a903f80010f5fd3cf6fcbdd3e9dc2a500021ec056fcbdd3e9dc2a403600043d7f4df97ba8e4fa770a9400087afe9bf2f74fa880a910380000021ebfa6fcb5d2e9dc2a4e0021ebfa760df93e9dc2a418600043d7f4e85af2f74fa770a9400087adf9af2f74fa770a901f80010f5fd37e5ee9f4bc16f2a50000003fa6fcbdd3e9dc2ba035c000007f4df97b9dc2a421806b80087afe9bf2f74fa5485889d8
  | 8, 6, 5 => 0x10f5fd37e5eeaa93e9bc2a500021ebfa79adf97ba7d3b854a00046887afe9bf2f74fa770a9400087afe9bf2f75769f4ee13280010f5fd37e5ee9f4ee12022500021ebfa5ee9f4ee1520c20fe0004547f4df97ba7d4ba770a9400087b0cdfd35e5ee9f4ee15280010f611bfa6fcb5d3e9dc2a500021ebfa6fcd419d27d3b854a00043d7f4df97b9dc2a42183e400087afe9bf2f74fa5e0a910380010d218bfa6fcbdd3e9dc2a500021ec297b4df97ba7d3b854a00043d7f4df97bab84fa770a9400087afe9bf2f74fa66cbc1528
  | 8, 6, 6 => 0x11661ebf16fcbdd3e9dc2a500021ebfa6fcbdd3e9e72a403600043d7f4df97ba7d3b854874c00087b0d1fd37e5ee9f4ee12e80000021ebe56fcbdd3e9dc2a4e0021eb7e5ee9f4ee15210c07e00043d7f4df98c2f74fa770a940008a90f5fd37e5ee9f4ee14180000021ebfa6fcbdd3e9781b6e0021ebda6fcbdd5527d3b854a00000087ad797ba7d3b85480fb80087afe9bf2f74fa974ee152800112a1ebfa6fcbdd3e9dc1b700021ebfa6bcbdd3e9dc2a43f200043d7f4df97ba5d3b85486dc00087afe9ddb7e5ee9f4ee1528
  | 8, 6, 7 => 0x21ec347f4d797ba7d3b854a00043d7f4d797ba7d3b85487b400087afe9bf2f74fa770de13280010f5fd37e5eea8d3e9dc2a500021ebfa6fcbdd3e9dc1b603600000087afe9bf3345ee9f4a9380087afe9bf2f74fa770a90c98
  | 9, 0, 0 => 0x87afe9bf2f74fa8d0ee152887afe9bf35e5ee9f4ee152887afe9bf3505ee9f4ee152887afe9bf2f74fa770a9061887afe9d837e5ee9f4ee152887afe9bf33a5ee9f4ee152887afe9bf2f74fa770a9112887afe9bf2f75549f4ee15280010f5fd37e5ee9f4ee0db787afe9bf2f74fa770a9103887afe9bf2f74fa770cd952887b0adfd37e5ee9f4ee152887afe9bf2f74fa770c7952887afe9bf2f758a9f4ee152887afe9bf2f74fa770a90db80010f5fd37e5ae9f4ee1527
  | 9, 0, 1 => 0x8950f5fd37e5ee9f4ee15280010f5ed37e5ee9f4ee15270010f5fd37e5ee9f4de15270010f5fd2f74fa770a903f787b04dfd37e5ee9f4ee15280010f5fd37e4fa770a9061787afe9bf2f74fa770a9120887afe9bf2f74fa770a903f887b0d1fd37e5ee9f4ee152887afe9bf2f74fa770a90f680010f5bf2f74fa770a901f787afe9bf2f74fa770a90fc887afe9d0b7e5ee9f4ee15288a90f5fd37e5ee9f4ee152887afe9bf2f74fa770a908680010f5fd35e5ee9f4ee1527
  | 9, 0, 2 => 0x87b06dfd37e5ee9f4ee152887afe9bf3215ee9f4ee152887afe9bf2f74fa904ee152887afe9bf2f757e9f4ee152887afe9bf2f74fa770bc152887afe9bf2f74fa92cee152887afe9bf2f74fa770de152887afe9bf2f75769f4ee152887afe9bf3545ee9f4ee152889f0f5fd37e5ee9f4ee15280010f5fd37e5ee9f4ee152787b08dfd37e5ee9f4ee15280010f5fd37e5ee974ee152787afe9bf2f74fa770d5152887afe9bf2f74fa770a900d80010f5fd37e5ee9f4bc1527
  | 9, 0, 3 => 0x87afe9bf2f74fa974ee152887afe9e7b7e5ee9f4ee152887afe9dfb7e5ee9f4ee15280010f5fd37e5ee9f4ee132787afe9bf2f74fa770a90b1887afe9bf2f74fa8e0ee152887afe9bf2f74fa770a9132887afe9ed37e5ee9f4ee15288c70f5fd37e5ee9f4ee152887afe9bf2f75ae9f4ee15288bd0f5fd37e5ee9f4ee15280010f5fd37e5ee770a90867000fe9bf2f74fa770a900d787afe9bf2f74fa770a901f80010f5fd37e5ee9f4a90b178b30f5fd37e5ee9f4ee1528
  | 10, 0, 0 => 0x10f5fd37e5ee9f4ee1527
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 48
  | 5 => 59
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
  | 0, 0 => 0x33333336b00000000000002aaaaaade000000000000015555552100000000000000cccccc94000000000000003c3c3c0c0000000000000003fc0383000000000000000003ff80000000000000000000007f
  | 0, 1 => 0xfffffffffffff000000000ffffc0000000000000000000003ffffffff00000000000003ffffffff00000000000003ffffff8000000000000003fffc007f00000000000003fc03fc7c00000000000003c3c3c3f3
  | 0, 2 => 0x1fe000fff800000007c0001c1f00fe07c000000730000380f8f1c780000006b000001ce6cdb640000005e0001fe31932498000000210001c7f070e3840000001400003e0ff01f800000000c000001fff0007c00000003
  | 0, 3 => 0x1fffffffffc0000007f0001fffffffffc0000007f0001fffffffffc0000007c0001fffffffffc000000730001fffffffffc0000006b0001fffffffffc0000005e0001fffffffffc000000000001fffff000000000007f
  | 0, 4 => 0xfffe000000007c000003800001ffffffffffffffffff0001ffffffffffffffff800001fffffffffd5555557f0001fffffffffcccccccff0001fffffffffc3c3c3c7f0001fffffffffc03fc03ff0001fffffffffc0003ffff
  | 0, 5 => 0xf1c7fe3193249800015521f1c6000003249800015500f03fc7f070e3840000cc94f03e000000e3840000cc800ffe3e0ff01f8000003c0c0ffe0000001f8000003c00fffe01fff0007c00000383fffe00000ffffc00000380
  | 0, 6 => 0x1fe000fff800003fc7c000000000fff800003fc00f001c1f00fe07c0003c3f3f00000000fe07c0003c3800fc0380f8f1c780003336b0fc000000f1c78000333000e3801ce6cdb640002aade0e3800000cdb640002aa80
  | 0, 7 => 0xfffe00000ffffc0003ff80fffe00000ffffc0003ff80fffe00000ffffc0003fc00fffe00000ffffc0003c380fffe00000ffffc00033300fffe00000ffffc0002aa80fffe00000ffffc00000000fffe00000000000003ff80
  | 0, 8 => 0xfffffffff000000003fffffffe00000ffffffffffffffffe00000ffffffffc007ffffe00000ffffd5557ffa1fffe00000ffffccccfff94fffe00000ffffc3c3fff8cfffe00000ffffc03ffff83fffe00000ffffc0003ffff
  | 0, 9 => 0xf1c7fe3193249801540121f1c6003190001801540101fffe01fff0000400fc0080f03fc7f070e38400cc0094f03e01f070000400cc00800ffe3e0ff01f80003c000c0ffe000ff00000003c0000fffffffffffffc0003ffff
  | 0, 10 => 0x1fffff0000003fc007f000001fff0000003fc0003f001c1f00fe07c03c003f3f00001f000007c03c003830fc0380f8f1c780330036b0fc0000f800078033003030e3801ce6cdb6402a802de0e3801ce60006402a80282
  | 0, 11 => 0xfffe01fff0007c03fc0003fffe01fff0007c03c00383fffe01fff0007c03300303fffe01fff0007c02a80282fffe01fff0007c00000000fffe01fff0000003fc0383fffe01ce60006403fc0382fffe000000000003fc0380
  | 0, 12 => 0xfffe01fff0007ffc03fc7cfffe01fff0007d57fd57a3fffe01fff0007ccffccf97fffe01fff0007c3ffc3f8ffffe01fff0007c03ffff83fffe01fff0007c03fc03fffffe01fff0007c03fc0383fffe01fff0007c03fc0380
  | 0, 13 => 0x3e060070038000000000fffe01fffffffc03ffff83000001ffffff8003fffc03fffffffffffffc03fc03fffffffe000fff8003fc03fcfffffffff324fc03fc03a3fffe01fffffffc03fc0383fffe01fff0007fffffffff
  | 0, 14 => 0xffe3e0ff00480143c140001c63e0190048014141400fffe07fff003fc0ffc0f87f03e060070e3840c0ccc84003e0600700383ffffffff003e0600700380cccccc94003e06007003803c3c3c0c003e06007003800c0c0c04
  | 0, 15 => 0xffe3e0ff000003c3c3c0c0ffe380f801c003c3c3c080ffe00000000003c3c3c0000003e0ff000003c3c000c00003e00001f803c003c0c0ff8380fe01f003838380c0fc0380f801c00303030080e38000e601b002828280c
  | 1, 0 => 0xffe3e0ff01f803c3c3c7f0ffe3e0ff01f803c3c3c0c0ffe3e0ff01f803c3c3c000ffe3e0ff01f803c3c000c0ffe3e0ff01f803c003c0c0ffe3e0ff01f80303030080ffe3e0ff01f802828280c0ffe3e0ff01f8000000000
  | 1, 1 => 0xffffffff0ff843c3c3c1c0ffe3e0ffffffc3c3c3c0c0ffe3e0ff01f83ffffffff0ffe3e0ff01f83c3c3c3f30ffe3e0ff01f817d7d7d2d0ffe3e0ff01f80fcfcfc9c0ffe3e0ff01f803ffc3f8f0ffe3e0ff01f803c3fff8c
  | 1, 2 => 0xf007c7f070e38444444414f007c63010208044444400fffe3ffff01ffc3ffc3f8ff0003ff0001ffc3fc03f8ffffe3e0ffffffc3c3fff8cf0003e0fffe07c3c3fc38c0ffffffffffffc3c3c3c7f0fffc1f00fe07c3c3c3c73
  | 1, 3 => 0xe3801ce60db04a8a8a89c003801ce6cdb64888888de003801c060c30488888894fffffffff0ff847c7c7c1cfffffe3ff03f807c7c7c0cf1c7fe3190248054545400f03fc7f070208444cc4480f007fe3193249844444421
  | 1, 4 => 0xf001c7f070e004ccccc0940001c7f0700000cccc0014f001c7f000e384ccc0cc940001c60000e380cc00cc14f039c1f060e304c8c8c894f001c1f000e007c3c3c3f3f001c1f000e004c0c0c090f001c1f000e00400000000
  | 1, 5 => 0xf03fc7f070e384cccc0014f03fc7f070e384cc00cc14f03fc7f070e384c0c0c090f03fc7f070e38488888894f03fc7f070e38400000000f03fc7f0700000cccccc94f03fc1f000e004cccccc90f03e0000000000cccccc80
  | 1, 6 => 0xf03fc7f070e3873333336bf03fc7f070e385ddddddb5f03fc7f070e384fcfcfc9cf03fc7f070e384cffccf97f03fc7f070e384cccfff94f03fc7f070e384ccccccfff03fc7f070e384cccccc94f03fc7f070e384cccccc80
  | 1, 7 => 0xffffc7f07ffffccccfff940fc1c7f07f1c78cccf3314ffffc7f070ff84ccccfc94f03ffffffffffcccccccfff03e380f8f1c78ccccccebf03ffffff0ff84cccccc9cf03fc7f07ffffccccccc94f03fc7f070e387ffffffff
  | 1, 8 => 0xfffffffff0ff84fcfcfc9cfffffffff0ff84000000000001fe0000ff80fc00fc1cffc1f9ff80fc04f0f0f098f1fffff1f0e784dcdcdc94ffffc7fff0e3fccffccf970fc1c60f80e3f8cf30cf17ffffc7fff0e384ccfccc94
  | 1, 9 => 0xf001fe30032499554155210001fe0003248154015420f001c1f003207d43c143a3f001c030032019414141210fc0380f8304791331132301c0380f8f1c791111116b01c0380183041911111121fffffffff0ff87ffffffff
  | 1, 10 => 0xf1c7fe3193249941414121f1c7fe3193249911111121f1c7fe3193249800000000f1c7fe3190000155555521f1c7fe0003248155555520f1c6000000000155555500f001fe31932019555541210001fe3190000155540021
  | 1, 11 => 0xf1c7fe319324997d7d7d2df1c7fe3193249957fd57a3f1c7fe319324995557ffa1f1c7fe319324995555557ff1c7fe3193249955555521f1c7fe3193249955555500f1c7fe3193249955540021f1c7fe3193249954015420
  | 1, 12 => 0xfffffe31933f9955557d21f1c7fffffffffd5555557ff1c601ce6cdb655555555ef1c7fffff324fd55555523f1c7fe319ffffd55555521f1c7fe3193249bfffffffff1c7fe3193249aaaaaaadef1c7fe31932499ddddddb5
  | 1, 13 => 0x1f839c1e3c71d999999b5fffffe3ff33f997d7d7d2dfe39c03e633b196969692dfffffffff324fd57fd57a30e39ffce6324e556a956a2fffffe3ff32499557d5521fffffe319ffffd5557ffa10e39fe319cdb655556aaa1
  | 1, 14 => 0xfe07c63e1c38e26666664a0e00000e0c18622222224a0e00000e0c1860000000000e000000000002222222000000000e0000022220004a000000000c180220022048000000000c006202020242f1fffff1f3e79dddddddb5
  | 1, 15 => 0xe0001ce0cd866a2a2a2da01c63fc19cc4e6969696d2000001ce6cdb66828282de000001c00cc066828282d2000001c00cc064000000000000000000000282828280000001c000000282800052000000000cc00280028050
  | 2, 0 => 0xf1c600319cdb1aa956a95d003801c06cdb06a88aa8dc000000000fff82a803fc5c0e3800000cdb66a802aadc000000000cdb02a802a85c000000000cdb000000000000000000000002a802a80000000000000002a800005c
  | 2, 1 => 0xe0001ce0cdb66aaa2aade000001c00cdb66aa82aade000001c00cdb66a802a85c000001c00cdb66828282d2000001c00cdb6400000000000000000cdb02aa82aadc000001c00cc066aa8282de0e00000e0cdb62aa22aa5e
  | 2, 2 => 0x1ce600002aaaa82de0e0001ce6c1862aaaa225ef1c601ce63249aaaa9555e003801ce60c306aaa888de0e3801ce600066aaa802de000001ce600002aaa8005e000001ce6000000000000000000000000002aaa80000
  | 2, 3 => 0xe38000000000000000000000001ce6cdb66aaaaaade000001ce6cdb02aaaaa85e0e0001ce6cd866aaaaa2de000001ce6cc066aaaa82de000001ce6cc066aaa8005e000001ce6cc066828282d2000001ce6cc06400000000
  | 2, 4 => 0xe3800000cdb02aaaaaa800e3800000cdb02a802a85c0e3800000cdb00000000000e380000000002aaaaaadc0e3801c00cc066aaaaaad20e38000e0c1862aaaaaaca0e39fe3193249aaaaaaaa10e380000000002aaaaaa80
  | 2, 5 => 0xe3801ce6c1862aaaaaade0e3801ce600002aaaaaade0e3801ce600002aaaaaa800e3801ce600002aaa8005e0e3801ce600000000000000e3801c00cdb66aaaaaade0e38000e0cdb62aaaaaade0e3800000cdb02aaaaaadc
  | 2, 6 => 0xe3801ce6cdb64888888940e3801ce6cdb642828280c0e3801ce6cdb6402a802820e3801ce6cdb640002aa800e3801ce6cdb640000005e0e3801ce6cdb64000000000e3801ce6cdb02aaaaaade0e3801ce6cc066aaaaaade
  | 2, 7 => 0xe3801ce6cdb66828000520e3801ce6cdb66800280500e3801ce6cdb662222224a0e3801ce6cdb66222222000e3801ce6cdb662220004a0e3801ce6cdb66200220480e3801ce6cdb66020202420e3801ce6cdb6555555521
  | 2, 8 => 0xe3801ce6cdb66aa82aade0e3801ce6cdb66aa22aa5e0e3801ce6cdb66a802a85c0e3801ce6cdb66a802a8000e3801ce6cdb66a800005c0e3801ce6cdb66a2a2a2da0e3801ce6cdb66828282d20e3801ce6cdb6682828280
  | 2, 9 => 0xe3801ce6cdb66aaaaaad20e3801ce6cdb66aaaaaaca0e3801ce6cdb66aaaaaa800e3801ce6cdb66aaaaa85e0e3801ce6cdb66aaaa82de0e3801ce6cdb66aaaa225e0e3801ce6cdb66aaa8005e0e3801ce6cdb66aaa80000
  | 2, 10 => 0xe3801ce6cdb66eeeeeede0e3801ce6cdb66bebebede0e3801ce6cdb66abfeabdf0e3801ce6cdb66aaabffde0e3801ce6cdb66aaaaaaff0e3801ce6cdb66aaaaaade0e3801ce6cdb66aaaaaade0e3801ce6cdb66aaaaaadc
  | 2, 11 => 0xe3801fffcdb7eaaaaaadf0e3801ce6ffffeaaaaaade0e3801ce6cdb67ffffffff0e3801ce6cdb67ffffffde0e3801ce6cdb67fffeaaff0e3801ce6cdb67feabfefe0e3801ce6cdb67ebebebff0e3801ce6cdb67bbbbbbff
  | 2, 12 => 0xe3801fffcdb66abfeaadf0ff801cfecdb7eabbaabdf0ffe01cffcdb66aabeaadefffe01ce6ffffeaaabffde0e3801ce6fffe6aaabfede0ff801ce6fdf7eaaabbbde0ffe01ce6cdfe6aaaabede0e39fffffffffeaaaaaaff
  | 2, 13 => 0xf000300030060fe3fc7fe7cfbe6eeeeeedefe3fc7f070e386eeeeee94f03fc7f07cfb86ecceecdc0ffe3fcffcdfe6bebebede0ffe01ce6cdb66bebebede0ffe3e0ffcdf82bc3ebc5cfffe01fffcdb7eabfeabdf
  | 2, 14 => 0xf007b03030300000000000f007b03000063000000000f007b00030060000000000f007a02020242000000000f007800000000000000000000030303036300000000000003030303000000000000000303000063
  | 2, 15 => 0xf00000000fe07f0303c3e3000000000fc07f030383e30fc000000f1c7b030333630000380f8f1c7b0303036b000000000f007bffffffff000000000f007bc3c3c3f3000000000f007b3333336b000000000f007b03030363
  | 3, 0 => 0xe0000000f007b232323630000000e0f007b2323036b000000000f187b2303236b01c038018f047b13131363003e06007f03fb0f0f0f67fffe01ffff007f03ff03e3f00001f00f007f03c303e30fc0000f8f007b03330363
  | 3, 1 => 0x38000f1c0330033068000038000f1c0000000000000000000000033003300000003800000003300000680e00000e0f187b2323236b0e00000e0f187b030303630e00000e0f187a2222224a0e00000e0f187800000000
  | 3, 2 => 0x38000f1c7b3303336b000038000f1c7b30033068000038000f1c7b03030363000038000f1c7800000000000000000f007b33033363000038000f007b3303036b0e00380e0f1c633223326af03e39f07f1c0730cf30e8
  | 3, 3 => 0xe00380f8c18633332226b01c0380f83041b3331116bf03e380f80e3873330cceb0fc0380f80007b3330036b0000380f8000033330006b0000380f8000000000000000000000000003333000000e00380e0f1c7b3323336b
  | 3, 4 => 0x380f8f1c033333306b0e00380f8f187b3333236b0000380f8f007b3333036b0000380f8f007b3330006b0000380f8f007b030303630000380f8f0078000000000000380f8000033333036b000000000f007b33330363
  | 3, 5 => 0xfc000000f007b030303630fc000000f0078000000000fc00000000003333333630fc0000e0c18633333334a0fc1c7f070e387333333140fc00000000003333333000fc00000000000000000000000380f8f1c7b3333336b
  | 3, 6 => 0xfc0380f800003333333000fc0380f8000033330006b0fc0380f800000000000000fc038000f1c7b3333336b0fc038000f1c03333333680fc0000e0f187b3333336b0fc000000f007b333333630fc000000f007b33333300
  | 3, 7 => 0xfc0380f8f1c78033003030fc0380f8f1c78000333000fc0380f8f1c780000006b0fc0380f8f1c78000000000fc0380f8f1c033333336b0fc0380f8f007b3333336b0fc0380f8c18633333336b0fc0380f8000033333336b
  | 3, 8 => 0xfc0380f8f1c7a2222224a0fc0380f8f1c7a222222000fc0380f8f1c7a2220004a0fc0380f8f1c7a200220480fc0380f8f1c7a020202420fc0380f8f1c79111111210fc0380f8f1c78cccccc940fc0380f8f1c7830303008
  | 3, 9 => 0xfc0380f8f1c7b300330680fc0380f8f1c7b300330000fc0380f8f1c7b300000680fc0380f8f1c7b2323236b0fc0380f8f1c7b030303630fc0380f8f1c7b030303000fc0380f8f1c7b030000630fc0380f8f1c7b00030060
  | 3, 10 => 0xfc0380f8f1c7b333333000fc0380f8f1c7b3333306b0fc0380f8f1c7b3333036b0fc0380f8f1c7b3332226b0fc0380f8f1c7b3330006b0fc0380f8f1c7b333000000fc0380f8f1c7b3303336b0fc0380f8f1c7b3223326a
  | 3, 11 => 0xfc0380f8f1c7b33ff33eb0fc0380f8f1c7b3333ffeb0fc0380f8f1c7b3333337f0fc0380f8f1c7b3333336b0fc0380f8f1c7b3333336b0fc0380f8f1c7b333333680fc0380f8f1c7b333333630fc0380f8f1c7b3333334a
  | 3, 12 => 0xfc0380f8f1c7bffffffff0fc0380f8f1c7bffffffeb0fc0380f8f1c7bffff337f0fc0380f8f1c7bff33ff7f0fc0380f8f1c7bf3f3f3fb0fc0380f8f1c7bbbbbbbff0fc0380f8f1c7b7777776b0fc0380f8f1c7b3f3f3f6f
  | 3, 13 => 0xffe380fff1c7b333f336bfffe380f8fffff3333ffeb0fc0380f8ffffb3333ff6b0ff8380f8fdf7f3333bbeb0ffe380f8f1ffb33333f6b0fc1ffffffffff3333337f0fc03e0fff1ffb3333336f0fc0380f8fffff3333336b
  | 3, 14 => 0xffe3e0fff1ff83c3c3c0c0ffe3e0fff1ff8000000000ffe380f8f1c7b3f3f3f6b0fc03e0fff1c7b3f3f336f0fc03e0f8f1ffb3f333f6f0ff8380fef1f7b3b3b3b6f0fc63e0f9f1cfb3737376bfffe39ffff1c7f33ff33eb
  | 3, 15 => 0xf007800000000000000000fc07b83038373ffc7fe3f9f3cfb7777776bffc7fe3193249b77777721f1c7fe319f24fb575757630ffe3e0fff1ffbffffffff0ffe3e0fff1ffb3f3f3f6f0ffe3e0fff1ffb3333336b
  | 4, 0 => 0x1c00fc07f838383f3000001c00fc07f03030363000001c00fc07e828282d2000001c00fc07c00000000000000000fc07b838383f3000000000f007b838383e3000000000f007b03030363000000000f007a82828280
  | 4, 1 => 0xe3800000f007babababe30e3801ce6cdb67abababde000001ce6fc07fabab83ff0e3801ce6cdb67abaaaaff000001c00fdb7fab83abff000000000fdb7bab83abff000000000fdb7bab03ab7f0e3801ce6fdb67aaabaafe
  | 4, 2 => 0xfc039cf8fdc7fb3b3b3fb0fc0380f8f1c7bb3b3b3eb0fc0380f8fdc7bb333b37b0e3801ce6fdb7fabababff0e3801ce6fdb7f030303630e3801ce6fdb7eaaaaaade0e3801ce6fdb7c000000000e3800000fdb7babababff
  | 4, 3 => 0xfc0380f8fdf7b3333336b0fc0380f8fdf7aa802a85c0fc0380f8fdf78000000000fc0380f8f1c7bbb33bb6b0fc0380f8f1c7bbb33337f0e3839ce6fdf67baabbafe0e3801ce6cdb67baabbade000038000fdf03b803b87c
  | 4, 4 => 0xff801ce6cdb64000000000ff80000000003bbbbbb800fc039cfef1c7bbbbb337f0fc0380f8f1c7bbbbb336b0e3839cfecdb67bbbaaaff0e3801ce6cdb67bbbaaade000039cfe00003bbb8007f0fc0380f8fdf7bbb33bb7f
  | 4, 5 => 0xff801ce6fdb7fbbbbbbff0ff8380f8f1c7bbbbbbbeb0ff8380f8f1c7b3333336b0ff8380f8f1c7aaaaaaa800ff8380f8f1c78000000000ff801ce6cdb67bbbbbbde0ff801ce6cdb67333333000ff801ce6cdb66aaaaaade
  | 4, 6 => 0x1c0000fe0000000000000000000000003c003c0000001c000000003c00000700ff839cfefdf7fbbbbbbff0ff839cfefdf7f3333336b0ff839cfefdf7eaaaaaade0ff839cfefdf7c000000000ff8380f8fdf7bbbbbbbff
  | 4, 7 => 0x3c3c000000001c1c00fe07fc383c3f3000000000f007bc383c3e30001c0000fe07bc303c373000000000f007bc303c3630001c1c00fe067c283c2f20fffc00fffe003c03fc0700001c0000fe003c003c070
  | 4, 8 => 0xf007bc3c383e30001c1f00f007bc3c30373000000000f007bc3c303630001c1f00cc067c3c282f30fffc1f0001f83c3c03c73f001c1f000007fc3c003f30001c1f0000003c3c000730001c1f000000000000000
  | 4, 9 => 0xf00000000f007800000000f0000000000003c3c3c3e3f00001c00cc067c3c3c3d2f0003e0ff01f83c3c3c38cf0000000000003c3c3c380f0000000000000000000000001c1f00fe003c3c3c0730001c1f00fc07fc3c383f3
  | 4, 10 => 0xf001c1f0000003c3c00073f001c1f000000000000000f001c0000fe07bc3c3c3f3f001c0000fe003c3c3c3f0f00001c00fc07fc3c3c3f3f00000000f007bc3c3c3e3f00000000f007bc3c3c380f00000000f007b03030363
  | 4, 11 => 0xf001c1f00fe07c0003c380f001c1f00fe07c00000073f001c1f00fe07c00000000f001c1f00fe003c3c3c3f3f001c1f00f007bc3c3c3f3f001c1f00cc067c3c3c3f3f001c1f0000003c3c3c3f3f001c1f0000003c3c3c380
  | 4, 12 => 0xf001c1f00fe07e82828280f001c1f00fe07e82800052f001c1f00fe07e80028050f001c1f00fe07e02020242f001c1f00fe07d41414121f001c1f00fe07cc0c0c090f001c1f00fe07c3c3c3c0cf001c1f00fe07c03c00383
  | 4, 13 => 0xf001c1f00fe07fc003c000f001c1f00fe07fc0000070f001c1f00fe07f838383f3f001c1f00fe07f03030363f001c1f00fe07f03030300f001c1f00fe07f03000063f001c1f00fe07f00030060f001c1f00fe07e828282d2
  | 4, 14 => 0xf001c1f00fe07fc3c3c073f001c1f00fe07fc3c30373f001c1f00fe07fc3c282f3f001c1f00fe07fc3c00073f001c1f00fe07fc3c00000f001c1f00fe07fc303c373f001c1f00fe07fc283c2f2f001c1f00fe07fc003c070
  | 4, 15 => 0xf001c1f00fe07fc3c3fff3f001c1f00fe07fc3c3c3fff001c1f00fe07fc3c3c3f3f001c1f00fe07fc3c3c3f3f001c1f00fe07fc3c3c3f0f001c1f00fe07fc3c3c3e3f001c1f00fe07fc3c3c3d2f001c1f00fe07fc3c3c380
  | 5, 0 => 0xf001c1f00fe07ffffffff3f001c1f00fe07fffffc3fff001c1f00fe07fffc3fffff001c1f00fe07ff3f3f3fbf001c1f00fe07febebebfff001c1f00fe07fd7d7d7f3f001c1f00fe07fcfcfcff7f001c1f00fe07fc3ffc3f3
  | 5, 1 => 0xf007c7f01fe0ffc7c7c7f3ffffc1ffffe07fc3ffc3f3ffffc1f00fffffc3c3fff3f001c1f00fffffc3c3fff3f001ffffffffffc3c3c3fff001c7f07fe3ffc3c3c3f7f001c1f00fffffc3c3c3f3f001c1f00fe07fffffffff
  | 5, 2 => 0xe3801ce6cdb67eaabeade0001c0000ffb03e803e87cfe01c1fe0ff87fe3e3e3fbf001c1f00ff87fe3c3e3fbf1c7fff19fe4ffd7d7d7f3f03fc7f07fe3ffcfcfcff7f001c7f07fe07fcfcfc3f7f001c7f00fe3ffcfc3cff7
  | 5, 3 => 0x1c1fe600003ebe8007ff001c1f00ffb7febc3ebfff001c1f00ffb7fc3c3c3f3f001c1f00ffb7ea802a85cf001c1f00ffb7c00000000f001c1f00fe07febc3ebf3f001c1f00fe07febc3c3ff0e39c1ce6ffb67eaabeafe
  | 5, 4 => 0xfe39c1fe6ffb7c00000000fe39c1f00fe07febebebf3fe3801ce6cdb67ebebebdefe380000000003ebebeb80f001c1fe6fe07febebc3fff001c1f00fe07febebc3f30e39c1fe6cdb67ebeaaaff0e3801ce6cdb67ebeaaade
  | 5, 5 => 0xf001f9f00ffc7ff3c3f3fbf001c1f00fe07ff3c3f3f30fc1f80f8ffc7bf333f37b0fc0380f8f1c7bf333f36b0001f8000ffc03f003f078fe39c1fe6ffb7febebebfffe39c1fe6ffb7fc3c3c3f3fe39c1fe6ffb7eaaaaaade
  | 5, 6 => 0xffc1c1f00fe07ff3f3f3f3ffc0380f8f1c7bf3f3f3ebffc00000000003f3f3f380f001f9ff8fe07ff3f3c3fbf001c1f00fe07ff3f3c3f30fc1f9ff8f1c7bf3f3337b0fc0380f8f1c7bf3f3336b0001f9ff800003f3f0007b
  | 5, 7 => 0x1fe00000003fc00007c0001fe000000000000000000000000000003fc000000fff9f9ffefff7ffbfbfbffffc1f9ff8ffc7ff3f3f3fbffc1f9ff8ffc7fc3c3c3f3ffc1f9ff8ffc7f3333336bffc1f9ff8ffc7c00000000
  | 5, 8 => 0x3fc03fc5c000001fff0007ffc03fc0300000000000003fc03fc0000000000000000000000000001fe000fe003fc03c07c0001fe000f1c03fc03307c0001fe000cdb03fc02a87cfffffe0000007ffc0003fc
  | 5, 9 => 0x1c0000ffb03fc03fc7c0001c0000fe003fc03fc70000038000fdf03fc03fc7c000038000f1c03fc03fc68000000000cdb03fc03fc5c000000000cdb03fc03fc00000000000cdb02a802a85c000000000cdb0000000000
  | 5, 10 => 0x1fe000fff80000000000001fe000fe003fc03fc7c0001fe000f1c03fc03fc7c0001fe000cdb03fc03fc7c0001fe00000003fc03fc7c0001fe00000003fc03fc000001fe00000003fc00007c0001fe0000000000000000
  | 5, 11 => 0x1fe000fff82800280500001fe000fff82200220480001fe000fff81540154200001fe000fff80cc00cc140001fe000fff803c003c0c0001fe000fff8003fc03830001fe000fff800003fc000001fe000fff800000007c
  | 5, 12 => 0x1fe000fff83b803b87c0001fe000fff83300330680001fe000fff83300330000001fe000fff83300000680001fe000fff83000300600001fe000fff82a802a85c0001fe000fff82a802a8000001fe000fff82a800005c
  | 5, 13 => 0x1fe000fff83fc02a87c0001fe000fff83fc00007c0001fe000fff83fc0000000001fe000fff83f003f0780001fe000fff83e803e87c0001fe000fff83c003c0700001fe000fff83c003c0000001fe000fff83c0000070
  | 5, 14 => 0x1fe000fff83fc03fc7c0001fe000fff83fc03fc7c0001fe000fff83fc03fc700001fe000fff83fc03fc680001fe000fff83fc03fc5c0001fe000fff83fc03fc000001fe000fff83fc03c07c0001fe000fff83fc03307c
  | 5, 15 => 0x1fe000fff83ffc3ffff0001fe000fff83ff33ff7f0001fe000fff83feabfefe0001fe000fff83fd57fd7d0001fe000fff83fccffcfc0001fe000fff83fc3ffc7c0001fe000fff83fc03fffc0001fe000fff83fc03fc7f
  | 6, 0 => 0xfffffe000ffffffc03fffcfffe00000ffffffc03ff800001fffffffffffc03fc7f0001fe319fff9bfc03fc7d0001fe000ffffffc03fc7c0001fe000fff83ffffffff0001fe000fff83fffffffc0001fe000fff83fffffc7f
  | 6, 1 => 0x1fe000fffe3fe03fe7ef1c7fe319fff9bfd57fd7df1c7fe3193249bfd57fd210001fe319fff83fd57fc7df03ffff07fff87fccffcfcf03fc7f070e387fccffc940ffffe0fffff83fc3ffc7c0ffe3e0ff01f83fc3ffc0c
  | 6, 2 => 0x1ffce6fff83feabfc7e0001fe000fff83feabfc7c0e39ffce6cdb67feaaaafe0e3801ce6cdb67feaaaade0001ffce600003fea8007e0001ffc00fffe7fe83fefe0001fe000fff83fe83fefc0e01fe0e0fffe3fe23fe7e
  | 6, 3 => 0xe39ffce6fffe6aaaaaade0e39ffce6fffe4000000000e39fe000fff83feabfefc0e3801ce6cdb67feabfede0e3801ce6cdb67fc03fc000e3801ce6cdb66aaaaaade0e3801ce6cdb64000000000e380000000003feabfe80
  | 6, 4 => 0x1fe000ffff8000000000001fe000fff83ff03ff7c000000000fdb7bff03ff7f000000000f007bff03ff630001fe000fff83ff03fc7f0001fe00000003ff00007f0e39ffce6fffe7feabfefe0e39ffce6fffe7fc03fc7c
  | 6, 5 => 0x1fe0f8fff83ff33fc7f0001fe000fff83ff33fc7c0fc1fe0f8f1c7bff33337f0fc0380f8f1c7bff33336b0001fe0f800003ff30007f0001fe000ffffbff03ff7f0001fe000ffffbfc03fc7c0001fe000ffffb03030363
  | 6, 6 => 0xfc1fe0f8ffff8000000000fc1fe000fff83ff33ff7c0fc0380f8fdf7bff33ff7f0fc0380f8f1c7bff33ff6b0fc0380f8f1c7bfc03fc000fc0380f8f1c7b3333336b0fc0380f8f1c78000000000fc00000000003ff33ff00
  | 6, 7 => 0xff9ffcfefffffffbbffff0ff8380f8f1c7bffbbffeb0ff801ce6cdb67ffbbffde0001fe000ffffbff83ffff000000000fdb7bff83ffff0fc1fe0f8ffffbff33ff7f0fc1fe0f8ffffbfc03fc7c0fc1fe0f8ffffb3333336b
  | 6, 8 => 0xf001c1f00fe07c00000000f0000000000003ffc3ff800001fff00fff83ffc3fc7f0001fe000fff83ffc3fc7cf001fff00fe07fffc3c3fff001fe00000003ffc3c3fcf001c1f00fe07fffc3c3f30001fff0000003ffc0007f
  | 6, 9 => 0xf001fff00ffffffc03fc7cf001fff00fffffc3c3c3f3f001fff00ffffc00000000f001fe000fff83ffc3fffcf001c1f00ffb7fffc3fffff001c1f00fe07fffc3fff3f001c1f00fe07ffc03fc00f001c1f00fe07fc3c3c3f3
  | 6, 10 => 0x380f800003fffc006b000001ce600003fffc005e000000000ffffffffc000000000000000003fffc00000000000000000000000000ffc1ffff8ffffffff3fffffe39fffe6fffffffebfffff001fff00fffffffc3ffff
  | 6, 11 => 0x1fffff000000000007f0001fffff00000000000000001fff0000003fffc007f0001fe0f800003fffc007f0001fe00000003fffc007c0001c1fe600003fffc007f0001c1f0000003fffc0073000039cfe00003fffc007f
  | 6, 12 => 0x1fffff00002a800005c0001fffff00002828000520001fffff000022220004a0001fffff00001555400210001fffff00000cccc00140001fffff000003c3c000c0001fffff0000003fc00030001fffff000000003ff80
  | 6, 13 => 0x1fffff00003c00000700001fffff00003bbb8007f0001fffff000033330006b0001fffff00003333000000001fffff00003300000680001fffff00003030000630001fffff00002aaa8005e0001fffff00002aaa80000
  | 6, 14 => 0x1fffff00003ff30007f0001fffff00003fea8007e0001fffff00003fc00007c0001fffff00003fc0000000001fffff00003f3f0007b0001fffff00003ebe8007f0001fffff00003c3c000730001fffff00003c3c00000
  | 6, 15 => 0x1fffff00003fffc007f0001fffff00003fffc007f0001fffff00003fffc007c0001fffff00003fffc00730001fffff00003fffc006b0001fffff00003fffc005e0001fffff00003fffc00000001fffff00003ffc0007f
  | 7, 0 => 0x1fffff00003fffffc7f0001fffff00003ffffc3ff0001fffff00003ffff337f0001fffff00003fffeaaff0001fffff00003fffd557f0001fffff00003fffcccff0001fffff00003fffc3c7f0001fffff00003fffc03ff
  | 7, 1 => 0xf03fc7f070e387fffccc940ffffffff01f83fffc3c7f0ffe3e0ff01f83fffc3c0cfffffffff0007ffffc03fffffe01fff0007ffffc03830001fffffffffffffc007f0001fffff00003ffffffff0001fffff00003ffffffff
  | 7, 2 => 0x1fffffcdb03fffea87f0001fffff00003fffea87f0001fffffcc067fffe82ff0001fffff00003fffe82ff0e01fffffc1863fffe227ff1c7fffff3249bfffd557ff1c7fe3193249bfffd5521f03ffffff0e387fffcccff
  | 7, 3 => 0xe39fffffcdb66aaaaaade0e39fffffcdb64000000000e39fffff00003fffeaaff0e3801ce6cdb67fffeaade0e3801ce6cdb67fffc00000e3801ce6cdb66aaaaaade0e3801ce6cdb64000000000e380000000003fffeaa80
  | 7, 4 => 0xfc00000000003ffff33000001ffffff1c03ffff307f0001fffff00003ffff307f0001ffffff007bffff037f0001fffff00003ffff037f000000000f007bffff03630e39fffffcdb67fffeaaff0e39fffffcdb67fffc007f
  | 7, 5 => 0xfc1ffffff1c7bfffc007f0fc1ffffff1c7b3333336b0fc1ffffff1c78000000000fc1fffff00003ffff337f0fc0380f8f1c7bffff336b0fc0380f8f1c7bfffc00000fc0380f8f1c7b3333336b0fc0380f8f1c7800000000
  | 7, 6 => 0xf001c1f00fe07c00000000f0000000000003ffffc3800001ffffffe003ffffc07f0001fffff00003ffffc07f0ff9ffffffdf7fffffbbff0ff8380f8f1c7bffffbbeb0ff801ce6cdb67ffffbbde0fc1ffffff1c7bffff337f
  | 7, 7 => 0xf001ffffffe07fffffc3fff001ffffffe07ffffc007ff001ffffffe07fc3c3c3f3f001ffffffe07c00000000f001fffff00003ffffc3fff001c1f00fe07fffffc3f3f001c1f00fe07ffffc0000f001c1f00fe07fc3c3c3f3
  | 7, 8 => 0x1fe000fff83fffffc7c0001fe000fff83fffc00000001fe000fff83fc03fc7c0001fe000fff8000000000000000000cdb03fffffc5c00000000000003fffffc00ffc1fffffffc7ffffff3fffe39fffffffb7fffffebff
  | 7, 9 => 0x1ffffffff83fffffc7f0001ffffffff83fffc007f0001ffffffff83fc03fc7c0001ffffffff80000000000001fffff00003fffffc7f0001fffff00003fffc007f0001fffff00003fc03fc000001fffff0000000000000
  | 7, 10 => 0xf001c1f00fe07ffffffff3f0000000000003ffffff800fc1fffffffffbffffff7f0fc0380f8f1c7bffffff6b0001fffffffffbffffff7f000000000f007bffffff630e39ffffffffe7fffffeff0e3801ce6cdb67fffffede
  | 7, 11 => 0xfffe0000000000cccccc80fffe00000000003c3c3c00fffe000000000003fc0380fffe00000000000003ff80fffe00000000000000007ffffe000000000000000000f001fffffffffffffffffff001fffffffffc00000000
  | 7, 12 => 0xfffe000000000330033000fffe000000000303030300fffe0000000002aaaaaa80fffe0000000002aaa80000fffe0000000002a802a800fffe000000000282828280fffe000000000222222200fffe000000000155555500
  | 7, 13 => 0xfffe0000000003f3f3f380fffe0000000003ebebeb80fffe0000000003c3c3c380fffe0000000003c3c00000fffe0000000003c003c000fffe0000000003bbbbbb80fffe000000000333333300fffe000000000333300000
  | 7, 14 => 0xfffe0000000003ffff3300fffe0000000003fffeaa80fffe0000000003fffc0000fffe0000000003ffc3ff80fffe0000000003ff33ff00fffe0000000003feabfe80fffe0000000003fc03fc00fffe0000000003fc000000
  | 7, 15 => 0xfffe0000000003ffffffa1fffe0000000003ffffff94fffe0000000003ffffff8cfffe0000000003ffffff83fffe0000000003ffffff80fffe0000000003ffffff80fffe0000000003fffffc00fffe0000000003ffffc380
  | 8, 0 => 0xfffe01fff0007fffffff83fffe00000fffffffffff80fffe0000000003fffffffffffe0000000003fffffffffffe0000000003fffffffcfffe0000000003fffffff3fffe0000000003ffffffebfffe0000000003ffffffde
  | 8, 1 => 0xfffe01ce600003ffffffdefffe00000cdb03ffffffdcfffe0000000003ffffffdcfffe01c00cc067ffffffd2fffe000e0c1863ffffffcafffffe3193249bffffffa1ffffc7f070e387ffffff94fffe3e0ff01f83ffffff8c
  | 8, 2 => 0xfffe380f800003ffffffebfffe38000f1c03ffffffe8fffe00000f007bffffffe3fffe0000000003ffffffe3fffe01ce6cdb67ffffffdefffe01ce6cdb67ffffff80fffe01ce6cdb66aaaaaadefffe01ce6cdb6400000000
  | 8, 3 => 0xffffc1f0000003fffffff3ffffc0000fe003fffffff0fffe39cfefdf7ffffffffffffe39cfefdf7c00000000fffe380f8f1c7bffffffebfffe380f8f1c7bffffff80fffe380f8f1c7b3333336bfffe380f8f1c7800000000
  | 8, 4 => 0xfffffe00000003fffffffcfffff9ff8ffc7ffffffffbffffc1fe6ffb7fffffffffffffc1fe6ffb7c00000000ffffc1f00fe07ffffffff3ffffc1f00fe07fffffff80ffffc1f00fe07fc3c3c3f3ffffc1f00fe07c00000000
  | 8, 5 => 0xfffffff00ffffc00000000fffffe0f8ffffbfffffffffffffe0f8ffff800000000ffffffce6fffe7fffffffefffffe000fff83fffffffcfffffe000fff83ffffff80fffffe000fff83fc03fc7cfffffe000fff8000000000
  | 8, 6 => 0xffffffffff1c7800000000fffffffffcdb67fffffffffffffffffcdb6400000000fffffffff00003fffffffffffffffff00003ffffff80fffffffff00003fffc007ffffffffff0000000000000fffffff00fffffffffffff
  | 8, 7 => 0xfffffffffffffc0000007ffffffffffffffc00000000fffffffffffffc00000000ffffffffffff83ffffffffffffffffffff8000000000ffffffffffe07fffffffffffffffffffe07c00000000ffffffffff1c7bffffffff
  | 8, 8 => 0xfffffffffffffea802a85cfffffffffffffe828282d2fffffffffffffe2222224afffffffffffffd55555521fffffffffffffccccccc94fffffffffffffc3c3c3c0cfffffffffffffc03fc0383fffffffffffffc0003ff80
  | 8, 9 => 0xffffffffffffff3333336bffffffffffffff33333300ffffffffffffff3330006bffffffffffffff30033068ffffffffffffff03030363fffffffffffffeaaaaaadefffffffffffffeaaaaaa80fffffffffffffeaaa8005e
  | 8, 10 => 0xfffffffffffffffc00007cfffffffffffffff3f3f3fbffffffffffffffebebebffffffffffffffffc3c3c3f3ffffffffffffffc3c3c380ffffffffffffffc3c00073ffffffffffffffc003c070ffffffffffffffbbbbbbff
  | 8, 11 => 0xfffffffffffffffffeaafffffffffffffffffffc007ffffffffffffffffffc0000ffffffffffffffffc3ffffffffffffffffffff33ff7ffffffffffffffffeabfefefffffffffffffffc03fc7cfffffffffffffffc03fc00
  | 8, 12 => 0xfffffffffffffffffffffcfffffffffffffffffffff3ffffffffffffffffffffebffffffffffffffffffffdeffffffffffffffffffff80fffffffffffffffffffc7fffffffffffffffffffc3ffffffffffffffffffff337f
  | 8, 13 => 0xffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 0, 1 => 0x0
  | 0, 2 => 0xda842549000000007c0000d0d285402800000073000098568508280000006b00004ac62449200000005e0000901081000800000021000042802041000000001400000a042009000000000c0000005280002800000003
  | 0, 3 => 0xdad6a549280000007f0000dad6a549280000007f0000dad6a549280000007f0000dad6a549280000007f0000dad6a549280000007f0000dad6a549280000007f0000dad6a549280000007f0000dad6a549280000007f
  | 0, 4 => 0x32480000000054000003800000dad6a549280000007f0000dad6a549280000007f0000dad6a549280000007f0000dad6a549280000007f0000dad6a549280000007f0000dad6a549280000007f0000dad6a549280000007f
  | 0, 5 => 0x60c290108324980001552160c2000002249000015500501a428020e3840000cc94501a000000a2840000cc8004920a04201f8000003c0c0492000000168000003c003248005280007c000003833248000000005400000380
  | 0, 6 => 0x4492da842fff800003fc7c449200000ab6800003fc007248d0d28fe07c0003c3f3724800000aa0540003c38026c098568f1c780003336b26c000000a14500003330016184ac62cdb640002aade161800000892440002aa80
  | 0, 7 => 0x76da00000ab6d40003ff8076da00000ab6d40003ff8076da00000ab6d40003ff8076da00000ab6d40003ff8076da00000ab6d40003ff8076da00000ab6d40003ff8076da00000ab6d40003ff8076da00000ab6d40003ff80
  | 0, 8 => 0x76dadad6affffc0003ffff76da00000ab6d40003ff8076da00000ab6d40003ff8076da00000ab6d40003ff8076da00000ab6d40003ff8076da00000ab6d40003ff8076da00000ab6d40003ff8076da00000ab6d40003ff80
  | 0, 9 => 0xa144903191001801540121a144003190001801540101992c012950000400fc0080902c43a070410400cc0094902c012050000400cc008009240a0d700900003c000c09240009500000003c000076dadad6affffc0003ffff
  | 0, 10 => 0x8924dbfff5492803fc007f8924017bd0002803fc0003b248d1f285407c03c003f3b248017280007c03c003832b40985f8508780330036b2b40005b800078033003031a284bce64496402a802de1a28014a40006402a80282
  | 0, 11 => 0xbb6c017bd0007c03fc0383bb6c017bd0007c03fc0383bb6c017bd0007c03fc0383bb6c017bd0007c03fc0383bb6c017bd0007c03fc0383bb6c017bd0007c03fc0383bb6c016b50007403fc0382bb6c012950005403fc0380
  | 0, 12 => 0xbb6c017bd0007c03fc0383bb6c017bd0007c03fc0383bb6c017bd0007c03fc0383bb6c017bd0007c03fc0383bb6c017bd0007c03fc0383bb6c017bd0007c03fc0383bb6c017bd0007c03fc0383bb6c017bd0007c03fc0383
  | 0, 13 => 0x3606007003800c0c0c04fffe017bdab6fc03ffff83cdb6017bdab6a803fffc03bb6cdbfff5497c03fc03ffbb6cdbad75495403fc03fcbb6c917bd1007c03fc03a3bb6c017bd0007c03fc0383bb6c017bd0007c03fc0383
  | 0, 14 => 0x9a62409500480143c14000186240110048014141400bb7e077bf003fc0ffc0f87503e060070a3840c0ccc84003606007003800c0c0c04003606007003800c0c0c04003606007003800c0c0c04003606007003800c0c0c04
  | 0, 15 => 0xdb62e0d701f803c3c3c0c0db62c0d501e803c3c3c080db624095016803c3c3c0009242e0d7009003c3c000c04922e04201f803c003c0c0db02a0d601f003838380c0d80280d001c00303030080c300a0c601b002828280c
  | 1, 0 => 0xdb62e0d701f803c3c3c0c0db62e0d701f803c3c3c0c0db62e0d701f803c3c3c0c0db62e0d701f803c3c3c0c0db62e0d701f803c3c3c0c0db62e0d701f803c3c3c0c0db62e0d701f803c3c3c0c0db62e0d701f803c3c3c0c
  | 1, 1 => 0xdb66e8d705f803c3c3c1c0db62e0d701f803c3c3c0c0db62e0d701f803c3c3c0c0db62e0d701f803c3c3c0c0db62e0d701f803c3c3c0c0db62e0d701f803c3c3c0c0db62e0d701f803c3c3c0c0db62e0d701f803c3c3c0c
  | 1, 2 => 0xc00746a030618044444414c007042010208044444400bffe2f7ff01ffc3ffc3f8fb6da2f76a01ffc3fc03f8f7ffe2e0d7abfd43c3fff8c7b6c2e0d7aa9543c3fc38c0db6fedff55fa83c3c3c7f0db6f4dbd556a83c3c3c73
  | 1, 3 => 0x1c384b8c60db04a8a8a89c10384bc664cb24888888de1038438060c30488888894cdb76ead707f807c7c7c1ccdb72e2d703f807c7c7c0cc187242110248054545400d02f052050208444cc4480c007943091208844444421
  | 1, 4 => 0xd02d47a070e104ccccc094802547a0704100cccc0014d01b47a020e384ccc0cc944013468020e380cc00cc14d03943a060e304c8c8c894d00941a000e004c0c0c090d00941a000e004c0c0c090d00941a000e004c0c0c090
  | 1, 5 => 0xd03f47a070e384cccccc94d03f47a070e384cccccc94d03f47a070e384cccccc94d03f47a070e384cccccc94d03f47a070e384cccccc94d03f47a070e384cccccc94d03f45a050e284cccccc90d03f052050a284cccccc80
  | 1, 6 => 0xd03f47a070e384cccccc94d03f47a070e384cccccc94d03f47a070e384cccccc94d03f47a070e384cccccc94d03f47a070e384cccccc94d03f47a070e384cccccc94d03f47a070e384cccccc94d03f47a070e384cccccc94
  | 1, 7 => 0xf6ff47a07af7d4cccfff94a6e547a07a5550cccf3314d4bf47a070f784ccccfc94d03fdff6f5ebacccccccffd03f9d76d5aaacccccccebd03f4fa470eb84cccccc9cd03f47a070e384cccccc94d03f47a070e384cccccc94
  | 1, 8 => 0xddbf6fad70ff84fcfcfc9cddbf6fad70ff84fcfcfc9c44936e8420ff80fc00fc1cdd8969ad00fc04f0f0f098d1bf67a170e784dcdcdc94fb7f47fbf0e3fccffccf976b5346dba0e3f8cf30cf17d93f47a970e384ccfccc94
  | 1, 9 => 0xe0c3b430832499554155214083b40003248154015420f249917283207d43c143a3e0419030832019414141212bc0b05b8304791331132321c0b857870c391111116b21c0b01183041911111121ddbf6fad70ff84fcfcfc9c
  | 1, 10 => 0xe1c7b43193249955555521e1c7b43193249955555521e1c7b43193249955555521e1c7b43193249955555521e1c7b42113249155555520e1c7242112249155555500e145b431932019555541218105b43191000955540021
  | 1, 11 => 0xe1c7b43193249955555521e1c7b43193249955555521e1c7b43193249955555521e1c7b43193249955555521e1c7b43193249955555521e1c7b43193249955555521e1c7b43193249955555521e1c7b43193249955555521
  | 1, 12 => 0xe5d7b43193369955557d21e1c7fef7b76db95555557fe1c76ee7366db15555555ee1c7b4739324b955555523e1c7b43193249955555521e1c7b43193249955555521e1c7b43193249955555521e1c7b43193249955555521
  | 1, 13 => 0x31f8f391e3c71d999999b5edf7be3df33f997d7d7d2dec719a3ce33b196969692dfbefb57bd324fd57fd57a35aabb54a4324e556a956a2e9e7b439d32499557d5521f7dfb4319bb6dd5557ffa1971db43199924d5556aaa1
  | 1, 14 => 0xce070c6e1c38e26666664a0e00084e0c18622222224a0e00084e0c18622222224a0e000008081042222222000800084e0408222220004a040008040c180220022048020000420c006202020242f1fff7b1f3e79dddddddb5
  | 1, 15 => 0x1e0849ce0cd866a2a2a2da138e65c31cc4e6969696d212084bc62cc966828282de120841c20cc066828282d2120841c20cc066828282d21208010008804682828280000041c204402282800052000040800cc00280028050
  | 2, 0 => 0xa5544ab5bcdb1aa956a95d14384b846cdb06a88aa8dc44924a842eff82a803fc5c16184a842cdb46a802aadc04104a842cdb02a802a85c04104a842cdb02a802a85c04100000089202a802a80000004a84244902a800005c
  | 2, 1 => 0x1e184bce2cdb66aaa2aade16184bc62cdb66aa82aade16184bc62cdb66aa82aade16184bc62cdb66aa82aade16184bc62cdb66aa82aade16184b842cdb46aa82aadc12084bc62cc966aa8282de0e104ace2cdb62aa22aa5e
  | 2, 2 => 0x1a284bce6cc966aaaa82de0e204bce6c5962aaaa225e68e24bce666db2aaa9555e18384bce64cb26aaa888de1a284bce644966aaa802de08204bce644922aaa8005e08204bce644922aaa8005e08200108400002aaa80000
  | 2, 3 => 0x1e380108489246aaaaaa801e384bce6cdb66aaaaaade0c304bce6cdb22aaaaa85e1e284bce6cd966aaaaa2de1a284bce6cc966aaaa82de1a284bce6cc966aaaa82de1a284bce6cc966aaaa82de1a284bce6cc966aaaa82de
  | 2, 4 => 0x1e384b8c6cdb46aaaaaadc1e384b8c6cdb46aaaaaadc1e384b8c6cdb46aaaaaadc1e384b8c6cdb46aaaaaadc1e3841ca4cd266aaaaaad21e38094e4c9a66aaaaaaca1e389118c9924eaaaaaaa11e380108489246aaaaaa80
  | 2, 5 => 0x1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384b8c6cdb46aaaaaadc
  | 2, 6 => 0x1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade
  | 2, 7 => 0x1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade
  | 2, 8 => 0x1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade
  | 2, 9 => 0x1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade
  | 2, 10 => 0x1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade
  | 2, 11 => 0x1e384bdeecdb6eaaaaaadf1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade1e384bce6cdb66aaaaaade
  | 2, 12 => 0x9f3c4bfffcdb6eabfeaadf3f784bdfecdb7eabbaabdf1f3c4bcf7cdb66aabeaade7efa4bce6efff6aaabffde5eba4bce6effe6aaabfede3ef84bce6edf76aaabbbde1eba4bce6cdfe6aaaabede1e38dbdeeddb6eaaaaaaff
  | 2, 13 => 0x90000f000300030060de3f4fee7cfbe6eeeeeedede3f47a878f3c6eeeeee94d43f4fa47cfb86ecceecdc1fbe6fcf7cdfe6bebebede1fbe6fcf7cdfe6bebebede0db66e8d7cdf82bc3ebc5cbf7c4bfffcdb7eabfeabdf
  | 2, 14 => 0x224090528f007b03030363224090528f007b03030363224090528f007b03030363224090528f007b03030363224090528f007b03030363224090528f007b03030363224000000a0053030303000000905285002b03000063
  | 2, 15 => 0x724890528fa07f0303c3e3324890528f807f030383e326c090528f147b03033363224098568f087b0303036b224090528f007b03030363224090528f007b03030363224090528f007b03030363224090528f007b03030363
  | 3, 0 => 0x2e40905a8f107b232323632a40985e8f087b2323036b264098568f187b2303236b23c0b0538f047b1313136322769652ff03fb0f0f0f67bb6c917bdf007f03ff03e3b24891728f007f03c303e32b40905b8f007b03330363
  | 3, 1 => 0x480b8040f1c03300330680480b8040f1c0330033068048020000a1403300330000000b804050803300000682e40985e8f187b2323236b2e40985e8f187b2323236b2e40985e8f187b2323236b2e40985e8f187b2323236b
  | 3, 2 => 0x26c0b8568f1c7b3303336b26c0b8568f1c7b3303336b26c0b8568f1c7b3303336b26c0b8568f1c7b3303336b26c0b0528f147b330333632240b8568f087b3303036b0e80b84e0f1c633223326a94acb9245f1c0730cf30e8
  | 3, 3 => 0xf00b85f8d186b3332226b29c0b85f870c3b3331116b591ab85f85aaaf3330cceb2b40b85f85087b3330036b0900b85f85082b3330006b0900b85f85082b3330006b09002009000003333000002ec0b85e8f1c7b3323336b
  | 3, 4 => 0xd80b85f8f1c2b3333306b2f40b85f8f187b3333236b2b40b85f8f087b3333036b2b40b85f8f087b3333036b2b40b85f8f087b3333036b2b40b85f8f087b3333036b2b40b85f8f087b3333036b2b40b05b8f007b33330363
  | 3, 5 => 0x2fc0b05b8f147b333333632fc0b05b8f147b333333632fc0b05b8f147b333333632fc0284f0e1c733333334a2fc062892a5553333333142fc020090a1453333333002fc020090a1453333333002fc0b85f8f1c7b3333336b
  | 3, 6 => 0x2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b80d0f1c53333333682fc0b85f8f1c7b3333336b2fc0b05b8f147b333333632fc0b05b8f147b33333363
  | 3, 7 => 0x2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b
  | 3, 8 => 0x2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b
  | 3, 9 => 0x2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b
  | 3, 10 => 0x2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b
  | 3, 11 => 0x2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b
  | 3, 12 => 0x2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b2fc0b85f8f1c7b3333336b
  | 3, 13 => 0x2fe4b85fdf1c7b333f336b7fdab85f8fbeff3333ffeb6fd2b85f8fbefb3333ff6b3fd8b85f8f9e7f3333bbeb2fd2b85f8f1efb33333f6b2fc0fadfaf5d7b3333337f2fc0ba5faf1d7b3333336f2fc0b85f8f1c7b3333336b
  | 3, 14 => 0x2ff6be5fff1ffb3f3f3f6f2ff6be5fff1ffb3f3f3f6f2ff6bc5fdf1efb3f3f3f6b2fe4be5fff1d7b3f3f336f2fd2be5faf1ffb3f333f6f2ff0ba5fef1f7b3b3b3b6f2fc6bc5f9f1cfb3737376bbfecb97fdf1c7f33ff33eb
  | 3, 15 => 0x324891528f807f838383e32240d0d28fc07b83038373efc7bc7f9f3cfb7777776befc7b4399b34db77777721e3c7b4739f24fb575757632ff6be5fff1ffb3f3f3f6f2ff6be5fff1ffb3f3f3f6f2ff6be5fff1ffb3f3f3f6f
  | 4, 0 => 0x3248d1d28fc07f838383f33248d1d28fc07f838383f33248d1d28fc07f838383f33248d1d28fc07f838383f33248d1d28fc07f838383f3324891528f807f838383e3324891528f807f838383e3324891528f807f838383e3
  | 4, 1 => 0x3e78915acf927fabababe33e784bce6edb77abababde3a68dbdeefc97fabab83ff1e38dbdeeddb6fabaaaaff3658dbd6afdb7fab83abff3658dbd6afdb7fab83abff2650dad6afdb7bab03ab7f1e38dbce6fdb67aaabaafe
  | 4, 2 => 0x3fc8f9df8fdc7fb3b3b3fb3fc8b95f8f9c7fb3b3b3eb2fc0f8df8fdc7bb333b37b3e78dbdeefdb7fabababff3e78dbdeefdb7fabababff3e78dbdeefdb7fabababff3e78dbdeefdb7fabababff3e78dbdeefdb7fabababff
  | 4, 3 => 0x2fd0fadfafdf7bbb33bb7f2fd0fadfafdf7bbb33bb7f2fd0fadfafdf7bbb33bb7f2fd0b85f8f9e7bbb33bb6b2fc0fadfaf5d7bbb33337f1eb8fbce6fdf67baabbafe1eb86bce6edf67baabbade0490fa842fdf03b803b87c
  | 4, 4 => 0x3ff86bcf6edf77bbbbbbde3ff821094a9657bbbbbb802fe0fbdfef5d7bbbbb337f2fe0b95fcf1c7bbbbb336b1f38fbdfeddb6fbbbaaaff1f386bcf6cdb67bbbaaade0920fbdfe5492bbbb8007f2fd0fadfafdf7bbb33bb7f
  | 4, 5 => 0x3ff8fbdfefdf7fbbbbbbff3ff8b95fcf9e7fbbbbbbeb3ff8b95fcf9e7fbbbbbbeb3ff8b95fcf9e7fbbbbbbeb3ff8b95fcf9e7fbbbbbbeb3ff86bcf6edf77bbbbbbde3ff86bcf6edf77bbbbbbde3ff86bcf6edf77bbbbbbde
  | 4, 6 => 0x4001d0800fe003c003c070400100000aa003c003c0000001d080054003c00000703ff8fbdfefdf7fbbbbbbff3ff8fbdfefdf7fbbbbbbff3ff8fbdfefdf7fbbbbbbff3ff8fbdfefdf7fbbbbbbff3ff8fbdfefdf7fbbbbbbff
  | 4, 7 => 0x80010120000003c3c000007249d1d28fe07fc383c3f3724991528fa07fc383c3e36241d0d28fe07bc303c373624190528fa07bc303c3635209d1c20fe067c283c2f24925d0895fe003c03fc0704001d0800fe003c003c070
  | 4, 8 => 0xb24991728f807fc3c383e3a241d1f28f407bc3c30373a24191728f007bc3c303639209d1f28dc06fc3c282f38493d1f28556abc3c03c73b249d1f285407fc3c003f38001d1f285402bc3c000738001d1f285402bc3c00073
  | 4, 9 => 0xf24991728fa07fc3c3c3e3f24991728fa07fc3c3c3e3f24941e20ee077c3c3c3d2f2490b242aa957c3c3c38cf24901200aa057c3c3c380f24901200aa057c3c3c380c001d1f28fe02bc3c3c073b249d1f28fc07fc3c383f3
  | 4, 10 => 0xf249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1a00fe057c3c3c3f0f249d1f28fe07fc3c3c3f3f24991728fa07fc3c3c3e3f24991728fa07fc3c3c3e3f24991728fa07fc3c3c3e3
  | 4, 11 => 0xf249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3
  | 4, 12 => 0xf249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3
  | 4, 13 => 0xf249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3
  | 4, 14 => 0xf249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3
  | 4, 15 => 0xf249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3
  | 5, 0 => 0xf249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3
  | 5, 1 => 0xf24fd5f29fe0ffc7c7c7f3fb6dd1fbdfe07fc3ffc3f3f6dbd1f28ff6ffc3c3fff3f6dbd1f28ff6ffc3c3fff3f249dbf6afe97fc3c3c3fff249d3f2afe17fc3c3c3f7f249d1f28fe07fc3c3c3f3f249d1f28fe07fc3c3c3f3
  | 5, 2 => 0x5e394bce6efb67eaabeade4411da842ffb03e803e87cfe49d9fe8ff87fe3e3e3fbf649d9f68ff87fe3c3e3fbf3cff5f39fe4ffd7d7d7f3f27fd7f2ffe3ffcfcfcff7f26dd7f2ffe17fcfcfc3f7f25bd7f2afe3ffcfc3cff7
  | 5, 3 => 0x8821dbfee5492bebe8007ff659dbf6affb7febc3ebfff659dbf6affb7febc3ebfff659dbf6affb7febc3ebfff659dbf6affb7febc3ebfff659d1f28ff27febc3ebf3f249dbf6afe97febc3c3ff5e39dbce6ffb67eaabeafe
  | 5, 4 => 0xfe79dbfeeffb7febebebfffe79d1facff27febebebf3fe794bee6efb77ebebebdefe7901284ab257ebebeb80fa69dbfeefe97febebc3fffa69d1facfe07febebc3f39e39dbfeeddb6febeaaaff9e394bee6cdb67ebeaaade
  | 5, 5 => 0xf6c9f9f68ffc7ff3c3f3fbf6c9f1f28ff47ff3c3f3f36fc1f8df8ffc7bf333f37b6fc1b85f8fbc7bf333f36b4481f8840ffc03f003f078fe79dbfeeffb7febebebfffe79dbfeeffb7febebebfffe79dbfeeffb7febebebff
  | 5, 6 => 0xffc9f1fb8ff47ff3f3f3f3ffc9b97f8fbc7ff3f3f3ebffc921290ab457f3f3f380fb49f9ff8fe87ff3f3c3fbfb49f1fb8fe07ff3f3c3f3afc1f9ff8f5c7bf3f3337bafc1b97f8f1c7bf3f3336b8901f9ff85482bf3f0007b
  | 5, 7 => 0x1fe84254903fc00007c0001fe84254903fc00007c00012400000003fc000000fff9fbffefff7ffbfbfbffffc9f9ff8ffc7ff3f3f3fbffc9f9ff8ffc7ff3f3f3fbffc9f9ff8ffc7ff3f3f3fbffc9f9ff8ffc7ff3f3f3fb
  | 5, 8 => 0x44936e842eff83fc03fc5c449324528ab6abfc03fc03449324000ab683fc03fc00449324000ab683fc03fc004001fe842fe903fc03c07c0481fe842f5d03fc03307c0411fe842ddb03fc02a87c3249fe84254957fc0003fc
  | 5, 9 => 0x4493fe842fff83fc03fc7c4493f4800ff683fc03fc704493fe842fff83fc03fc7c4493bc040fbe83fc03fc6844936e842eff83fc03fc5c44936e842eff83fc03fc5c44936e842eff83fc03fc5c44936e842eff83fc03fc5c
  | 5, 10 => 0x4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c
  | 5, 11 => 0x4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c
  | 5, 12 => 0x4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c
  | 5, 13 => 0x4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c
  | 5, 14 => 0x4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c
  | 5, 15 => 0x4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c
  | 6, 0 => 0x76dbfe842fffd7fc03fffc76db24000ab6d7fc03ff804493fed6afffabfc03fc7f4493fe94afff8bfc03fc7d4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c4493fe842fff83fc03fc7c
  | 6, 1 => 0x4693fec62fffe3fe03fe7ee5d7feb5bfff9bfd57fd7de5d7b4319bb69bfd57fd21c597feb5bfff8bfd57fc7dd4bfffa47fff87fccffcfcd4bf67a07af787fccffc944db7fe8d7fff83fc3ffc7c4db72e0d7abf83fc3ffc0c
  | 6, 2 => 0x4cb3ffce6fffa3feabfc7e4cb3ff8c6fff83feabfc7c1e39ffce6ddb67feaaaafe1e396fce6cdb67feaaaade0821ffce654923fea8007e569bffc62fffe7fe83fefe569bff842fffc7fe83fefc4e93fece2fffe3fe23fe7e
  | 6, 3 => 0x5ebbffce6fffe7feabfefe5ebbffce6fffe7feabfefe5ebbff8c6fffc7feabfefc5ebb6fce6effe7feabfede5ebb6fce6effe7feabfede5ebb6fce6effe7feabfede5ebb6fce6effe7feabfede5ebb25084ab6c7feabfe80
  | 6, 4 => 0x66d3fed6affffbff03ff7f66d3fe842fffd3ff03ff7c66d3fed6affffbff03ff7f66d3b4528fb6fbff03ff634493fed6afffabff03fc7f0001fed6a5492bff00007f5ebbffce6fffe7feabfefe5ebbffce6fffe7feabfefe
  | 6, 5 => 0x4d93fedfafffabff33fc7f4d93fe8d2fff83ff33fc7c2fc1fedfaf5d7bff33337f2fc1bc5f8f1c7bff33336b0901fedfa5492bff30007f66d3fed6affffbff03ff7f66d3fed6affffbff03ff7f66d3fed6affffbff03ff7f
  | 6, 6 => 0x6fd3fedfaffffbff33ff7f6fd3fe8d2fffd3ff33ff7c6fd3fedfaffffbff33ff7f6fd3bc5f8fbefbff33ff6b6fd3bc5f8fbefbff33ff6b6fd3bc5f8fbefbff33ff6b6fd3bc5f8fbefbff33ff6b6fd324090ab6d3ff33ff00
  | 6, 7 => 0x7ffbffdfefffffffbbffff7ffbbd5fcfbeffffbbffeb7ffb6fcf6efff7ffbbffde76dbffd6afffffff83ffff76dbffd6afffffff83ffff6fd3fedfaffffbff33ff7f6fd3fedfaffffbff33ff7f6fd3fedfaffffbff33ff7f
  | 6, 8 => 0xf6dbf5f28ff6ffffc3fff3f6db25200ab6d7ffc3ff80c493fff6afffabffc3fc7fc493ffa42fff83ffc3fc7cf249fff6afe97fffc3c3fff249ffa42fe957ffc3c3fcf249f5f28fe07fffc3c3f38001fff6a5492bffc0007f
  | 6, 9 => 0xf6dbfff6afffffffc3fffff6dbfff6afffffffc3fffff6dbfff6afffffffc3fffff6dbffa42fffd7ffc3fffcf6dbfff6afffffffc3fffff6dbf5f28ff6ffffc3fff3f6dbf5f28ff6ffffc3fff3f6dbf5f28ff6ffffc3fff3
  | 6, 10 => 0x8925bd7fd5082bfffc006b89256fef744923fffc005e89252529500003fffc000089252529500003fffc000089252529500003fffc0000ffdbffffaffffffff3fffffefbfffeefffffffebfffff6dbfff6afffffffc3ffff
  | 6, 11 => 0x8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925ffad754903fffc007c8925fffff5492bfffc007f8925f5fbd5402bfffc00738925fffff5492bfffc007f
  | 6, 12 => 0x8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f
  | 6, 13 => 0x8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f
  | 6, 14 => 0x8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f
  | 6, 15 => 0x8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f
  | 7, 0 => 0x8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f
  | 7, 1 => 0xd93f67a970e387fffccc948db7fffff55fabfffc3c7f8db72f2d701f83fffc3c0cbb6dfffff5497ffffc03ffbb6d257bd0007ffffc03838925fffff5492bfffc007f8925fffff5492bfffc007f8925fffff5492bfffc007f
  | 7, 2 => 0x8d35fffffddb2bfffea87f8d35fffffddb2bfffea87f9b2dfffffdc96ffffe82ff9b2dfffffdc96ffffe82ff8f25fffffd596bfffe227fe9e7fffff76dbbfffd557fe9e7b539d3249bfffd5521d93ffffff5ebaffffcccff
  | 7, 3 => 0x9f3dfffffddb6ffffeaaff9f3dfffffddb6ffffeaaff9f3dfffffddb6ffffeaaff9f3d6fef7cdb67fffeaade9f3d6fef7cdb67fffeaade9f3d6fef7cdb67fffeaade9f3d6fef7cdb67fffeaade9f3d2529589247fffeaa80
  | 7, 4 => 0xafe525295a1453ffff33008da5ffffff5d2bffff307f8da5ffffff5d2bffff307fab65ffffff497bffff037fab65ffffff497bffff037fab65b57bdf007bffff03639f3dfffffddb6ffffeaaff9f3dfffffddb6ffffeaaff
  | 7, 5 => 0xafe5ffffff5d7bffff337fafe5ffffff5d7bffff337fafe5ffffff5d7bffff337fafe5ffffff5d7bffff337fafe5bd7fdf1c7bffff336bafe5bd7fdf1c7bffff336bafe5bd7fdf1c7bffff336bafe5bd7fdf1c7bffff336b
  | 7, 6 => 0xfb6df5fbdfe07fffffc3f3fb6d25295aa057ffffc380c925ffffffe92bffffc07fc925ffffffe92bffffc07fbffdffffffdf7fffffbbffbffdbd7fdf9e7fffffbbebbffd6fef7edf77ffffbbdeafe5ffffff5d7bffff337f
  | 7, 7 => 0xfb6dffffffe97fffffc3fffb6dffffffe97fffffc3fffb6dffffffe97fffffc3fffb6dffffffe97fffffc3fffb6dffffffe97fffffc3fffb6df5fbdfe07fffffc3f3fb6df5fbdfe07fffffc3f3fb6df5fbdfe07fffffc3f3
  | 7, 8 => 0xcdb7ffad7fff83fffffc7ccdb7ffad7fff83fffffc7ccdb7ffad7fff83fffffc7ccdb7ffad7fff83fffffc7ccdb76fad7eff83fffffc5ccdb725295ab683fffffc00ffedfffffffd7ffffff3ffff7dfffffffb7fffffebff
  | 7, 9 => 0xcdb7ffffffffabfffffc7fcdb7ffffffffabfffffc7fcdb7ffffffffabfffffc7fcdb7ffffffffabfffffc7fcdb7ffffffffabfffffc7fcdb7ffffffffabfffffc7fcdb7ffffffffabfffffc7fcdb7ffffffffabfffffc7f
  | 7, 10 => 0xfffff5fbdff6fffffffff3ffff25295ab6d7ffffff80eff7fffffffffbffffff7feff7bd7fdfbefbffffff6beff7fffffffffbffffff7feff7b57bdfb6fbffffff63dfbfffffffffeffffffeffdfbf6fef7effe7fffffede
  | 7, 11 => 0xffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffffffffffffffffffffffffffffffffffffffffffff
  | 7, 12 => 0xffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80
  | 7, 13 => 0xffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80
  | 7, 14 => 0xffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80
  | 7, 15 => 0xffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80
  | 8, 0 => 0xffff257bdab6ffffffff83ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80ffff25295ab6d7ffffff80
  | 8, 1 => 0xffff6fef7efff7ffffffdeffff6fad7effd7ffffffdcffff6fad7effd7ffffffdcffff65eb5ef6f7ffffffd2ffff2d6f5ebef7ffffffcaffffb539dbb6dfffffffa1ffff67a97af7d7ffffff94ffff2f2d7abfd7ffffff8c
  | 8, 2 => 0xffffbd7fdfbeffffffffebffffbd2d5fbed7ffffffe8ffffb57bdfb6ffffffffe3ffffb57bdfb6ffffffffe3ffff6fef7efff7ffffffdeffff6fef7efff7ffffffdeffff6fef7efff7ffffffdeffff6fef7efff7ffffffde
  | 8, 3 => 0xfffff5fbdff6fffffffff3fffff5a95ff6d7fffffff0ffffffffffffffffffffffffffffffffffffffffffffffffbd7fdfbeffffffffebffffbd7fdfbeffffffffebffffbd7fdfbeffffffffebffffbd7fdfbeffffffffeb
  | 8, 4 => 0xffffffad7fffd7fffffffcfffffdffdffefffffffffbfffffffffffffffffffffffffffffffffffffffffffffffff5fbdff6fffffffff3fffff5fbdff6fffffffff3fffff5fbdff6fffffffff3fffff5fbdff6fffffffff3
  | 8, 5 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef7ffff7fffffffeffffffad7fffd7fffffffcffffffad7fffd7fffffffcffffffad7fffd7fffffffcffffffad7fffd7fffffffc
  | 8, 6 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 8, 7 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 8, 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 8, 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 8, 10 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 8, 11 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 8, 12 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 8, 13 => 0xffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 88 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 88 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1129 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_1128 : ∀ i, 1128 ≤ i → i < 1129 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 1 1128 = true)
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
private theorem wjoin_1104_1129 : ∀ i, 1104 ≤ i → i < 1129 → wireDOK i = true := range_split wcheck_1104 wcheck_1128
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
private theorem wjoin_1056_1129 : ∀ i, 1056 ≤ i → i < 1129 → wireDOK i = true := range_split wjoin_1056_1104 wjoin_1104_1129
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_768_960 : ∀ i, 768 ≤ i → i < 960 → wireDOK i = true := range_split wjoin_768_864 wjoin_864_960
private theorem wjoin_960_1129 : ∀ i, 960 ≤ i → i < 1129 → wireDOK i = true := range_split wjoin_960_1056 wjoin_1056_1129
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_768_1129 : ∀ i, 768 ≤ i → i < 1129 → wireDOK i = true := range_split wjoin_768_960 wjoin_960_1129
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_1129 : ∀ i, 0 ≤ i → i < 1129 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_1129
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1129 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_1129 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1129 then wireAt i else 0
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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 1 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := z4_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c0 : span (Z 5) 18 0 = true := by decide +kernel
private theorem z5_b0 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := span_ok z5_c0
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := z5_b0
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
private theorem z6_c13 : span (Z 6) 32 416 = true := by decide +kernel
private theorem z6_b13 : ∀ i, 416 ≤ i → i < 448 → Z 6 i = true := span_ok z6_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c14 : span (Z 6) 32 448 = true := by decide +kernel
private theorem z6_b14 : ∀ i, 448 ≤ i → i < 480 → Z 6 i = true := span_ok z6_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c15 : span (Z 6) 32 480 = true := by decide +kernel
private theorem z6_b15 : ∀ i, 480 ≤ i → i < 512 → Z 6 i = true := span_ok z6_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c16 : span (Z 6) 32 512 = true := by decide +kernel
private theorem z6_b16 : ∀ i, 512 ≤ i → i < 544 → Z 6 i = true := span_ok z6_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c17 : span (Z 6) 32 544 = true := by decide +kernel
private theorem z6_b17 : ∀ i, 544 ≤ i → i < 576 → Z 6 i = true := span_ok z6_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c18 : span (Z 6) 4 576 = true := by decide +kernel
private theorem z6_b18 : ∀ i, 576 ≤ i → i < 580 → Z 6 i = true := span_ok z6_c18
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := range_split z6_b8 z6_b9
private theorem z6_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 6 i = true := range_split z6_b10 z6_b11
private theorem z6_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 6 i = true := range_split z6_b12 z6_b13
private theorem z6_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 6 i = true := range_split z6_b14 z6_b15
private theorem z6_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 6 i = true := range_split z6_b16 z6_b17
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 580 → Z 6 i = true := range_split z6_m0_8 z6_b18
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 580 → Z 6 i = true := range_split z6_m3_0 z6_m1_4
private theorem z6 : ∀ i, 0 ≤ i → i < 580 → Z 6 i = true := z6_m4_0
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
private theorem z7_c96 : span (Z 7) 32 3072 = true := by decide +kernel
private theorem z7_b96 : ∀ i, 3072 ≤ i → i < 3104 → Z 7 i = true := span_ok z7_c96
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c97 : span (Z 7) 32 3104 = true := by decide +kernel
private theorem z7_b97 : ∀ i, 3104 ≤ i → i < 3136 → Z 7 i = true := span_ok z7_c97
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c98 : span (Z 7) 32 3136 = true := by decide +kernel
private theorem z7_b98 : ∀ i, 3136 ≤ i → i < 3168 → Z 7 i = true := span_ok z7_c98
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c99 : span (Z 7) 32 3168 = true := by decide +kernel
private theorem z7_b99 : ∀ i, 3168 ≤ i → i < 3200 → Z 7 i = true := span_ok z7_c99
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c100 : span (Z 7) 32 3200 = true := by decide +kernel
private theorem z7_b100 : ∀ i, 3200 ≤ i → i < 3232 → Z 7 i = true := span_ok z7_c100
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c101 : span (Z 7) 32 3232 = true := by decide +kernel
private theorem z7_b101 : ∀ i, 3232 ≤ i → i < 3264 → Z 7 i = true := span_ok z7_c101
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c102 : span (Z 7) 32 3264 = true := by decide +kernel
private theorem z7_b102 : ∀ i, 3264 ≤ i → i < 3296 → Z 7 i = true := span_ok z7_c102
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c103 : span (Z 7) 32 3296 = true := by decide +kernel
private theorem z7_b103 : ∀ i, 3296 ≤ i → i < 3328 → Z 7 i = true := span_ok z7_c103
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c104 : span (Z 7) 32 3328 = true := by decide +kernel
private theorem z7_b104 : ∀ i, 3328 ≤ i → i < 3360 → Z 7 i = true := span_ok z7_c104
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c105 : span (Z 7) 32 3360 = true := by decide +kernel
private theorem z7_b105 : ∀ i, 3360 ≤ i → i < 3392 → Z 7 i = true := span_ok z7_c105
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c106 : span (Z 7) 7 3392 = true := by decide +kernel
private theorem z7_b106 : ∀ i, 3392 ≤ i → i < 3399 → Z 7 i = true := span_ok z7_c106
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
private theorem z7_m0_48 : ∀ i, 3072 ≤ i → i < 3136 → Z 7 i = true := range_split z7_b96 z7_b97
private theorem z7_m0_49 : ∀ i, 3136 ≤ i → i < 3200 → Z 7 i = true := range_split z7_b98 z7_b99
private theorem z7_m0_50 : ∀ i, 3200 ≤ i → i < 3264 → Z 7 i = true := range_split z7_b100 z7_b101
private theorem z7_m0_51 : ∀ i, 3264 ≤ i → i < 3328 → Z 7 i = true := range_split z7_b102 z7_b103
private theorem z7_m0_52 : ∀ i, 3328 ≤ i → i < 3392 → Z 7 i = true := range_split z7_b104 z7_b105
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
private theorem z7_m1_24 : ∀ i, 3072 ≤ i → i < 3200 → Z 7 i = true := range_split z7_m0_48 z7_m0_49
private theorem z7_m1_25 : ∀ i, 3200 ≤ i → i < 3328 → Z 7 i = true := range_split z7_m0_50 z7_m0_51
private theorem z7_m1_26 : ∀ i, 3328 ≤ i → i < 3399 → Z 7 i = true := range_split z7_m0_52 z7_b106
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
private theorem z7_m2_12 : ∀ i, 3072 ≤ i → i < 3328 → Z 7 i = true := range_split z7_m1_24 z7_m1_25
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 7 i = true := range_split z7_m2_4 z7_m2_5
private theorem z7_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m2_6 z7_m2_7
private theorem z7_m3_4 : ∀ i, 2048 ≤ i → i < 2560 → Z 7 i = true := range_split z7_m2_8 z7_m2_9
private theorem z7_m3_5 : ∀ i, 2560 ≤ i → i < 3072 → Z 7 i = true := range_split z7_m2_10 z7_m2_11
private theorem z7_m3_6 : ∀ i, 3072 ≤ i → i < 3399 → Z 7 i = true := range_split z7_m2_12 z7_m1_26
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m3_2 z7_m3_3
private theorem z7_m4_2 : ∀ i, 2048 ≤ i → i < 3072 → Z 7 i = true := range_split z7_m3_4 z7_m3_5
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m4_0 z7_m4_1
private theorem z7_m5_1 : ∀ i, 2048 ≤ i → i < 3399 → Z 7 i = true := range_split z7_m4_2 z7_m3_6
private theorem z7_m6_0 : ∀ i, 0 ≤ i → i < 3399 → Z 7 i = true := range_split z7_m5_0 z7_m5_1
private theorem z7 : ∀ i, 0 ≤ i → i < 3399 → Z 7 i = true := z7_m6_0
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
private theorem z8_c51 : span (Z 8) 23 1632 = true := by decide +kernel
private theorem z8_b51 : ∀ i, 1632 ≤ i → i < 1655 → Z 8 i = true := span_ok z8_c51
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
private theorem z8_m0_25 : ∀ i, 1600 ≤ i → i < 1655 → Z 8 i = true := range_split z8_b50 z8_b51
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
private theorem z8_m1_12 : ∀ i, 1536 ≤ i → i < 1655 → Z 8 i = true := range_split z8_m0_24 z8_m0_25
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
private theorem z8_m4_1 : ∀ i, 1024 ≤ i → i < 1655 → Z 8 i = true := range_split z8_m3_2 z8_m1_12
private theorem z8_m5_0 : ∀ i, 0 ≤ i → i < 1655 → Z 8 i = true := range_split z8_m4_0 z8_m4_1
private theorem z8 : ∀ i, 0 ≤ i → i < 1655 → Z 8 i = true := z8_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c0 : span (Z 9) 32 0 = true := by decide +kernel
private theorem z9_b0 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := span_ok z9_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c1 : span (Z 9) 32 32 = true := by decide +kernel
private theorem z9_b1 : ∀ i, 32 ≤ i → i < 64 → Z 9 i = true := span_ok z9_c1
private theorem z9_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 9 i = true := range_split z9_b0 z9_b1
private theorem z9 : ∀ i, 0 ≤ i → i < 64 → Z 9 i = true := z9_m0_0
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364458288869062476559321504153600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (340282364458288869062476559321504153600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364458288869062476559321504153600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 7 → Bool => (340282364458288869062476559321504153600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_full

end PEqualNP.Outside.V_meta_111017__k11_aux

theorem PEqualNP.Outside.V_meta_111017__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364458288869062476559321504153600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364458288869062476559321504153600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111017__k11_aux.upper, PEqualNP.Outside.V_meta_111017__k11_aux.lower⟩
