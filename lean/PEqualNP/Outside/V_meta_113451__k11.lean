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

namespace PEqualNP.Outside.V_meta_113451__k11_aux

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
def goal_63 : Nat := 0xfff0fff0ffc00000ece0000000000000fff0fff0ffc00000ece0000000000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (49, 53), (50, 54), (50, 58), (51, 55), (51, 59), (52, 53), (52, 54), (52, 116), (56, 58), (56, 120), (57, 59), (57, 61), (57, 121), (60, 61), (60, 62), (60, 124), (68, 100), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 88), (81, 89), (82, 86), (82, 90), (83, 87), (83, 91), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (96, 100), (96, 104), (97, 101), (97, 105), (98, 102), (98, 106), (99, 103), (99, 107), (112, 116), (112, 120), (113, 117), (113, 121), (114, 118), (114, 122), (115, 119), (115, 123)]
def r1sG : List Nat := [21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 29, 29, 30, 30, 31, 31, 36, 37, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 49, 50, 50, 51, 51, 52, 52, 52, 56, 56, 57, 57, 57, 60, 60, 60, 68, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 82, 83, 83, 84, 84, 84, 85, 85, 85, 96, 96, 97, 97, 98, 98, 99, 99, 112, 112, 113, 113, 114, 114, 115, 115]
def r2sG : List Nat := [53, 54, 86, 55, 87, 88, 89, 58, 90, 59, 91, 92, 61, 93, 62, 94, 63, 95, 100, 53, 101, 54, 102, 55, 103, 104, 105, 58, 106, 59, 107, 108, 61, 109, 62, 110, 63, 111, 53, 54, 58, 55, 59, 53, 54, 116, 58, 120, 59, 61, 121, 61, 62, 124, 100, 101, 86, 102, 87, 103, 88, 104, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 88, 89, 86, 90, 87, 91, 86, 92, 116, 87, 93, 117, 100, 104, 101, 105, 102, 106, 103, 107, 116, 120, 117, 121, 118, 122, 119, 123]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [52016874797672, 52171929826660, 62806738482490, 93592642541654, 34288056161845, 126702967871592, 66310523737700, 87119908989016, 86995354608728, 126939187983669, 126689613460840, 34288056161850, 51879433549109, 93716709988452, 87356772472890, 52042642314852, 66216520934453, 34331106235962, 34424958237270, 126703470404662, 93953369716022, 87119642506600, 34424954905686, 126647132513384, 86995088455000, 126702548694632, 93661362280534, 51936076519477, 34425176341078, 93661682886709, 126784571455080, 63039170172469, 63012260559448, 93660877698660, 126577940970038, 63012257227864, 86995575780694]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 10
  | 6 => 327
  | 7 => 3070
  | 8 => 1648
  | 9 => 63
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf5b4f6b8f4e55dd4da817ac3d176af14d1453275a4c06dd297e77b094c7dc93b37622f7922059113
  | 6, 0 => 0x3873bd773709f591357570ab356f090934ed293f340967eb3328bdf331f75c64301ce5592fd853f62d4897972c7ff1122b2f4a062a3e2c9a29e7c0a8299164aa25b86e4d250f3c4723ee1268233aece42299d545216596b32156b2502063c5371fee90631fe2333f1d9f0c3a1d2ef6f91bfbbf911bf578a71b042c461a8eeb151a8e3c57192c1a1e17934b03178ad40c17632a1214c1b35114a4b910141a76b91377de78125438bb11dadbc111d31caa11b4d96c11567f8810f058a510278d02101b4cb50eca762c0d2085ff0cb75bcc0bb8bbe20b83193b0b586ac30b0fd976091bcd2e06d1d43904ff7b88046393660391772f02b2d3130100860c0097b801
  | 6, 1 => 0x69311fba68f9f927671036e5669175c165ed13a465a3e84263d8da9363b6ab2c63a451216354dbf6632b212e6270fdcd61328ec0602e251c5f4af87c5eea42475da2d7475c0e849b5c0a89675ae147445a7abcb059959e00596d0dda5911c80857a7eaf6561105c455eddbc8551b163754e9a5ed549f315b546fd68c53575de6535496d851cbe088512002f950487ee74e9ae4724df7a3384d4cded54d08d8c14ccce9454b7d2ec24b2f35744a6a94454a106af448d4bb45485c4296478f580b4694b083451925f3448c4be0427eba354029a5f33f9df8643e77e15b3e35c2573e2668ed3ddff9da3d7cf22c3d52b1143c85e7823b03650238b4ca5138b0b952
  | 6, 2 => 0x965bd96094554ff193abb21193a022a1934e843191d5b26490b1b62490541e16905018298fbb4cf98e31937f8c1d43228be83b008b5431668b32cca28b1c7039891ef90586854f0a8616ee6f844d825f83250bba81c0930481a50cff8189799880ce1f59804e796e7ffebda77f57316c7f0860a37ea15c127e75ec267d8d96227d72ae877d1f18007cd016e17b63f6a67a4cec1c79461ab9792a3502789cef9d780a6d1d777541bc7770edc676c8a03a762b993173ff5c6b7216107871c8172a7117166770ff5c2e705a08467030d44e6fa04a866f50f9116f4ff85d6ed731676e7572d86e1c9e6b6d77b2986b7707866b26b0796ae878d06ac240326a94629a
  | 6, 3 => 0xcf95adccce72ff17cdd7e35dcdbb3f48cc52af2fcc156d32cb0632caca84ef7bc99ea47bc91bacd1c8078436c7c8f651c6378290c57cdf6cc36444fdc24d47a7c14acab7c08feeeabef4b4a6be4d286bbe456954be0bb4cfbd813890bce7dc06bcdd1bddbc3ee2dcb91ddcfdb9026efbb8c5b706b67371b3b601a953b4a7353ab49df700b3ae6f18b3480c44b2ffec72b1b551efb18e9e29b08dcb5bb07a999cb04a3e89af4fff45aca22727a91f1ab5a8f79857a7f17e88a77f7954a71c5483a636d692a5f01322a3edd45da34ea21ea292bbf3a24e31d0a1d21defa0671370a02461119e7bcdac9e444e2a9d2c0b489d1ff23f9aa72b2b98d2ddd098397445
  | 6, 4 => 0xfcaf5a33fab865b8fa878646f9f40b40f83fc908f7e6445df7ab46fbf660ac78f5586e7af53198b4f42f79eaf406bc3df3ee3cd5f3d35c3bf3223bc4f2cafd64f24d2bc1f13c561bf10b079bf0dd1de0f0ca485cef9179f5ef476821ee28d19bee1cc9abec6c3847eae86fa3ea63c9e4e9e98cb6e9d6f9f7e900d9ece8d15760e88c3791e84399e6e805881de75e32e3e687a449e5c84abbe59af4fbe4e60a21e4c2a3eee46292d1e3de27fde3af21a2e21afe0ee14a001fe130ec17dc742dc1dc674abfdb36d8b6d89d5404d715c319d69c3fe0d641c7cdd62bbfafd55b6750d441e03fd42b2dd4d39e6323d2cdf627d1eea083d1828903d1179825d066a59c
  | 6, 5 => 0xffc1b490ff421c30fefb2546fe3ab316fdb38c8dfd5b3405fd0bc3f4
  | 7, 0 => 0x5b8066d05ab637105960b0d0578500405728c620570852b055a4b7f0552e194053b798d0537312304bdfd1504b7dec204b5802004ad087704a041db0495f83504882d2304874d1604786ca0047669ac0444204d03e948e503df6e1503daf54203c7a2e0038cdfa003854c200347167c0345beee0329b1d70315f3bc030b4fd002fe4b1902f9324602f7377802cb752402c629f902be73af02bb1c5402a291e1028489dd02604f59025a328e020893e40202c0f701e7ad3b01cb593901c572d901c0640c01b31e9a018593df017081d1014d7aff013987af0135af2900ff6a6100b8267400b818cf009d35e3007f0ee8006e4bdd0055c0b70030941f00096b2d
  | 7, 1 => 0x9ea444c09c6766a09af6d8b09a037120994b69b09828cb609722d86095a2cee090ce54f090021a508fb920e08ef1e6508e98f7308e89f2108de687b08d626e408c1aa7108af3dee08a5546b08a1ff40089f21c4089849d9089396c7089264a208832dc1086f4b7d086e68e5084c3d82081ef71d080fb5d3080b0f2407cc57430794070c07591a4107472c9507403c54073d08cc0738fd2a07377a7107376ef60730a5d6072ee8fc0728cd0807240cb2071f9a51070d672c06ee15fe06ec302b06e424a806a6b01406a4df780697c5c5065eaae40633ab590614a90b0603ddaa0602794505fc921205f794f505f5a1d105ec3ba605d626f205d0aab705c535cb
  | 7, 2 => 0xfd0cc8f0fbad5680fa51d2e0f9e8f250f90ffcf0f8d71550f5fb63d0f3190460eecac370ed6c6d80ecfae110ebad8990e96d2000e94ce6f0e70bfd80e4082910e37e87e0e2a49010e221edd0e192bb40e16c2770e11e1420e03ac910deebaaa0deda0750de5ab290dd2244f0dc2852e0d9d82320d8ea1e60d5cfd630d5a43f70d09300f0cf85acf0ce3791f0caea1670ca6a9960c8a163b0c777b500c6fefce0c44f7170c3c95860c22e9a40c1b8a020be1c84c0bd946370bc199b40bb63a640b6efa0e0b65bb180b603f200b50f6b20b255d750b1483850b0c5ddb0ab9c4a80ab12c940a8378680a73e2d70a6b9fe10a23faae0a15a49d0a03c47109f0246d
  | 7, 3 => 0x14e4aed314c0331e14a3a7481497ec0d146a9338144cb6dc143ecd21143ec0de1433e602142a418714117c4f1400097f13ea1e6813e70bce13e5cbe613d5df0313d04df113c2d8ae13b2bbc31378f22f1372a750136b7dcd136a5bf013545496134f687d1313b6fa130d48c812fc14f612e94b7f12d539ee12a1cc3f128b4591126f75b4126acb291265cc8a1264842d1243381211fe43f411de5ab011cb7bae11c91c7711c064ba119ab1631193bac7116cfd2f1140ab0e113a496c112d081a111aecc81106143310e1b19510c3959e109b21d01097609610496748103c816910276d1e101f45e010035d99100311250ff7b4eb0ff0891f0fec4f6d0fe31d77
  | 7, 4 => 0x192e6df81927b5a0190ea1621907bce618f1a19c18d1730418bd8cdf18b8a95f18b74d5c18b098c718ab0b2918994aee1897266318889ba31870baa4185599b9183eb2f91821f8bb182122b417ffd54117b6396217a7071917934b03178b042a1786d881175c8c98173997ef172b972517223fc7171ffa03170fbe3d16f9d56916e043e216c75e6a16ab287d16a86c8c16664625165ec1ec165466ea1653524f16534efa1637e172161125d115ee41cb15db1f9d15b52dbb15b3953615af32bc15a4be27159bef771598fbd51591c21015879b20157f2c08155c16d2151e2b79151ae874151ace91151925d815117c89150f5e42150c02491508c01f14f9e406
  | 7, 5 => 0x1e1e20961dfd338b1deb5c111de579cc1de4d0af1dd241471db0729f1d9c0e9f1d8286561d6f8d5e1d66be341d4c5ab91d323bfc1d11c28b1d078e3b1d00c15c1cff88391cfee3f11ceac6a41ccaaeb81caa9c0f1c6a81671c529c3b1c4430c71c3e39211c01c0361bedc7941bd6ab461bbcf3b81bb712981bb4496e1b9f04db1b9b14701b9880d61b8014351b5f39e51b3a45c11b2404121b2193ae1b18bb1d1b0afef61ad680151acb5ccb1ac8db821abd05a81a8eeb151a8589ee1a747aae1a3b62d41a260b481a1cb7c31a077e5719eae05b19e9c2a219c7777f19b3cd86198c99e9197a5e28196d4f0b196880251959af02194c50d31937e03519308867
  | 7, 6 => 0x23e9c6b223ce120623c49af923c3d9c323bb128223b85c6423b4dfdb23a6728323250b2b22e896e622d4fd0a22d177f022cd91bf22c74da722b174d2229658b2226194e3225c19d122447c85223b153d22087f4c21eb35ac21ce240821ad729a2194fd3a217e4b5b216fd33a215b9fa22135fa33212ef3fe212e124b212c9b4521199bc120f6691320d2168420c3c0ae20c2951320a3aef4209f873f2044d94d2031d9c91fed65941fe53ea01fc63bf11fab03101f7d02df1f7a443d1f784f4d1f77fa901f1ca52e1eef09551edf23141ec5be421e7cd67f1e5889591e5732431e563e891e5287571e50845e1e4a22bc1e35a7001e33e2e51e2d10821e26a3cb
  | 7, 7 => 0x283f7f85282972c628244dd02822672727fe83f427f9373627f3b4bf27c048ca27b4d3ac27a5849f279fd452278b5d3c2781cae927620728275c3a29274bd0e627275b9b271757a7270a85e726f7866326f5533d26df34ba26dc104226dc034226b4adaf26b08e992684b8252668e592264bdcbd25fac16925f75e0525ed559225e977ba25ded6e725ccbd2425c726ac25bbff84259dd23f2599367f2575ec372572eeb12561db34254aeb7b254957d72546282f2537d068250e5b0125030ba424fbecaa24f7147924e5f34624e5842924e527a024c061b324a15c02246fa5ae244ee95b244a8f36241f978d241edc832407cadd2405f58d23ee635423ec919d
  | 7, 8 => 0x2d68eae32d5a540c2d4c4cf92d41b3192d29e2182d127dbf2d0d44ea2cdeda8e2cb4c4a12ca35b662c9d7c0a2c1bd43f2c08ec0a2bf718962be66aad2bc1bff92bba6a7b2bae65a82b5d535a2b43bbfd2b3d326c2b3ce9d22b30ee852af322382aed5e5d2abe3eca2abdbd742ab857782ab752252a92c32b2a88730b2a8157782a7575152a6cb3e12a56954a2a2d9ba32a26725a2a10b50a29f24f4f29c3a2a029b5e7d029afdea129a76554299dd9b42996a1b4299164aa29869f462984555a2974b191296d87fd296bcb1a29400718293466ad292d132029169e4d290a0f1228f0f19a28cbe61628c422be28b10ead28af6292288f77c428864bc92848025b
  | 7, 9 => 0x3264eca43254a4f0322a977e31e940ee31dfcf3f31d4290331a1dd33319c0d3c3150b0993111476e310d84db3104e76e30fc6aed30f1b58130efa0de30ebb04830caebd230c1228a30ae8e7630aa959f30a1d866309efa37306afc653068291430505e12303db01c3033e990300ac9283008fd9f2ffa16062feac5ba2fb1d06a2f9a34832f99e7a72f9783222f80514f2f7ccec72f74e47f2f73cb732f5f484c2f0d23dc2ef5c68c2ee28fab2eddfd582ed241a32ec24fd92eb475a92eb2bba32ea1b9a02e877c7d2e78867d2e6e12822e6d62662e493b572e4907fe2e2975112deaee042de8f7912dc17e722d93c6702d9362d52d7d228f2d77e00c2d74f894
  | 7, 10 => 0x37f0d74737e896f437b952c337b4511437a1410d379074c6378efbbf3779f7de375ca206374a98ad373fcd35372d5dc43713182636ffb5e236fa957e36c7d95b36c7896c36c5c120368178743656d15f3644fea435f5423835e29fdd35ce0d71357b269d35776649355151a6353b136335394c1635175ac534fc116b34ef847c34a13a03348db3293447559a343d83fd343774a9342b80bb34284881340f0c4d34075fb333eeb19333e8dea633e471a733d2f4a433cc5b5d33ba96a433ab998f3398606f33935dcb338cca5f3375a4673369ea413343c0fa3321ae7432f22b1c32e6db7d32d9f44932cc9c0232c45f6d32c2763132bcc530328c5b41327fa617
  | 7, 11 => 0x3ce4d93f3cdda0843ca5c3fd3c6ad2463c4e1d673c3e6f353c31d9733c26f9c23c21f4353c20df9d3bc44ef93bbf54d33bafe5ea3b9872593b7f50a03b29f6f63af3ef5e3af2ca823af0c4f53ac95d733ac0dbe03aa39fc03a89f6fb3a87b95c3a81fc6e3a7e67883a79b4763a70337c3a6e94453a56256d3a4f8c073a38dd8e3a1a31c13a18504b39df67d039d2d54939c49df139aeaeae39ac08ed39a12ca3399af9fc398f26bb3969501c3959053d394f7137393d1ed9392d4a4439265a033924313939050cc838ff4c8338c258c138b7deeb38b67bb238b3abe0387a036e38767eef3864e596384f437f38494fd8383043393828db033819e32b37fd1c62
  | 7, 12 => 0x427cf84f426e4ada4265f7eb4257c50b4219e074420a07a041e7129f41e3336741d6a6ce41a4b987417f05e54179afa4416eaaa1413f29ce413f2261413821d140e07d0240d01b2e4079b90240582f8d404e86f64021dbc4401d1e2440182a99400bca3d3ffae5b73fed874e3fcf8d3a3fb708043fb0236b3f8650003f6987683f691cbe3f4611c33f2621393f15500c3f043eab3ef2bf1b3eefa88f3eed0fbf3ed029053e8305b73e8065c83e67c0d83e4693043ddf51573dcc3beb3db7b5733d9c58133d88adf13d85ee733d7deaad3d5d0e3d3d58a7573d5230ef3d465ccf3d3860593d24c09a3d0bb1283d09ef563d068f4b3cfe5af93cf5d80b3cf27b8a
  | 7, 13 => 0x46aa4f4646a577d346a2eb77468e9c404683821646566b2f4650ec62461cb729461a03b146139f0945f686ab45f6153b45ef55ce45e2415c45caac5e45c3f36745bca20b45aa5a21459814164592c6374580fb324574bee645666b70455f7cc0455ad5384535d035453093df452f34204521951944f9d4a944ef2cc644eb077244e232a544dea56b44dc9c8544cba5e744c59cb844a2d4c4449bdc4e448dd021447a46194471634044667c2a4456425d444a4e8f44224d0e4414a96f440f8f3243fdcbfd43f5805843c84492438a1ba4434085ab43213e94430972d642ed083042e4f41842df8c6f42cb704742ca91c342c4f4af42c2c3e142bd511242b9a15a
  | 7, 14 => 0x4adc153b4ad7bf4b4ab790b34aa484b24aa3aa8e4a9887414a9567d24a7f689d4a59c06b4a1bc5e54a05b15b49efdf4d49ed79d4499f5fb8499c57114991f2ce49917ab849623535494decbe49474194493c5df34936e4ad492dbce048f6a41748f0fea748d8590848bb16d848a2df514897b852487d6140484c63d4483beb1948158c6f4808760647fc4bf947f1890d47f11f2847e8bfa047d936c347d8ecfe47d45f7a47a0067d479c2b2d479b4b6a4792b99e478b98bc47879339477f4f88476ceef84746f8384742d06447423481472d7ecc4729e09d471eaa214710ac114701062346f79a3846eeddce46e39f0446e2ae9946dc5dfd46c9d6cd46b105f3
  | 7, 15 => 0x4f39e0ae4f3278684f0cbf6b4eff95c94eedabea4ee66d144ee501a04ee2bc8f4ede2c4c4ed7e7244eb0cc674eacd7404e7310854e6a249a4e3f78524e31695f4e2d52684e2b36b84e2a74ba4e2a4e764e24d62f4e206b644e1271a64e08b9b24e07d1434df0e2584dc1ae1f4dc14b5a4d9fda4a4d8108654d7924cf4d771c2b4d6d6fc14d61fe394d5c160a4d57d3bf4d56c37a4d45fb734d39a5fb4d2527a84cda8d214cd350ca4c9d5ca04c82e00a4c4181ea4c3b0c874c31372b4c04ce9c4c0044d54be224fd4be002554bd287fb4bb0b0784b8ff29e4b8bfa944b71b49d4b4a28f34b4888334b38bfda4b308d734b0abad04afb98124aefcdbc4aedda95
  | 7, 16 => 0x53f3f9e753ec419153e6a45453ba289653b65df55373d616530b56b25300abcd52e656cb52d5fa5b52b877c352b2938e52a8b2c252a632dd528a1e805288b4345288547052799f64526f8e1352608f795245a98552162b2f52107db151e631b651db7f3751bb1c6c51b2ae1451813c90516ddd40516cccdd5165f22351435a7c513774f6512e9d7850f0d9c950aa307350a3fdcc50a0462850a04590509f4dbb5090e4b450826f54507750b85073eeba506afed7506813915062f42e5060accd505ce1aa5050d17a5036a20d5030406b50289d0750180ad5500f8d5c4fc588154fbcafb04fb1dabb4fae30e14fa1e5214f7c16044f7c03e24f75d13b4f3fceda
  | 7, 17 => 0x5a1be47c59d7b07359cdf87f59cc771459b911f459ab254d5986766b596ebc32595d49ea593916c758fd755658ef8cf758e85dab58e2614b58cc9aca58c5e0f658c34aec58b0abe458a1022b589fcbee587aa46e586eea3c586e656e581e07e558051bf657ffa70c57f5e95f57f5037457daa6f757bf586157ad445b57a4c97e5797c6c8576b10f65767069257081474570342d356bbd28856b7a35456b50c8956b43f5d568bfe6f56727b8f5655c35d5646c543562f25095605b53c55f7f56955e0ffd855d1bbdb55b28402557fcfc3554e1762554945f95540aee9552e74e15500f87854e8552754d55f8e548ef243547b45c05421ca37541cf306540ad865
  | 7, 18 => 0x5eed54b85ee4b76b5eabfdc75eaa856c5e8b54875e7db6905e6171315e01f2c55dfb5c0f5de7eed65de306985ddd903e5dcbb5485dc569495dc4a0c15dc461945dba09c35d9a1e8e5d8d19f95d7d5bf25d745b7d5d70385a5d6a7e4e5d2307815d1ff1175d04c4425d0421ec5cf0b0d55cdeeeee5cc34ac35ca3db235c84b6b45c7562555c6f6f405c6612a25c1d64ea5c1af9a55c1965335bf4daf05bdfbed85bad3d735bab13565ba37bec5ba23bd85b6e118b5b58d30d5b4142af5b2f3c265b245c085b224af65b1893025ac9078d5abb51c95ab1c0085aabb6d95aabb4cb5aaa406d5aa692b75aa060105a7b93be5a79e3815a4e735e5a48be065a25791b
  | 7, 19 => 0x647ce333645cffab645be6e664438036643376c8642cae876417edc463f1e3a963e715a963ca5ac363ca34bf63c487d663a28b63637ecb896376b4c8635a290d6342302b6336ce48631b7dec631579d062ff9c0362e81c5662e2889c62cd534162c23c5562b1098162a74039626c083b625de65c6237eb8b622d74c961ba8ae66195a00a61851c10616b00576156e9696154eeb061371d406100476c60f67da460cce02760c41b0760c3459c60a86d8860a6f22f6096e3656096b94960959cdc60661782605ea42c6047369a6046a595602b874d6029f05560116c15600f92c0600ea1605fb1fb935fada6465fabe3215fa5d94f5fa00d0e5f3b6ad75f27d0c8
  | 7, 20 => 0x6aa1ab0d6a9f6ccf6a713c946a65b6e56a5f154d6a5acdd56a5a10b86a5511c06a4dc7956a46b5306a43ec8e6a11dc5f6a0dbf3b69df38c169cb873669a8456569a27278699019fd697cdade69252786690cdf5e6908f3746906a06f690140f668abdecf68912bb5688c4cfe68512e9e684fc31d681587156805cdc967c1995867b66c07678c25cf6787fda0677bd6626779315c6725d6f0671f69c56704dee16701274d66a46d996676fed5666caac4666bd1846665fe97665b9b84664b08ae66421b906636eb9b662062e965f836fb65ed7d6265ddad8965d1fa4165cfc23165c7bf366541d3bc6514f546650409bc64cd123464ad9c7864a8a01e6498368e
  | 7, 21 => 0x6f238b236f1c02906f01e98a6ef00d056ee6de166edfedd56edc8b1e6eca64366e94f5606e8b83236e87e7706e6a7f386e6359d36e568ed86e547f8f6e4969dc6e416eea6e03fccf6dcec84a6dc1781e6daa6ca86da22ac66d7fc9b36d7801436d4a5add6d40e8a06d2205ff6cfedb336cfb87796cea03a86ce73e356ca53c696ca223d86c89bd6f6c8109446c7bb03a6c6dd70b6c4af91c6c4392976c431d1a6c2dd72c6c0a1a7c6c022cdf6c00ed3b6bfe6dfa6bf8ef166bb6043f6baabba06baa6a356ba80ae06ba379f46b89406b6b7a0ae16b627a1e6b387c0d6b25a07b6b09addd6af2dfe86aeafeea6ad3a66c6ad06f506ab5a53d6ab0b4656aa2702a
  | 7, 22 => 0x76dcaf5376db608676ccc70f767cd36a762688f1760eba4d7601026e75f5ace175d42b9a7590c603758603517583c8327561f3977530a519750849ea74e2013874da0c8c74bddbd5749156a67489bcd77460111a744d0c70740dc81273ebb4da73c3c35d73815f3f7355ebe57355acf37353ef47731e9c42731e3f8073072e7072fff0a172f7682f72df9b817287264f724c5bb0723bb19a72206f8471fd8c0871bac3d871b4baa9719500fe717de2cb71709bba713fa8d87129c1f570e900ad70d5c63e70b3da7d70a74f6e708c974770868e18704d28557037fb5a7034320b701978046ff890c76fc37cc06fbfb6b56fb9afb46fa5ad4c6f6f27676f41fcc4
  | 7, 23 => 0x7c7377c77c51d6147c47ddd27c11c2da7c0fff017c0f82a57c0c47aa7bebcf0a7bd397837bb7261c7bb11ced7ba177217b2ca7e57b229ae27b19d7dd7ad6dcbb7ad345017ab3687b7aa8e1727aa7d06b7a9630577a9339e37a6ea8fe7a5b11cd7a517f6b7a4b33fb7a4ab9437a4319cc7a41351e7a2af71279f4f30b79bf547279b828d479b611f879ac062f7997dfad797e261478fc479b78fbb5f478f83bbf78cca72e78c8cc4878b57fa8789e87ea789723a278153c9577fee95677cd323d77b008aa77ac72b1777bb15d7776f49a775f5296775adc9577453a7e77296147771f7d7e771dddb17719c20e76f5558f76ee833176e8508a76e665ec76e2be73
  | 7, 24 => 0x8123ad25812331028120e38380ddd36480dc260e80b7956e80af5e02808d303b8074a0ce80712485805deb3b804efba4804eaa43803d47028038fc6f80124b3d7ff7016e7fd559b77fb48b877fa8fd517f9f9d7f7f9569a17f9550ce7f8d99237f7a999f7f6e18cf7f47d1597f0e21987eecba907eca9d287ec9551a7ec7ed5a7ec0aad07e964ef97e8c75977e7b11b37e67243d7e65a45f7e539f4a7e4ad6107e1c31347e0c4a5d7e0a2a567e0381fe7deb264b7dcb063d7dc620047daf72f57dab1cdf7da3428f7d8df34c7d8002a57d54df3c7d41270b7d3fef6b7d34b0a47d1ebf637d1c89ba7cfc888e7cfbc8537cc6f13e7cc232ea7cba99f57c7ea4f0
  | 7, 25 => 0x84fd8c9084f4f6d884ec0c3a84c6533d84a73fbc849e9572846a6039846351a78447963f842f56ce842bc7348415517f83fe5c8183f8afbb83f363e783c19ce683ad349383a6b0fe8398cbc383972e47837e8ad48370502c83675a3f8345f3558340458e833e448683275148831e939d830e17bb82eeb5f282e4bc4b82e0141f82debb7a82cd2baf82c8727682b3c1fe82ad605c829b02a582845bf28261ca5b8250349a82496b8f822715bf82171a5b81ffa9bc81dc12a781d3f91a81ba2bb081b3ea6381af9859819c1e60819996278192cea4818c6b9e8186b5388176aae7816acbdb81622191815f2480815ce5c0815beeea8151af7d8142f68b812dec58
  | 7, 26 => 0x8a3065db8a2a644c8a1e44788a0938a789e5c4bb89dfd4e089d40a1c89b07a6789a2056e8991b31289777d758928ad9b88ff686288f5682288e0ac8388d91e8688d2e34e88d10d4b88c8dce588c6ff6c88c08ca48882d52d887214a1886246948860d9d8882eed598829b12d87df00ff87b7b87f8788ed8b877c64e9877691fc875127f58747b711873c51af873ad062873994de86e7162786df16aa86d1c03a86c859fd86a7b8fd86a4d1358687f85686854f0a86450acb8640353186316c8d861c88008601192685f035df85e9d43d85e15e6c85dad3e385c0329085a04645855d835f855d1e7a8546e3618544b6a6853d55578525d2b385125d2e85103c3f
  | 7, 27 => 0x901aa3f3901934588fedfd608fa027728f71efd28f62b4668f59e5a38f0379f88ee0ffa48ed3e7068ed356888ecc9eef8eb709288eafee6b8eafa5ed8e9eaf7f8e721bd68e71fae18e662eba8e3bf92e8e345a598e30ab1c8e2f63058e2f233f8e20d2f38e1d04ed8e0c1ade8de359608ddaf89f8dcf7c468d85d73a8d76fbb48d66d82d8d27605e8d0868a58cfeb0b18cec0a138cd6768e8cbafd9a8c8abef58c8a72ef8c7a63fd8c57aaa98c0f572f8bd65a768bd084208bc998948bbf490e8baa31828b7a95478b6c2e958b53b28e8b3fd86c8b2cc84a8b0d10268ac87efa8ab14fd98a9372558a85e99d8a791bf88a671c4f8a659b8e8a56a9608a417df3
  | 7, 28 => 0x965bd9609658818c963ce3859637b59f962c5b1c95fe0b7395fe027295f5be6095f0f8c295c9269295c45806958812b99573f02595673a189540645794ffff0594ed6bda94e1649a94c1c446947ea7da942d8cae941ccbdf940a29d193ece6dd93d410399385a8a8937cf74c93551ebb934f6fe893413af8932e56669314ca9e930ca51f930b1de193057c6a92e183ee92dc9b5392d3294792be31cc92b4397f92a3ce6992a3036292a1aacc928cb2b1920e35d491d4465a91ca301b91ae6ec291a4f0b991842088914c1d9c912d87ca912b4b1c912a0b699100c7dd90d4102590c6d251909fc437907ffb3a9063d43f9062db1c9042893a9027589d901df10b
  | 7, 29 => 0x9b6212d09b6204f19b5325d89b487fe09b3e8ff49b3392a69b28fec09b0e4ba69b0d02de9b0cbf859b091c409af841739af656609af563099aef50439adb10f99acfe7d79ac637f79a90f8a99a8eb9799a842f789a521ad09a5036859a2376ce99c6d5ad99c34c7699a7b707999c89b69977cb2d996ace2b996887f599495da2993e15a49932d9fa990bb23c98db1e2d98c6e84e98a52230989c1c6e98830917986fe5fb986a9d53981b837797ff169697f90d6797f2ca0397e3f5b397de54aa97b0006497a045d1978d0ab59782397e9776f59f975d9be9972dbb0d9701507a96fb12f596f2071796e0881196cab6ac96833396967daed996719eef965c93d0
  | 7, 30 => 0xa2276adda1f8c9f6a1f7d7f0a1f4bb9fa1eef376a1afb2b5a1adbec0a18996d3a16d2cf6a1644f72a155b13da14f5b8ea109a8d2a0ed5da7a0c1a3b3a0b16f6ea0b081e5a08f86b9a086cbdba07b130fa071a0d2a06b43c0a04d0634a0278c999ff220a49f9281f29f7a0ff89f7780a29f609a299f507eae9f0953029f06dd609ef423159eeaf6fc9ecbb6359e93f9d89e9286bb9e6756979e6572a19e4544099e27db919e0d1bf39dd9662c9da1f4c69d5aab8f9d4edb0b9d495f559d07cada9cfafb639cd8fd979cb5c28d9ca101779c84576d9c65669f9c5fc83b9c5c02139c49803b9c33e5449bd8c5979bb0c6419b7f3c639b78c94f9b7696de9b7672f6
  | 7, 31 => 0xa6e25c9da6b358d3a6a5c4b7a68f5a10a661bc90a65316ffa64deef4a64c6d86a6366618a5d9a38ca59b5f71a57cb7d7a5779f82a56d2cf2a5573c0aa5532457a54d6237a53dad2aa50eefe6a5035471a4fbd990a4c5b930a4ad7d65a4a9a0d7a49ce405a4911c68a4547ec1a44216cba41a747aa416a468a4062039a3fa55d9a3eedde1a3de55e8a3cc71c2a3c45563a3b59667a3a60ee8a3a0b7b3a3844229a37197e3a367306fa364007aa352e62fa3524982a33dbd12a334bbc4a3192320a3107db6a303a0a4a2f9e8b0a2f77c48a2d43156a2c02bbea2a18474a29f305aa286b0cba27b5f40a272b4f6a26cabc7a26bdfa2a251bf43a2435141a23e7fbd
  | 7, 32 => 0xacce0b1eaca5abccac9ddc1aac8b28acac664312ac6057feac30828dac0446daabc7783aabaf40b3aba1d61dab79096aab524804ab4fce24ab4e089dab45ec39ab3af7b1ab15bd7bab082809ab032519aafa2e01aaa7de67aa925c86aa7ab0a4aa7650f1aa763648aa75f30daa58711daa4e8b59aa4556aaaa3a38e7a9e376b3a9a2b29fa99afda2a9936892a98b6328a987d9eda95c594da945211ca92fc687a927c98ba8f321d0a8f0b6b6a8db733ea8c17e35a8a47578a89a9c7ca897a5b9a872ccd2a84901c6a8436bf6a83701fea80b3e77a808f916a8034ca2a8013a22a7facf96a7c2c3e4a7bb6ba9a7a3751ea794a5f6a7902214a73685c5a6f8d173
  | 7, 33 => 0xb280641ab27d0642b27bc6bcb2720f7eb26b4873b2651721b25afb16b23838c2b2271d67b1ff5a30b1ed5f2eb1ea176ab1e414c9b1e00102b1d84cf0b1a562dcb1a059d1b13dcac1b137981ab1326bbfb10672d1b0f2d9a6b0e3f0f6b0c8945cb0b5e838b0b0bad7b0817133b04d41ecb0433ff5b0075598afc6c2b7af8bc8c4af828e46af78e844af6b4db5af69749baf3f52dbaf3cffdcaf3c8228af36d6b0af176879aefbc4e1aef6d687aea949a1aea6d3a4ae95824cae82601aae68eefbae51f448ae50b774ae37f3c3adf7e089adec3f70ade18f30adb8de91ada1c934ad7b1d10ad6e078dad646990ad5e0729ad4e68f2ad43b60aad147067ad02c1c3
  | 7, 34 => 0xb8f9d960b8cec011b8b8b685b8b8215cb8af8d6cb8aab136b8a5abe5b89ec358b8929df2b8921f07b88dd6acb820a129b81d6636b7cdb657b7c40352b7ae2f3fb790705ab78a89f4b785aa79b72b2878b71bb563b6caf105b6c2bf57b6a8e725b6990f0cb6703bf2b6592539b63fef71b63ebcd7b615ebb4b615747db60eb3f9b6094cdfb605316eb60329f5b602d636b5ec2021b5e47a30b5bd657fb5ac16efb58d8e72b54dd58eb5228c91b504b14cb4ab3940b4917e21b47a3ea2b45dbe00b451ce5db4077064b3ffd7c1b3dca00cb3ca29f8b3a4ba1db38ff4b4b37fb3d6b37474f3b372dc56b359e4c3b343036fb33b34aeb2dbd26bb2b5841eb2af8dff
  | 7, 35 => 0xbda80d2cbd9f8fb5bd9b436fbd99cd4cbd911d8ebd7b8d4ebd763c35bd4aa12fbd459eebbd3b98ecbd1e5e67bd122833bd03098ebd00778ebce411d5bcaf9a73bc6cd6e9bc62e4acbc59ca0bbc3f4445bc3a111ebc1bdb28bbfbbc74bbe46cddbbe0770dbbbcfb83bb9228d3bb823751bb59da17bb3d562bbb2f9153bb23784abb007733bac6a2c5bac2034dbabe9a37baad1d1bbaab56a6baa4282aba77f0c8ba7240b3ba392a8eba1dfd11ba0fcedcba0f1613b9fd509ab9f4545fb9ec862fb9e55b06b9ddf490b9d8adb8b9cb25dfb9ca1ec2b9c3c907b9c16debb9bdd795b9ae163fb986f829b97b30b8b9643618b9525f95b933891ab920ee11b91ec081
  | 7, 36 => 0xc1e75f44c1d8ae57c1d3f2c6c1c19a62c1b0e237c18a17f2c16842efc150f354c10fb111c0f9df4ac0e7d6a4c0ab3fa0c09fce04c0912ca0c08212ccc07d514fc06c2373c0698cddc0581890c04c2fe8c03f7d6fc0264a3cc018d088c01770c5bfff01a7bffb8a61bfebabbbbfd6f6cbbfcdb444bfcd712fbfc7ce36bfc5168ebfbdd349bfaf20e9bfad5798bf9c23b7bf858896bf7bd0a2bf6df40ebf57d4e2bf553381bf381b23bf3138d6bf2bc9cebf2b3b3dbf1baf7dbf0b2c11bf05ba1fbeedda20bee974eebed6d0d7bea11138be70909ebe4da411be4d286bbe3dc858be2039e3be0d3a5fbde10340bddeebaebdd4df76bdd1ff67bdb6a1cfbdb3da32
  | 7, 37 => 0xc7c3c930c7b9fddac7aa7910c7a09fb4c76d998dc74b396ac721878ac7207e3bc70a4a86c704c86bc6cdb0e5c6adaf7ec6abf2d6c65a10fec635f1f5c5df6476c5d9b4a3c5d3048cc5cbd7f6c5a6d644c5a00136c56be08ec559bb44c51fda8ec51bffd9c4fae84dc4d79fe9c4ce771bc4c9150ac4bafc7bc468935fc467f374c4637994c4504f1fc44cb9dac44b3894c43b7da7c42b8eb3c3fe9754c3948c71c38613b4c37dd894c3757e14c3745dd9c32b1918c32243ddc31e8d49c30781d3c2ed5c5cc2e0f430c2d9052cc2ca6d0dc2c2a6d0c2c1fc77c2b84483c2b518c9c29fb517c2936804c27dc05bc23f13eec2205633c2040ebac1fa932bc1e80cef
  | 7, 38 => 0xce77466ace491c1ece3583c1ce263894ce133910ce0263d0cdf472b1cdd7e35dcd97e87ccd7d9df6cd7c6272cd4d07c8cd2b336cccb4a6c7cc844a7ecc567f9ecc25657fcc24d6f8cc23bef3cc0d2d3ccbec060dcbd73073cbb7aaa5cbb79f45cbad447bcba75ca1cb564062cb45815acb32d9a0cb1d13afcb06cfb4caffe94bcae88febcab38a4bcaa7f3aaca75d211ca5b749bca47d943ca46155cca436137ca22bf49ca0143c4c9cc7830c9bf5ae3c9a96600c99d60abc97832e6c95d134ec931bc5ac9233818c91fc154c91faa53c8ed0d91c8e58b8dc8ca1f56c87b2b64c842dc4ec838f1fdc82af976c7fd58f0c7fbdd76c7f8649ac7f6392cc7ef458e
  | 7, 39 => 0xd3fe30cad3f35480d3f2ed67d3a2658dd396d8f7d38ead79d372a609d3697801d3511374d34a0a08d3319e80d32da1d6d3293cd9d2fc10bad2f83300d2eec0c3d2d3421fd2c3ed56d2afda86d2af9a12d251775ed24659fbd21c3749d2194699d20678f1d1f95066d1f83fbad1f83390d1f45d0fd1f357b5d1e9c9a9d1c29b77d1bc37f5d1ba427cd18031fed1654003d153d35ad1182d6ad07a1787d06a1181d056bc3fd04fe640d04d4a02d01f14b7d01bae82d00c9537cfdc773bcfda465dcfcd92e7cfc0166dcf8a8d56cf7993a0cf798260cf675d50cf614ad9cf5696f1cf561d88cf34bbe7cf2928d6cf129083cef8a33bceb80f13ce8fabdace8e6f14
  | 7, 40 => 0xd887a978d87a97a0d843aceed8372d47d8340ca3d82fcbb4d82c48c8d8286787d8263f99d820538bd81af9f6d8072797d7ea02d1d7e49deed7b97a8ad7a62708d7737345d7665c0ad75ca3cdd755025cd74f2045d742d921d7267f19d724e19dd70f9455d6fcb309d6fa2af4d6f50d95d6f3a422d6eb3a2bd6e1f73fd6c93d11d6aaf015d6893509d68301b4d676f7ded66a15b7d65fa46dd634a6e1d6343f0dd62b34a4d628347ad602f186d5dfd4a7d5c0ef12d550f0b9d548cb4dd53def03d52888e9d516e71bd506127cd4efd4e7d4ed9c5fd4e9cbb8d4e9a240d4ba4f05d49ab6edd47f4005d46395f5d451a511d44f994fd43c52fed4396c33d4025424
  | 7, 41 => 0xde8d33ebde8af857de7ba249de7b1207de6cc211de5663bade563250de4675adde1d3feade060facde024bd9ddd389b9dd98f637dd737811dd5bdf12dd513cccdd318f2bdd0bc937dcee4bdcdcd75879dcb9677cdc6836b3dc42bc3fdbf4880adbd2e483dba3821fdb9f55c2db8242d1db7f4af4db51f912db3e9e26db231260db201d2adb051b71dafdf39cdae12910dae05f2cda7f4d02da7a705eda74c97dda4187e5da36a3bdda2989a5da053327d9f60420d9e77893d9d877ddd9cbe70ed9c74d92d9b5f808d9a4c119d98e78ded987838dd980e82dd97ac3a5d97a2677d9515143d94457b1d938027dd90f6e84d8ff9db6d8d496b7d8a43a20d89d2765
  | 7, 42 => 0xe4e05a7ce4d4f5d6e4d0fc4be4b5bc3ce46788c6e46323f1e44d125fe3f18795e3b1745be3990e59e35b5d06e3380dcae32ddac8e32acc87e329f155e2ea4b0fe2ca61dde2b74b4ee29c05e7e293af96e27645f9e2678ee2e2586a74e24e73d6e24a4abae2390b01e207ed1ce1ffae37e1ed7347e1c76e86e1c5c35ce1ad926ae171e673e168abf5e167cb08e161d126e1309587e1032dd0e102ecf5e0f0f0abe0d044f2e0c52b49e0b513b4e09f83f5e0961bfbe0935c80e079bd69e075007ae0735a22e0630078e050d2cde037035ee030a151e028eb1ce02165b9dff38ba8dfdc36ebdfc00b27df613abfdf4ec898df261b2edf231c2ddefd0943def07735
  | 7, 43 => 0xea43ff9cea3fc6fcea25bb76ea207983e9fafa9be9eb780ce9ea4726e9d8665fe9d84079e9ce2bbfe98bbec9e970a7a3e90c5694e8fc9741e8e2bdd3e8c65ff8e8aa0777e879ae0ce8697fdce865e309e863abe9e825a28ae81659b9e7f534f5e7e93dbbe7acda2be7a67c3ae7982350e7912b4de78d4e7ae781d13de756faaae73b2396e7285931e7109934e6eb6034e6e6c112e6da6061e6d8a41ae6d1976fe68e113ce68a9cf5e67b3dffe675b20de66a4ea9e66739cee649fddbe64136b3e5fcd3c7e5ecc1bee5ca1a8ce5c1c768e5c02360e583b7d3e57ff054e55585c9e5468a95e5400272e53c2218e52aa431e50944dfe4f90b58e4e60a21e4e5ada8
  | 7, 44 => 0xef110edfef0ae485eef30092eec2531feebe0b40ee8077aeee7d92f9ee5d6cf8ee4c39ceee476a7eee403034ee197188ede8207bede01e42ed86806aed6edb8ced479479ed3b1c7ded2a3d0ced0cfb4aeceb3758ece679b0ece04515ecd8598eeccc321cecca433aecbf3103ec9583bfec8ceecdec8caf73ec8816d5ec8751d8ec7950e4ec6757f1ec46f2d3ec38fe8aec1ebf8dec162882ec10450eebf7675eebdb6968ebdb0ca6ebcf084feb9e0e02eb768b55eb74b190eb6c0800eb5fc791eb4f9508eb4c8d9ceb485ae2eb0af69deafc5850eaf586e5eacabc4ceabe451eeaaeb5b1eaa42ac9ea9c501aea98d17eea910c98ea5dfc81ea4a79feea47b586
  | 7, 45 => 0xf4f36478f4f2e7a7f4ed9f82f4d6917df4b7a2e9f4a89c30f481c38af4812eabf4696ea2f466c7ccf42a2470f41d7f7cf408c665f4035a0bf3ff5428f3b79592f37035a1f35fdc89f355ebaef33756bcf31768e8f2f5cec0f2edee7af2bd729af2bbe51ff289315cf285ebb3f268d355f23789c3f22daeeaf2297bdaf21c24def2003c17f1eccaeef1dfb7eaf1de7d4af1d1c96af1b1323bf1979d57f18ca80cf185996ef1750566f1656515f150f215f13df291f13baa0af12fa81cf108e504f0edb08ff0e6577bf0c4a489f0bae849f0a694d8f066b0edf05d12c0f0544e5ff033f81ef033c1c0f027a206f0252d1df015a336efc962aeef40da0aef2cba64
  | 7, 46 => 0xfae039c5fad6c599fac398bffac392c3fab83f5ffab47c1ffaa417b7fa8bcadffa72ee06fa375345fa306304fa13860ffa06354cf9fe6879f9e42316f9a74167f992e956f98dae92f97fbca2f966f215f953900af938bc7ef90740aef8fbfcb4f8f29ff5f8dc4b19f8b3ce94f8aeb44ef8ad9a4ff88aacb9f872917ff86b288cf84e98d3f8402eadf80c31a0f7bca62bf785ad6bf778083ef762a61bf75ced3df753b118f74f3ac6f740aefcf712c908f70ad3ebf6f9cd61f6c10c51f6ac083ef6981f52f68958aef6859e16f682ed2af6435517f611ac62f6061a6cf5c03968f5b4f425f5ab4304f57ca6ccf55a0dcbf53b7216f504aaf8f4f8ba94f4f77845
  | 7, 47 => 0xffdc531bffce0b9dffbe5a9affb30b47ffa3e34dff6854f6ff27a048ff08ac31fef53fd2fece5d27fea66114fe9e0f6ffe9946effe90d86ffe84deb6fe5d136bfe597a83fe5065d0fe4dcbe1fe340867fe05d36ffe040447fe03b087fdd1fd28fd694c48fd3a4433fd287729fd267e7efd213db7fd18f74ffd07f15cfd03315efcfdb7d5fce8945afcce57fafcccdb33fcc7fe04fcbb4a9cfc9fdf3afc8aae90fc7e6a0cfc7891cbfc693050fc674350fc615820fc577caefc5598e9fc4f318bfc242765fc0eab9ffc02d9e2fbe267f4fbdec14bfbda333ffb9159aafb887089fb69beb9fb313ba6fb0724dbfb05c802fb00029efaf4fb0d
  | 8, 0 => 0x9787fa40969b65c08e0762608c12e7a085a63850840f8b6082676e2081d600007b23aed077bd630073aaf90072ee8fc07240cb206f8c65406f28f8006ec302b06dbacdf06db901e0697c5c5067d0ac20640a8a8062d427b060bb00205be297105ad804e05a3ccca05438338053731230536905c04ec8d0b04ebbf8c04ddaafa0495f8350495e24a0462e5cb0459a41b03b0233a03af7e69038bcbba0366f3f40361fc4f03474e69034096e10301ad5f02fe4b1902f017b002bee4a80264e3e6023f935702141e1801fc167c01d380ce01cc040501c3c75001c0640c01b61bb501a20527013b99510136c298009f20200088e64b005c48ac003e9fb40002fecb
  | 8, 1 => 0x136638d7133a298f1324ade412e94b7f12e1a7e212d3e82b129a63bd127e7ae21225d94d11ef8f1411ed028811ae4df011a5bb9a118d7c84118b5b1a117af57b113fd63d110dbdc710d80f23109b4f021091c72b105b2117103c81690febee640fafedc10fa6dcba0fa6aace0f5defdc0f1884d50eda0d3e0e9edef30e85c3400e2df3310e0ac7bf0dda92540dcb75420d7258c50d629c640d55534a0d09300f0cfe0fa30cbc791b0c9b57850c8e22330c4275ce0c3765b00c359c1e0c3382bf0c1256550bf883f70bec2fe60baf37b10b636c280ae73bb40ae3cb200aca57660ac818af0ab3dc890a6f2ba00a6d03160a1c270d09ea54f009b3b5a2097fbce3
  | 8, 2 => 0x1e1c02e01dc0b1aa1d55516e1d107a491cfee3f11cf219421cd04a6f1cb6841e1ca598921c9184271c66f8a91c51b0931c3acdba1c3483d41bb4496e1b975d881b8ef7b71b6be99b1af3bcb71ac8db821a6a8be61a47fa961a167b7b19ce66f419bf1e8419b039d219abb75c19a6a44419a30d12195bd45d1928969518c4ecb518ab08f71870baa4185bc132183a1b5617f703fd17bdec2f177cdc661769dce21758e01d1739e57c17223fc716c75e6a16bddd6a16974ddc165a4e08163241e316023be415f4e63b15a422ca1599452d15887434157f2c08154e6432151e2b7914e6ddd81433e602141c6c3c13e5cbe613d253a113aec90f136fcfcb136b67d6
  | 8, 3 => 0x290cf43028f0f19a28c422be28785a7b2876683928540216282972c628000c8727e23a1127e112f327d07af527cc4ad827c4aafa273dd5e0272879e22714538a26fa2e8e26b2e66226871ef82665dc68260afbe825bc70d725a7e2c325684bdf256278f2254a4cf32540d51924512a46241faae123f89a8a23df78ed23d7dfa923b5d79c232f1baf232dff0a22b8c15222b703f622a76b3b21eccef021ebbd4421ad83dc219c89f921782f70213668e820e72c4520bea25f20969f65207963bb204a02df2011c0ce1fc78f7e1fc63bf11fc202921fa9ecc91f8e24741f7407dc1f6291dd1f6186e71eff685c1eef052a1e8356941e59ab6c1e4f268e1e2d1082
  | 8, 4 => 0x34a13a03347535df343ba28233eeb19333e8dea633b99e7d33b987f8335d0d01334fd96d333b6b8f323cd6b531e5fcb031605eab313f27063124c66c3117f9fb309285f8306e8341306afc653033e9902ffc959c2fa445072f9940a12f7b4b812f51d1092f3c13a62f15f25f2ec04e8f2ebff71b2ea988cf2e9808942e6c38ea2e65e6af2e213d662de8f7912daa357a2d1fff9d2ce011202cd037e52c9b9c7a2c5f5ba42c3362922c08120e2be931342be0aecb2b7491b42b6b5e552b3ce9d22b32fe422b25893f2b21fdb82aed5e5d2aa6e4902a78d39b2a6dc1992a1d8b2929f24f4f29de0aa5298024ef29692a9029625f922956aa6c294aa70a2946001d
  | 8, 5 => 0x3eb485a13e5e749c3e4693043e2c57a23e0166703df874043db63b843d9c58133d6243f83d57dec33d465ccf3d35c7273d0d42c93cd311d83cb075153c51cf7d3c5159973c312aff3c130ee03c11454e3c06697e3bc44ef93b8ae0e13b277ee53b1ff75e3afc530f3af97e843aaacf003a7e67883a2347b239c56f69394df9c6392d4a4439265a0339183ae93914e5b638c7938b38c160e438bbcecd38b18bf5387aa06f3851a43538490b5e3826c65737edd7e837e896f437939dfd3791bb1b37748af73759b0fc371c1c5836fccded368be4ac3679ac8336736ef5362f47ea35eafd8c35959c18357cd31e35394c16352cffa134fc116b34ec421c34db9a30
  | 8, 6 => 0x474234814729728b471dc7004705996c4701062346fe141c46e61f9d461a03b145f7ff9045d76cdb45aa940445a2820c4598a22644f9d4a944e8730e44e81a6e44e232a544a2f93e44971b80448dd021448cd25844716340442b6de14429036d44224d0e43942626438bd9494386d7ba433a06ab42fad6dc42f7f82842c0bdb142a61a39428ae1754278fbf2425c81fe4259bd864201827d41f0f98241e372b541c6a3c541b03c594196fa084189f7204168cb83413c9dd041330a3040cb239440ac12b44089316d406746364057b245402a66b33ff0e56e3fc13f943f807b8f3f660e0f3f54d3ec3f45043a3f3db45e3f3568f83f18ebac3eef5bb53eda10bf
  | 8, 7 => 0x50e50b9650bd265950aad10950a16b14508d943e5062f42e506066ab5036a20d5030406b500200334fc9120b4fba1c344f845e804f6f39334f3278684eedabea4ee501a04eb0cc674e9ca1cd4e77a1d64e2565b14e16d4b14dfecbb04dee9c0c4dcca4f04d5781bf4d4276204d0a8d594ccdc2724c6cefb04c5a8a8d4c54e51d4bec35814b8419324b7e54fe4ad7bf4b4ab790b34a7fd9964a7f689d4a770fa24a446f5f498044164976e3c84962fa154935f38e493473eb491642ce49121e0c490ff7cc48f6a4174859aab0483121ae47f5cf3747f31c6447f1890d47df6d1f47d45f7a47cba84b47bc822e479b4b6a477f4f88476e91e34767e1c247513536
  | 8, 8 => 0x5bf4daf05bc48fba5bab13565b8e50d85b55b6fa5b30c4b95af355645af277515aaa406d5a5c19715a2ea9c35a25791b59f9345959d896f559b83dea59879bba59043ee958fd755658de12495899041158881bd9585c43f05806a9ca57d9d19157c5166057ad445b576717ae56bc9781565fd3e15655c35d561b18075605b53c55e6a51855e0e26b559d9d11558a0e795567786c551b831954976a0b5440d1a3543f5a0f54394bdb542aa3cd53e96ae553e0f7f253dcd4d75395007f52eeb15852abad1452a8b2c252a4c00e52a07ea1523db5535230208e521aa4e352128c045200f17d51fb84f351892d0c51813c90515eb9d55126c978510d99065101fbb0
  | 8, 9 => 0x64de0e44649b5a71649a7c876497d9cc6436cc18642402c563ef2c8b639547ad6367004462f1caf662e2889c62ce076c62b1098162a0226562915dc8628c90476289cbb76278a42962642fbc624f608a62467c0a623aff3e621b66336218ef7661a91038616845aa60c41b0760b8402360b4253c6074954e6069a751604b1067603ef75e600f92c05fd71efb5fc519065f905c4b5f63dab05f3ceb075f27d0c85f10cacd5edc7b955ebd56aa5e5dcebc5e577de65e0eebbf5e0717ec5e0357bb5de771575de681085ddbe9585dc6304a5da6afb85d565aa75d451d8d5d2c36325d2307815cf930cc5cd8eb5b5cc965bc5cbc53255c9aab1a5c3b04d45c17851f
  | 8, 10 => 0x6d6e4f056d6569566d4d31cf6d49ec2a6cbcaa116c8c1e456c89bd6f6c75cd386c6dd70b6c2486e96c09f0f46c0697e06bfb5a8e6bf6cb7e6bb29be66bac88196baabba06b7fdeab6b4f2fea6b4466116b42b8d96b38eebe6b0702946b05fd2d6af65a586aec79e76a558cf16a4266946a3b59a26a178cde6a10bdee69abbfd569933ef5698f809f6973324f696bfbfe68e27f2568cc7d7968abdecf682e38ef6826e37068169cd66812bc0968037a3067f8a625676f472d6738c555671f69c566ea402a66e8704566b910f066a6e747668b237f666aef996666a1096636be6e65f8f51865ed7d6265ec372b65e81a5465b38ca3659dd5c2657145486541b366
  | 8, 11 => 0x76b6bb7a769e5a4476783edb76402650763b4cb67620e92d7609137b7608f93a75f5ace1753f76a4753b37327520245a7512660f7510d33474e9360474e4ed2874e0f48b74b17eb5747e274d7463c2627421c6fe740e649173bafa4273b6c09773678279731e3f80731c67e172e6d0ae72df4aed72c6d69b727898ab726c26147212ff1a71f1356c71eb9c4a71e316c271d7a16171d1f3dd71cf991b71a3d26e71649e8c7117c37c70d5c63e70c3a41470ad6ece7088c21d708896f570827236707fcc98704e96837014c3e46fe716196f6137856f3fba506f2d95066ef00d056eb8e9886eb318436e3bcd366df83f3c6daa6ca86da76bba6d942d026d7ae677
  | 8, 12 => 0x7f1c8de77f01a9f57ee450967ee14f6c7ec0aad07e8202f17e784afd7e257ed37e1321787dda74e07dd37d647dce07847dc620047dab3e7f7d83de6d7d31244a7cf11e247ce8d3187cc232ea7c9fb36f7c88e2e17c7ea4f07c4219467bebcf0a7be4bc257be01a067bd397837bc2f1937bace4d67babcb2a7baa48dc7b9cd9617b95da117b5f5f077afc607d7aa7d06b7a7d31327a78571079e3785d79bf54727998af3e798d684879456d1b7944030e793ea34578fef32178dfc1d378c8cc48789df292789723a2786a5fa5785d7799783d1cad7833460c7815d67d77e48fbc77bd8a8a77af2946779d2f9777653a5f775adc957749a729773261ad76cb3bfa
  | 8, 13 => 0x87ff1b0b87e9b46087cec4428777a5bf876f87a9874751d3871dc7b486ed806886e7162786975f7a86834a1c863b7d11862c4713861f698a85ef9b2385d00cdd85b5fe1385a046458553510a8547efcd8546e36185294c618521dfff850fd79f84f432d684ad407f84a500a0849e9572846c04d78456359f844b6aaa842fbcb2842bc73483f83d3c83c19ce68398cbc3836f9bb883675a3f83585d19834065528340458e831f735183078fc78292d6d28280693e820bc9be81622191815beeea81478ce38119c1be80a896298075e2668074a0ce80577464804ad1a080426dff7fed0efa7fcf46657fb6cefb7fb1dc527facfbc07f5ea3107f39c0dc7f33d482
  | 8, 14 => 0x91f4ad5b91e78af391daf8e791cd7ff191c1a3dc91ae6ec291ad4cf1911a29f890f6e87c90ea588b908cba9e9063d43f905534bb903e286b8fa027728ebf090a8e71fae18e5aef948e53a9528e5297e38ddaf89f8dcbe8ee8dade4aa8da75e148d27605e8d0868a58cfeb0b18c7931838c40eab28c2d81938c2c44368c1967b38bf0b5518bef2d9c8bd084208bb64c618baae22f8baa686f8b999d1e8b948ef68b2e97008b2151538b1624028b0c6de98ae2a6738ac87efa8abedb3a8a9c20cf8a85e99d8a6b1b168a334a8a8a22325b8a19980289e84ebd89e5c4bb8957eef689234f6e8902820288fe0c3988dcf3d288ba222c8874ad4188742742885e53e0
  | 8, 15 => 0x9da1f4c69d9ebedb9d92bebe9cf0ad6b9cdc78079cd8fd979cd1c0409ca0bea69c24836b9bf05d9b9be3c1af9be23c5a9b293fe69b22456e9ac6c5c79a95c2ac9a6a51029a5b24e69a4992999a465f289a3b188199de575d99a7b707999c89b699690c279935b427991faec398f180ca98ce8df498c2651598bf83fa980cedb79809e21f97de54aa97a3c05897823faa9744aae29743f3f397198c9f97146e8596fb12f596a428499680bfcd962b68d79600d43095febf9e95fe0b7395d8b57895d48ed295aee668955603e2951fdafd951dc52e95028f0694ba2b8b9466213593e4b10193b3b0a9937a988a93173e6b92f26a8b92dc9b539268d9a79237cba5
  | 8, 16 => 0xa911288da8f215aaa8f0b6b6a8c17e35a818c5dda7d9ad31a7a77b27a79933baa75e147ca75c05d8a70c733da6ef72ada6de0a8ca69474b9a69264aaa67e4b98a63b4edca6327364a5e11150a5bdd3e4a5a53c09a59cde46a5768c8aa545fcb3a536c01ea51c28caa50b2a7ba4f94e22a4c5b930a4bc9dbba4354c1ca38c99e0a3674c38a33570e2a2f8316ca2f2fe7aa2de96dda2da584fa2a9554ca272b4f6a26cabc7a22a5523a2139bb4a1ca04dba19479bda15b3f94a151461ea0dbbb4ca0b081e5a09f0737a07f6a58a07b130fa071a0d2a039a0dda00b85d29fca57c29f8855cc9edd59419ec7c90e9e96a96b9e8559cf9df00ea39dead8ec9de1783d
  | 8, 17 => 0xb32a467bb2bf8df0b264c8b9b1dcc42bb1d88b56b160be03b134630eb0e75b2db0bdc282b0b5f44fb0b0bad7b08cac6eb0506b23b04d41ecb0338345b02facbab02ca17bb000fe5eafea2aeaafb99b13afb92e9caf828e46af064ccbaef8f8b7aebe780fae9056a1ae83be7fae6e9419ae6e6326ae52693eae37f3c3ae1f14f6ae0828a2adf7e089ada90f42ad9de8ddad79806ead771e5cad621a72ad4e2ec2acf493b0acc446ebac766ba3ac28decdac26b767ab896928ab866158ab032519ab01e554aafab23caade99a3aad809adaa9a885daa611753aa40e17aaa20423baa07e816aa0770f8a9fbf42ca9ed8737a9b017b9a999cacaa986e509a9187f5c
  | 8, 18 => 0xbe2a0786be270861bdfe1b49bdb6a1cfbda7921ebd7d9603bd4452acbd3671dfbd20f24bbcf9af54bcdf1a34bcd8cef2bc48a66fbc16261bbbd8fd5cbbc30ee2bafcd157bae3bd71bacb8b98bac3b7d0baad1d1bbaa03fdbba63bd13ba0fcedcb9f9b62fb968f169b920ee11b91c9f84b8faaaa9b8cc576fb89c897bb88dd6acb884093cb7ee72f3b7d5b8d2b6a3d870b6748299b6254111b615747db5fb12bab5e5e840b5e47a30b59535cdb583e091b56d423bb5647040b504b14cb47eca3eb46b73f0b41ca47fb4073ee1b3f20929b3ebb0d2b3e76d06b3e2bb47b3a28e7eb385e789b37fb3d6b369db2ab3462f17b343036fb3311d88b32e06b0b32c30ff
  | 8, 19 => 0xc7a1cec6c77faef7c7596ef3c740b4f0c738b08ac6b8c54ec6b07c4ec6adaf7ec6738c88c64fd890c633e951c630cc8bc6199d66c60a83f9c5d010efc5b9c630c5914b2ec5619111c522e571c4fae84dc4f94da9c4bfe976c4b59df1c48db83ac4789cdcc47670c2c4487dfac441ca65c423fdbbc3f3a7efc3ee42c3c3948c71c374086dc33eb8fbc31901c8c21fc73bc2040ebac1f3b1d3c1d3af03c1b3713dc18254a1c17b3f0fc13c28fbc118a86fc0dc4785c0d291acc0a2ce9ac0767496c0581890c050604fbfc9043fbfc6a140bf74a209bf67fc7cbf4b0a33bf1f469abede7e32bed6d0d7bed21967be9ab23abe7a2d3dbe70909ebe5f4f32be3dc858
  | 8, 20 => 0xd1c7619dd1a7875bd166a199d155d137d13512ced0f623e0d0dd81f2d0c376f0d0a62cefd07ab067d07a1787d06494f9d039d6f1d01bdecccfd176d8cfc00ff9cfa00f99cf5f11decf5997f8cf1ca107cf054fb2cee49b55ceb84c95ce8a13d3ce8821c6ce6c2417cdc59f61cd61c471cd416eb1cd36016accb940b2ccb82137cc767c1acc5331d2cbd915e0cba323f1cb7477c0cb657fe8cb618d34cb4bade5cb4b3de0cb456df5caecedb4cacf0c23ca9f30deca68e9cbca64e45fca464b2fca22bf49ca0237c9c9ed5902c9ada6efc9a1d8bcc95d134ec94b24a8c93c842ac9114e44c8fbb0acc8d8b0cfc8aa3724c86ea7e1c863ecd9c7fc9c00c7ce2dc4
  | 8, 21 => 0xdb1daba8daf74693dad83359daa9da22da6bcc7cda514801da2989a5d9ec8eeed9e7f2e8d9d79d5cd9c91a02d9ad1ce0d9973b54d978ee12d9735368d906ad7ed8d7c556d8a14b62d87e7f7fd86a1bc3d8385a3dd8340ca3d8283e70d819fe37d8043741d7ee8d09d7db514ad787700bd72badebd70ad9f0d6f50d95d6cc1267d68301b4d66c9d4ad65d2d27d6589b09d6560a9dd64196dcd628347ad6128f6ed5dfd4a7d5dcbe3dd5788776d570da04d55ae72cd5312454d50b5b2bd4f3b7fcd4ba4f05d4b1a816d4a61d91d43799a7d3ed91dfd3e1292ed3d138fbd3b0228ad3670d93d32fe24ed31c2728d2b856f1d2b24dc2d2960bd9d26d318bd2624941
  | 8, 22 => 0xe34b63b6e3380dcae310e216e2e6c1cbe2d82c96e2ca8c61e2b78cdde2b74b4ee2a3e031e29c05e7e273f793e2678ee2e25c963be24cbc60e236bb04e213e5e4e2041cfbe1ed7347e19f4c4be16de82fe168abf5e0f65cd2e0f595e6e0a9ae3ae0a53bbee0405ea9e03fbb9ee03f6b70e0262f33e0245020e00f8607dfdc36ebdfc83041dfb587fedf954443df613abfdf60f242df096606def5211bde7d95bede4a06fade468825de4675adde1a834ade05faadddfc2243ddf76ac5ddc4e056ddba4ae3dda306bbdd84b872dd5ebe0fdd22a136dce0cfebdca9067fdc9f585ddc79141ddc6e38d1dbf474a5dbf14eb3dba5b45bdb7f7492db567218db34d81a
  | 8, 23 => 0xed9dc1b1ed8f4ca4ed7d0348ed6964a5ed1d5fccecd3cc46ec5c414aec3a2824ec06abfdebf8a98febe24f53ebdb6968ebbbeb06eb768b55eb6a4a73eb27942aeb0bfb93eaf2bf16eae673edea9f776eea97ee80ea7be90bea52d8c3ea424883e9d490a2e9c16110e970a7a3e8ddcfc9e8071f8ce8010082e7f43b8be7b16202e71f037ae71d1baae71504e9e709f652e6f89a5ce6e72158e6e5ef06e6e32207e68a9cf5e685abd0e65be4f4e65b1678e6466259e5e4ca3ae5dfec0ce57bd6d6e578dcc9e5732ee5e4f3a8d7e4dc876ae49e66b6e4849bd2e47d89cee46f690ce46b188ee46323f1e43cabd1e3ff85ffe3f6aa71e388a56ae362a314e35a1f23
  | 8, 24 => 0xf6511857f6368a68f611ac62f60f9281f60ee649f5b1ca83f5ab69cff57f0010f5530acaf539e004f52349e4f504aaf8f5046735f4fdb0fff4f26090f4ef8027f4c530d2f4c3a77ef4a2b592f48f7245f489117ff42cba8df424de39f418e304f3b92da3f3b3a95cf39d169af37b3450f37035a1f339fe58f2f5cec0f2da43b6f2c31185f285ebb3f268d355f24a356ef1ea3c02f1d8ddadf1d1c96af1b8ca7ef15abfb8f150f215f13df291f102de84f0f592bef0dc6f23f0c095ccf07a57b0f06a2b5df059d3adf042e7e8f033c1c0f0138211efe444b9efc7662def566a9aeee05435eeaaa0bfee7ccbaaee3af862ee197f74ee03fbe9edfc43caedd4a72a
  | 8, 25 => 0xff4f6d0eff4858bbff024ea3ff00bd64fedc36b0fea6ea18fe8cda03fe82ca5bfe5e0141fe4dcbe1fdf711b3fdba7e16fd89b5aafd89a782fd03315efcfdc332fccfbcc9fcb1e6cdfc34693bfc2c68defc242765fbcae45bfbb39a88fba76a86fba742b4fb9b9b6bfb557e15faf1f502fa793df5fa77d78efa34868ff9dd918df96ec4a6f96b0172f9659a0bf92b6a14f92a919cf918fb9ff8b8c4d2f8b3ce94f89da6fef8376d7af7f0a1a8f7e65623f7c75581f6ecd2f7f6a96a58f69fa519
  | 9, 0 => 0xfc2c68def7f0a1a8f15abfb8edfc43cae9d490a2e19f4c4be168abf5dce0cfebdad83359d3b0228ad0c376f0c3948c71c0581890be5f4f32bdb6a1cfbaa03fdbb7d5b8d2afb99b13ada90f42a9fbf42ca59cde46a09f07379cdc780798ce8df490f6e87c8ebf090a8ddaf89f861f698a83675a3f7afc607d77bd8a8a74e0f48b671f69c55d2307815bf4daf05b30c4b95aaa406d58990411565fd3e152a4c00e5230208e4ee501a04e9ca1cd4962fa15461a03b1438bd9493cb0751537939dfd35959c1833b99e7d3033e9902c5f5ba42a1d8b29260afbe821ad83dc1cf21942151e2b791225d94d11ae4df00dda92540c3765b00baf37b10697c5c5
  | 10, 0 => 0x8ddaf89f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505050505050505000000000000000003333333333333333000000000000000022222222222222220000000000000000111111111111111100000000000000000f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ff00000000000000000000ffff0000ffff000000000000000000000000ffffffff
  | 0, 1 => 0xaaaa0000aaaa00000000000000000000a0a0a0a0a0a0a0a000000000000000005f5f5f5f5f5f5f5f00000000000000005555ffff5555ffff000000000000000055555555ffffffff000000000000000055555555555555550000000000000000555555550000000000000000000000005555000055550000
  | 0, 2 => 0xffff0000ffff00000000000000000000fff0fff0fff0fff00000000000000000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f00000000000000000eeeeeeeeeeeeeeee0000000000000000cccccccccccccccc0000000000000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaa00000000
  | 0, 3 => 0xf0f0f0f000000000f0f0f0f0000000000ff00ff0000000000ff00ff000000000000ffffffffffffffffffff000000000000ffff0000ffff0000ffff000000000000ffff000000000000ffff0000000000000000ffffffffffffffff0000000000000000ffffffffffff00000000000000000000ffffffff00000000
  | 0, 4 => 0xaaaaaaaa00000000aaaaaaaa000000005f5f5f5f000000005f5f5f5f000000005555555555555555555555550000000055555555000000005555555500000000555555550000000000000000000000005555000000000000555500000000000033333333333333333333333300000000333333330000000033333333
  | 0, 5 => 0xffff0000ffff0000ffff000000000000ffff000000000000ffff000000000000fff0fff000000000fff0fff000000000ff00ff0000000000ff00ff0000000000f0f0f0f000000000f0f0f0f000000000cccccccccccccccccccccccc00000000cccccccc00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 6 => 0xffffffffffffffffffffffff00000000ffffffffffffffff0000000000000000ffffffff55555555ffffffff00000000ffffffff11111111ffffffff00000000ffffffff0000ffffffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff000000000000ffffffff0000000000000000
  | 0, 7 => 0xaaaa0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000555555555555000055555555555500005555000055555555555555555555000055550000555500005555000055550000333300003333000033330000333300000f0f00000f0f00000f0f00000f0f000000ff000000ff000000ff000000ff
  | 0, 8 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff000000000000ffff0000ffff00000000000000000000ffff000000000000ffff000000000000fff00000fff00000fff00000fff00000ff000000ff000000ff000000ff000000f0f00000f0f00000f0f00000f0f00000cccc0000cccc0000cccc0000cccc
  | 0, 9 => 0xf000f000f000f000f000f000f000f0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffff00000000ffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff00000000ffff0000ffff5555ffff5555ffff0000ffff0000ffff1111ffff1111ffff0000ffff0000ffff0000ffffffffffff
  | 0, 10 => 0x3f003f003f003f003f003f003f003f0033003300330033333333333333333300330033003300330033003300330033000fffff000fffff000fffff000fffff000f000fffffffff000f000fffffffff000f000f00ff00ff000f000f00ff00ff000f000f000f000fffffffffffffffff000f000f000f000f0f0f0f0f0f0f0f0f
  | 0, 11 => 0xcc00cc00cc00cccccccccccccccccc00cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa00555555005555550055555500555555005500555555555500550055555555550055005500550055555555555555555500550055005500550055005500550055
  | 0, 12 => 0xff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff000000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff0000000000ff00ff0000000000ff000000ff000000ff000000ff000000f000f000f000f0f0f0f0f0f0f0f0f000f000f000f000f000f000f000f000f0
  | 0, 13 => 0xff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff55ff55ff55ff55ff00ff00ff00ff00ff33ff33ff33ff33ff00ff00ff00ff00ff0fff0fff0fff0fff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000
  | 0, 14 => 0x30f030f030f030f030f030f030f030f0303030303030303030303030303030300ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffff0000ffff0000ff00ffffffffff00ff00ffffffffff00ff00ffff00ff0000ff00ffff00ff0000ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ffffffffffffffffff
  | 0, 15 => 0xa0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a05ff05ff05ff05ff05ff05ff05ff05ff0555055505550555055505550555055505055555050555550505555505055555050505055555555505050505555555550505050505050505555555555555555505050505050505050505050505050505
  | 1, 0 => 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0f0f000000000f0f00000f0f00000f0f00000f0f00000f000f00ff00ff000f000f00ff00ff000f000f000f000f000f000f000f000f000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 1, 1 => 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f1f1f1f1f1f1f1f1f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 1, 2 => 0xf0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0fffffffffffffffff
  | 1, 3 => 0x101010101010101010101010101010100fff0fff0fff0fff0fff0fff0fff0fff0fff0fff000000000fff0fff000000000ff00ff00ff00ff00ff00ff00ff00ff00f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0fffff0f0fffff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0
  | 1, 4 => 0x1111333311113333111133331111333311111111ffffffff11111111ffffffff111111115555555511111111555555551111111133333333111111113333333311111111111111115555555555555555111111111111111111111111111111111111111100000000111111110000000011110000111100001111000011110000
  | 1, 5 => 0x202020202020202020202020202020201f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f151515151515151515151515151515151313131333333333131313133333333313131313131313131313131313131313115511551155115511551155115511551111ffff1111ffff1111ffff1111ffff11115555111155551111555511115555
  | 1, 6 => 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a22aa22aa22aa22aa22aa22aa22aa22aa2222aaaa2222aaaa2222aaaa2222aaaa22222222aaaaaaaa22222222aaaaaaaa2222222222222222aaaaaaaaaaaaaaaa222222222222222222222222222222222222222200000000222222220000000022220000222200002222000022220000
  | 1, 7 => 0x33333300333333003333330033333300333330303333303033333030333330303333222233332222333322223333222233330000333300003333000033330000333033303330333033303330333033303300330033003300330033003300330030f030f030f030f030f030f030f030f030303030303030303030303030303030
  | 1, 8 => 0x3333333333333333333333333333333333333333333333333333333300000000333333333333333333330000333300003333333333333333222222222222222233333333333333330000000000000000333333333333000033333333333300003333333330303030333333333030303033333333000000003333333300000000
  | 1, 9 => 0x33333333cccccccc33333333cccccccc333333333f3f3f3f333333333f3f3f3f333333333333ffff333333333333ffff3333333333333333ffffffffffffffff3333333333333333cccccccccccccccc3333333333333333777777777777777733333333333333333333ffff3333ffff333333333333333333333333ffffffff
  | 1, 10 => 0x33cc33cc33cc33cc33cc33cc33cc33cc333f333f333f333f333f333f333f333f3333ffff3333ffff3333ffff3333ffff3333cccc3333cccc3333cccc3333cccc3333777733337777333377773333777733333f3f33333f3f33333f3f33333f3f333333ff333333ff333333ff333333ff33333333ffffffff33333333ffffffff
  | 1, 11 => 0x5050505000000000505050500000000050500000505000005050000050500000444444444444444444444444444444443fff3fff3fff3fff3fff3fff3fff3fff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f003f003f003f003f003f003f003f003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33ff33ff33ff33ff33ff33ff33ff33ff
  | 1, 12 => 0x55550000000000005555000000000000555055505550555055505550555055505544554455445544554455445544554455005500550055005500550055005500545454545454545454545454545454545050f0f05050f0f05050f0f05050f0f050505050f0f0f0f050505050f0f0f0f050505050505050505050505050505050
  | 1, 13 => 0x555555554444444455555555444444445555555500000000555555550000000055555500555555005555550055555500555550505555505055555050555550505555444455554444555544445555444455550000ffff000055550000ffff00005555000055550000555500005555000055550000555500000000000000000000
  | 1, 14 => 0x5555555555555555555500005555000055555555555555555500550055005500555555555555555550505050505050505555555555555555444444444444444455555555555555550000000000000000555555555555000055555555555500005555555555005500555555555500550055555555505050505555555550505050
  | 1, 15 => 0x5555555555555555aaaaaaaaaaaaaaaa5555555555555555777777777777777755555555555555555f5f5f5f5f5f5f5f555555555555555555ff55ff55ff55ff55555555555555555555ffff5555ffff555555555555555555555555ffffffff5555555555555555555555555555555555555555555555555555555500000000
  | 2, 0 => 0x555555ff555555ff555555ff555555ff55555555ffffffff55555555ffffffff55555555aaaaaaaa55555555aaaaaaaa55555555777777775555555577777777555555555f5f5f5f555555555f5f5f5f5555555555ff55ff5555555555ff55ff555555555555ffff555555555555ffff5555555555555555ffffffffffffffff
  | 2, 1 => 0x55775577557755775577557755775577555f555f555f555f555f555f555f555f5555ffffffffffff5555ffffffffffff5555ffff5555ffff5555ffff5555ffff5555ffff000000005555ffff000000005555aaaa5555aaaa5555aaaa5555aaaa5555777755557777555577775555777755555f5f55555f5f55555f5f55555f5f
  | 2, 2 => 0x5f5f5f5f000000005f5f5f5f000000005f5f00005f5f00005f5f00005f5f00005f505f505f505f505f505f505f505f505a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5757575757575757575757575757575755ff55ff55ff55ff55ff55ff55ff55ff55ff000055ff000055ff000055ff000055aa55aa55aa55aa55aa55aa55aa55aa
  | 2, 3 => 0x77777777777777777777777777777777666666666666666666666666666666665fff5fff5fff5fff5fff5fff5fff5fff5f5fffff5f5fffff5f5fffff5f5fffff5f5f5f5fffffffff5f5f5f5fffffffff5f5f5f5f5f5f5f5fffffffffffffffff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f0000000000000000
  | 2, 4 => 0x8888888888888888888888888888888888888888888888880000000000000000888888880000000088888888000000008888000088880000888800008888000088008800880088008800880088008800808080808080808080808080808080807f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f77ff77ff77ff77ff77ff77ff77ff77ff
  | 2, 5 => 0xa0a0a0a000000000a0a0a0a000000000a0a0a000a0a0a000a0a0a000a0a0a000a0a08080a0a08080a0a08080a0a08080a0a00000a0a00000a0a00000a0a00000a0a0000000000000a0a0000000000000a000a000a000a000a000a000a000a000999999999999999999999999999999998888888888888888aaaaaaaaaaaaaaaa
  | 2, 6 => 0xa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000000a0a0a0a0a0a0a0a0a0a00000a0a00000a0a0a0a0a0a0a0a00000000000000000a0a0a0a0a0a00000a0a0a0a0a0a00000a0a0a0a0a000a000a0a0a0a0a000a000a0a0a0a080808080a0a0a0a080808080
  | 2, 7 => 0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0ffffffffa0a0a0a0ffffffffa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa
  | 2, 8 => 0xa8a8a8a888888888a8a8a8a888888888a8a8a8a800000000a8a8a8a800000000a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0a8a88888a8a88888a8a88888a8a88888a8a80000a8a80000a8a80000a8a80000a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
  | 2, 9 => 0xaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa00aa0000000000aa00aa0000000000aa000000aa000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0a8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0
  | 2, 10 => 0xaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0aaa0aaa000000000aaa0aaa000000000aaa0aa00aaa0aa00aaa0aa00aaa0aa00aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0aaa00000aaa00000aaa00000aaa00000aa88aa88aa88aa88aa88aa88aa88aa88aa55aa55aa55aa55aa55aa55aa55aa55aa22aa22aa22aa22aa22aa22aa22aa22
  | 2, 11 => 0xaaaa0000aa000000aaaa0000aa000000aaaa0000a0a00000aaaa0000a0a00000aaaa000088880000aaaa000088880000aaaa000000000000aaaa000000000000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0aaa0aaa0aa00aa00aaa0aaa0aa00aa00
  | 2, 12 => 0xaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffff0000aaaa0000ffff0000aaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa000000000000aaaa0000aaaa0000a0a00000a0a00000aaaa0000aaaa00000000000000000000
  | 2, 13 => 0xaaaa888888888888aaaa888888888888aaaa888800000000aaaa888800000000aaaa8800aaaa8800aaaa8800aaaa8800aaaa8080aaaa8080aaaa8080aaaa8080aaaa5555aaaa5555aaaa5555aaaa5555aaaa2222aaaa2222aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa00aaaaaa00aa
  | 2, 14 => 0xaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0aaaaa0a0aaaa0000aaaaa0a0aaaa0000aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0aaaaa0a000000000aaaaa0a000000000aaaaa000aaaaa000aaaaa000aaaaa000aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa0000aaaa0000aaaa8888aaaa0000aaaa8888aaaa0000
  | 2, 15 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaa0000aaaaaa00aaaa0000aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaaa00aa00aa00aaaaaa0000000000aaaaaa0000000000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaa0000
  | 3, 0 => 0xaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaa000000000000aaaaaaaa00000000a0a0a0a000000000aaaaaaaa000000000000000000000000aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa88aaaaaa88
  | 3, 1 => 0xaaaaaaaa88888888aaaaaaaa00000000aaaaaaaa88880000aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa00aa00aa
  | 3, 2 => 0xaaaaaaaaaa000000aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa00000000aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaa0a00000aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88888888
  | 3, 3 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaa00000000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaa00000000
  | 3, 4 => 0xaaaaaaaaaaaaaaaaa0a0a0a000000000aaaaaaaaaaaaaaaaa0a00000a0a00000aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0
  | 3, 5 => 0xaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa000000000000aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 3, 6 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaa88888888aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00
  | 3, 7 => 0xaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 3, 8 => 0xaaaaafafaaaaafafaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
  | 3, 9 => 0xaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000ffffaaaaffff0000ffffaaaaffff00000000aaaaffff00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaafafaaaaafafaaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 3, 10 => 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeababababababababababababababababaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaafaaafaaafaaafaaafaaafaaafaaafaaaaffffffffffffaaaaffffffffffffaaaaffffaaaaffffaaaaffffaaaaffff
  | 3, 11 => 0xafafafafafafafafaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaf00000000afafafaf00000000afafaaaaafafaaaaafafaaaaafafaaaaafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0000afaf0000afaf0000afaf0000afaaafaaafaaafaaafaaafaaafaaafaa
  | 3, 12 => 0xc0c0c0c000000000c0c0c0c000000000c0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaafafffffafafffffafafffffafafffffafafafafffffffffafafafafffffffffafafafafafafafafafafafafafafafaf
  | 3, 13 => 0xcc00cc0000000000cc00cc0000000000cc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0ccccccccccccccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000
  | 3, 14 => 0xccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0ccc0cc00ccc0cc00ccc0cc00ccc0cc00ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0ccc00000ccc00000ccc00000ccc00000cc88cc88cc88cc88cc88cc88cc88cc88cc33cc33cc33cc33cc33cc33cc33cc33cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000000000000000
  | 3, 15 => 0xcccc0000cccc0000cccccccccccccccccccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc000000000000cccc0000cccc00000000000000000000cccc0000c0c00000cccc0000c0c00000cccc000000000000cccc000000000000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 4, 0 => 0xcccc8888cccc0000cccc8888cccc0000cccc8800cccc8800cccc8800cccc8800cccc8080cccc8080cccc8080cccc8080cccc4444cccc4444cccc4444cccc4444cccc3333cccc3333cccc3333cccc3333cccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc00cccccc00cccccc00cccccc00cccccc0000cccccccccccc0000cccccccc
  | 4, 1 => 0xccccc8c8ccccc8c8ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc0000cccc0000ccccc0c0cccc0000ccccc0c0cccc0000ccccc0c0c0c0c0c0ccccc0c0c0c0c0c0ccccc000ccccc000ccccc000ccccc000cccc8888cccc8888cccc8888cccc8888cccc8888cccc8888cccc0000cccc0000
  | 4, 2 => 0xcccccccc00cc00cccccccccc00cc00cccccccccc00000000cccccccc00000000cccccccc000000000000000000000000ccccccc0ccccccc0ccccccc0ccccccc0cccccc88cccccc88cccccc88cccccc88cccccc00cccccc00cccccc00cccccc00cccccc00cccccc00cccc0000cccc0000cccccc00cccc0000cccccc00cccc0000
  | 4, 3 => 0xccccccccccc0ccc0ccccccccccc0ccc0cccccccccc00cc00cccccccccc00cc00ccccccccc8c8c8c8ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc00000000ccccccccc0c00000ccccccccc0c00000cccccccc88888888cccccccc88888888cccccccc33333333cccccccc33333333
  | 4, 4 => 0xcccccccccccccccc3333333333333333cccccccccccccccc0000000000000000cccccccccccccc00cccccccccccccc00ccccccccccccc0c0ccccccccccccc0c0cccccccccccc8888cccccccccccc8888cccccccccccc0000cccccccccccc0000cccccccccccc0000cccccccc00000000cccccccccccc0000cccc0000cccc0000
  | 4, 5 => 0xccccccccccccccccccccc0c0ccccc0c0cccccccccccccccccccc8888cccc8888cccccccccccccccccccc0000cccc0000cccccccccccccccccccc000000000000ccccccccccccccccccc0ccc0ccc0ccc0cccccccccccccccccc00cc00cc00cc00ccccccccccccccccc0c0c0c0c0c0c0c0cccccccccccccccc8888888888888888
  | 4, 6 => 0xccccccccccccccccccccccccffffffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000cccccccccccccccccccccccccc00cc00ccccccccccccccccccccccccc0c0c0c0cccccccccccccccccccccccc88888888cccccccccccccccccccccccc00000000cccccccccccccccccccccc00cccccc00
  | 4, 7 => 0xccccccccffccffccccccccccffccffcccccccccccfcfcfcfcccccccccfcfcfcfccccccccccccffffccccccccccccffffccccccccccccccccffffffffffffffffcccccccccccccccceeeeeeeeeeeeeeeeccccccccccccccccececececececececccccccccccccccccddddddddddddddddccccccccccccccccccccffffccccffff
  | 4, 8 => 0xccccffffccccccccccccffffccccccccccccffccccccffccccccffccccccffccccccfcfcccccfcfcccccfcfcccccfcfccccceeeecccceeeecccceeeecccceeeeccccddddccccddddccccddddccccddddcccccfcfcccccfcfcccccfcfcccccfcfccccccffccccccffccccccffccccccffccccccccffffffffccccccccffffffff
  | 4, 9 => 0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccccccccccccccf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fccffccffccffccffccffccffccffccffcccfcccfcccfcccfcccfcccfcccfcccfccccffffccccffffccccffffccccffffccccffffccccffffcccccccccccccccc
  | 4, 10 => 0xdddddddd55555555dddddddd55555555dddddddd00000000dddddddd00000000ddddccccddddccccddddccccddddccccdddd5555dddd5555dddd5555dddd5555dddd0000dddd0000dddd0000dddd0000dd55dd55dd55dd55dd55dd55dd55dd55dcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5
  | 4, 11 => 0xe0e00000e0e00000e0e00000e0e00000e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0dfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfddddffffddddffffddddffffddddffffddddddddffffffffddddddddffffffffdddddddddddddddddddddddddddddddddddddddddddddddd5555555555555555ddddddddccccccccddddddddcccccccc
  | 4, 12 => 0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0e0e0e0e000000000e0e0e0e000000000e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0
  | 4, 13 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaaeaeaeaea00000000eaeaeaea00000000eaeac0c0eaeac0c0eaeac0c0eaeac0c0eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeaea0000eaea0000eaea0000eaea0000
  | 4, 14 => 0xececccccccccccccececccccccccccccececa0a0ececa0a0ececa0a0ececa0a0ececa0a0cccc0000ececa0a0cccc0000ecec0000ecec0000ecec0000ecec0000ecec0000cccc0000ecec0000cccc0000ecec000000000000ecec000000000000eccceccceccceccceccceccceccceccceca0eca0eca0eca0eca0eca0eca0eca0
  | 4, 15 => 0xee00ee00ee00ee00ee00ee00ee00ee00ececececececececececececececececececececececececa0a0a0a0a0a0a0a0ecececececccecccecececececccecccececececccccccccececececccccccccececececa0a0a0a0ececececa0a0a0a0ecececec00000000ecececec00000000ececccccececccccececccccececcccc
  | 5, 0 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaeeaaeeaacc00cc00eeaaeeaacc00cc00eeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaaeeaaeeaa00000000eeaaeeaa00000000eeaacc00eeaacc00eeaacc00eeaacc00eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaeeaa0000eeaa0000eeaa0000eeaa0000
  | 5, 1 => 0xeeee0000cccc0000eeee0000cccc0000eeee0000aaaa0000eeee0000aaaa0000eeee000000000000eeee000000000000eeeceeeceeeceeeceeeceeeceeeceeeceeeaeeeaeeeaeeeaeeeaeeeaeeeaeeeaeee0eee0eee0eee0eee0eee0eee0eee0eecceecceecceecceecceecceecceecceecceecceecceecccccccccccccccccc
  | 5, 2 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaeeeeaaaacccc0000eeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeeeaaaa00000000eeeeaaaa00000000eeee0000ffff0000eeee0000ffff0000eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000aaaa0000aaaa0000
  | 5, 3 => 0xeeeeececeeeeececeeeeececeeeeececeeeeeaeaeeeeeaeaeeeeeaeaeeeeeaeaeeeee0e0eeeee0e0eeeee0e0eeeee0e0eeeecccceeeecccceeeecccceeeecccceeeecccceeeeccccaaaa0000aaaa0000eeeecccccccccccceeeecccccccccccceeeeccccaaaa0000eeeeccccaaaa0000eeeecccc00000000eeeecccc00000000
  | 5, 4 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeee00000000eeeeeeee00000000eeeeeeee00000000eeee000000000000eeeeeeee00000000aaaaaaaa00000000eeeeeecceeeeeecceeeeeecceeeeeecceeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaaeeeeee00eeeeee00eeeeee00eeeeee00
  | 5, 5 => 0xeeeeeeeeee00ee00eeeeeeeeee00ee00eeeeeeeeececececeeeeeeeeececececeeeeeeeeeaeaeaeaeeeeeeeeeaeaeaeaeeeeeeeee0e0e0e0eeeeeeeee0e0e0e0eeeeeeeecccccccceeeeeeeecccccccceeeeeeeeccccccccececececcccccccceeeeeeeecccccccccccccccccccccccceeeeeeeeccccccccaaaaaaaa00000000
  | 5, 6 => 0xeeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeeeeeecccceeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaaeeeeeeeeeeee0000eeeeeeeeeeee0000eeeeeeeeeecceecceeeeeeeeeecceecceeeeeeeeeeaaeeaaeeeeeeeeeeaaeeaa
  | 5, 7 => 0xeeeeeeeeeeeeeeeeeeeeeeee00000000eeeeeeeeeeeeeeeeeeeecccceeeecccceeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaeeeeeeeeeeeeeeeeeeee0000eeee0000eeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaaeeeeeeeeeeeeeeeeececececececececeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0
  | 5, 8 => 0xf000f00000000000f000f00000000000f0000000f0000000f0000000f0000000efefefefefefefefefefefefefefefefeeeeffffeeeeffffeeeeffffeeeeffffeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaa
  | 5, 9 => 0xf0f00000f0f000000000000000000000f0f0000000000000f0f0000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0f00ff00ff00ff00ff00ff00ff00ff00ff000f000f000f000f000f000f000f000f000f000f000f0000000000000000000
  | 5, 10 => 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0f0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f000f0f0f000f0f0f000f0f0f000f0f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000a0a00000a0a00000
  | 5, 11 => 0xf0f0f0f0c0c00000f0f0f0f0c0c00000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000a0a0a0a000000000f0f0f0f0000000000000000000000000
  | 5, 12 => 0xf0f0f0f0f0f00000f0f00000f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0f0f0c0c0c0c0e0e0e0e0c0c0c0c0
  | 5, 13 => 0xf0f0f0f0f0f0f0f05050505050505050f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f000f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f000000000
  | 5, 14 => 0xf0f0f0f0f0f0f0f0e0e0e0e000000000f0f0f0f0f0f0f0f0e0e0c0c0e0e0c0c0f0f0f0f0f0f0f0f0e0e0a0a0e0e0a0a0f0f0f0f0f0f0f0f0e0e00000e0e00000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a0a0a000000000f0f0f0f0f0f0f0f0a0a00000a0a00000
  | 5, 15 => 0xf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0000000000000f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0e0e0e0e0c0c0c0c0f0f0f0f0f0f0f0f0e0e0e0e0a0a0a0a0
  | 6, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f000f0f0f000
  | 6, 1 => 0xf0f0fffff0f0fffff0f0fffff0f0fffff0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 6, 2 => 0xf8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f55555555555555555f5f5f5f555555555f5f5f5f555555555f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0ff00ff00ff
  | 6, 3 => 0xfafa0000fafa0000fafa0000fafa0000fafa0000fafa0000aaaa0000aaaa0000faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0f0f0f0f0f0f0f0f0faaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaaaaaaaaafa00fa00fa00fa00fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 6, 4 => 0xfafafafaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaaaaaaaaaaaaaaaaafafafafa00000000fafafafa00000000fafafafa00000000aaaaaaaa00000000fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0aaaa0000aaaa0000fafaaaaafafaaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaaaaaaaaaaaaaaa
  | 6, 5 => 0xfc00fc00fc00fc00fc00fc00fc00fc00fafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0fafafafafafafafaeaeaeaeaeaeaeaeafafafafafafafafaaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaf0f0f0f0aaaaaaaa00000000
  | 6, 6 => 0xfcfcccccfcfcccccfcfcccccfcfcccccfcfc0000fcfc0000fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0fcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfccccccccccccccccccc
  | 6, 7 => 0xfcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8fcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfcccccccccececececccccccccfcfcfcfcccccccccccccccccccccccccfcfcfcfc00000000fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 6, 8 => 0xff00000000000000ff00000000000000fefefefefefefefefefefefefefefefefefefefefefefefeeeeeeeeeeeeeeeeefefefefefefefefeaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcececececececececfcfcfcfcfcfcfcfccccccccccccccccc
  | 6, 9 => 0xff00ff00000000000000000000000000ff00f000ff00f000ff00f000ff00f000ff00cc00ff00cc00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff00aa00ff000f00ff000f00ff000f00ff000f00ff0000ffff0000ffff0000ffff0000ffff000000ff000000ff000000ff000000ff000000ff0000000000000000000000
  | 6, 10 => 0xff00ff00ff000000ff00ff00ff000000ff00ff00ff000000ff00ff0000000000ff00ff00ff000000ff000000ff000000ff00ff00f000f000ff00ff00f000f000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000ff00ffff00ff0000000000ff00ff0000000000
  | 6, 11 => 0xff00ff00ff00ff00cc000000cc000000ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff000f000f000f000f00ff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff000000000000000000ff00ff00ff00f000ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff00aa00
  | 6, 12 => 0xff00ff00ff00ff00ff00aa00ff00aa00ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00ff00000000000000ff00ff00ff00ff00fc00fc00fc00fc00ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00ee00ee00ee00ee00ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00cc00cc0000000000
  | 6, 13 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00ff00ff00f000f000ff00ff00ff00ff00ff00ff00cc00cc00ff00ff00ff00ff00ff00ff00aa00aa00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff00f000ff00f000ff00ff00ff00ff00ff00cc00ff00cc00
  | 6, 14 => 0xff00fff0ff00fff0ff00fff0ff00fff0ff00ff00ffffffffff00ff00ffffffffff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00fff0fff0fff0fff0ff00ff00ff00ff00ff33ff33ff33ff33ff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ff00ffffffff
  | 6, 15 => 0xff55ff55ff55ff555555555555555555ff55ff5555555555ff55ff5555555555ff555555ff555555ff555555ff555555ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff333333333333333333ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff00ffffff00ffffff00ffffff00ffff
  | 7, 0 => 0xffaa0000ffaa0000ffaa0000ffaa0000ffaa0000ffaa0000aaaa0000aaaa0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0ffa0ffa0ff00ff00ffa0ffa0ff00ff00ff88ff88ff88ff88ff88ff88ff88ff88ff80ff80ff80ff80ff80ff80ff80ff80ff55ff55ff55ff55ff55ff55ff55ff55
  | 7, 1 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaa00000000ffaaffaa00000000ffaaffaa00000000aaaaaaaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00aaaa0000aaaa0000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa
  | 7, 2 => 0xffc0ff00ffc0ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaaeeaaeeaaeeaaeeaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaaff00ff00aaaaaaaa00000000
  | 7, 3 => 0xffccccccffccccccccccccccccccccccffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000cccc0000cccc0000ffcc0000ffcc00000000000000000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff00ff00ffc0ffc0ffc0ffc0ccc0ccc0ccc0ccc0ffc0ffc0ff00ff00ffc0ffc0ff00ff00
  | 7, 4 => 0xffccffccff00ff00ffccffccff00ff00ffccffccccccccccffccffccccccccccffccffccccccccccccccccccccccccccffccffcc00000000ffccffcc00000000ffccff00ffccff00ffccff00ffccff00ffccff00ffccff00cccc0000cccc0000ffccff00ffccff000000000000000000ffccccccffccccccffccccccffcccccc
  | 7, 5 => 0xffeeffeeffeeffeeeeeeeeeeeeeeeeeeffeeffeeffeeffeeaaaaaaaaaaaaaaaaffee0000ffee0000ffee0000ffee0000ffee0000ffee0000eeee0000eeee0000ffccffccffccffccffccffccffccffccffccffccffccffccff00ff00ff00ff00ffccffccffccffccccccccccccccccccffccffccffccffcc0000000000000000
  | 7, 6 => 0xfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff000000000fff0fff000000000fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0fff00000fff00000fff00000fff00000ffeeffeeffeeffeeffeeffeeffeeffee
  | 7, 7 => 0xfff0fff0fff0fff0fcf0fcf0fcf0fcf0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0aaa0aaa0aaa0aaa0fff0fff0fff0fff00000000000000000fff0fff0ffc0ffc0fff0fff0ffc0ffc0fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0ff00ff00ff00ff00ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 7, 8 => 0xfffc0000fffc0000fffc0000fffc0000fffafffafffafffafffafffafffafffafffafffafffafffaaaaaaaaaaaaaaaaafffafffafffafffa0000000000000000fffafffa00000000fffafffa00000000fffa0000fffa0000fffa0000fffa0000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00
  | 7, 9 => 0xffff0000aaaa0000aaaa0000aaaa0000ffff00000000ffffffff00000000ffffffff000000000000ffff000000000000ffff000000000000aaaa000000000000ffff0000000000000000000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc0000000000000000fffcfffc00000000fffcfffc00000000
  | 7, 10 => 0xffff0000ffff00000000000000000000ffff0000fff00000ffff0000fff00000ffff0000ffcc0000ffff0000ffcc0000ffff0000ff000000ffff0000ff000000ffff0000f0f00000ffff0000f0f00000ffff0000cccc0000ffff0000cccc0000ffff0000cccc0000cccc0000cccc0000ffff0000aaaa0000ffff0000aaaa0000
  | 7, 11 => 0xffff0000ffff0000ecec0000ecec0000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000cccc000000000000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000aaaa000000000000ffff0000ffff0000a0a00000a0a00000ffff0000ffff00005555000055550000ffff0000ffff00000000ffff0000ffff
  | 7, 12 => 0xffff0000ffff0000fff00000fff00000ffff0000ffff0000ff000000ff000000ffff0000ffff0000fcfc0000fcfc0000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000eeee0000eeee0000ffff0000ffff0000eeee0000cccc0000ffff0000ffff0000eeee0000aaaa0000ffff0000ffff0000eeee000000000000
  | 7, 13 => 0xffff0000ffff0000ffffffffffffffffffff0000ffff0000ffff0000ffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff000000ffff0000ffff0000ffff0000f0f00000ffff0000ffff0000ffff0000cccc0000ffff0000ffff0000ffff0000aaaa0000ffff0000ffff0000ffff000000000000
  | 7, 14 => 0xffff5555ffff55555555555555555555ffff555555555555ffff555555555555ffff3333ffff3333ffff3333ffff3333ffff0f0fffff0f0fffff0f0fffff0f0fffff00ffffff00ffffff00ffffff00ffffff00ff00ff00ffffff00ff00ff00ffffff000fffff000fffff000fffff000fffff0000ffffffffffff0000ffffffff
  | 7, 15 => 0xffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaa00000000ffffaaaa00000000ffffaaaa00000000aaaaaaaa00000000ffffaa00ffffaa00ffffaa00ffffaa00ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0ffff8888ffff8888ffff8888ffff8888ffff5555ffff5555ffff5555ffff5555
  | 8, 0 => 0xffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaaaaeeeeaaaaeeeeaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000ffffaaaaffff0000ffffaaaaffff0000ffffaaaaffff0000ffff0000ffff0000ffffaaaaffff0000aaaaaaaa00000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 8, 1 => 0xffffccccffff0000ffff0000ffff0000ffffccccffff0000cccccccc00000000ffffccccccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffcccc00000000ffffcccc00000000ffffcc00ffffcc00ffffcc00ffffcc00ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaffffaaaa
  | 8, 2 => 0xffffeeeeffffeeeeaaaaaaaaaaaaaaaaffffccccffffccccffffccccffffccccffffccccffffccccffff0000ffff0000ffffccccffffcccceeeecccceeeeccccffffccccffffccccccccccccccccccccffffccccffffccccaaaa8888aaaa8888ffffccccffffcccc0000000000000000ffffccccffff0000ffffccccffff0000
  | 8, 3 => 0xfffff0f0ffff0000fffff0f0ffff0000fffff0f0ffff0000ffff0000ffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff000000000000fffff0f000000000fffff0f000000000fffff000fffff000fffff000fffff000ffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeeeeeeeeeeeeeeeee
  | 8, 4 => 0xfffffcfcfffffcfcfffffcfcfffffcfcfffffafafffffafafffffafafffffafafffffafafffffafaaaaaaaaaaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0aaaaa0a0aaaaa0a0fffff0f0fffff0f00000000000000000
  | 8, 5 => 0xffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00ffffff00ffffff00aaaaaa00aaaaaa00ffffff00ffffff000000000000000000ffffff00ffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000ffffff00ff00ff00ffffff00ff00ff00ffffff0000000000ffffff0000000000
  | 8, 6 => 0xffffffff000000000000000000000000fffffff0fffffff0fffffff0fffffff0fffffff0fffffff00000000000000000fffffff000000000fffffff000000000ffffffccffffffccffffffccffffffccffffffaaffffffaaffffffaaffffffaaffffffaaffffffaaaaaaaaaaaaaaaaaaffffff00ffffff00ffffff00ffffff00
  | 8, 7 => 0xffffffff00000000cccccccc00000000ffffffff00000000cccc000000000000ffffffff00000000aaaaaaaa00000000ffffffff00000000aaaa000000000000ffffffff00000000a0a0a0a000000000ffffffff000000005555555500000000ffffffff0000000000ff00ff00000000ffffffff0000000000000000ffffffff
  | 8, 8 => 0xffffffff00000000fcfcfcfc00000000ffffffff00000000f0f0f0f000000000ffffffff00000000eeeeeeee00000000ffffffff00000000eeeecccc00000000ffffffff00000000eeeeaaaa00000000ffffffff00000000eeee000000000000ffffffff00000000ecececec00000000ffffffff00000000ecec000000000000
  | 8, 9 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffff0000000000ffffffff00000000fffff0f000000000ffffffff00000000ffffcccc00000000ffffffff00000000ffffaaaa00000000ffffffff00000000ffff000000000000ffffffff00000000fff0fff000000000ffffffff00000000ff00ff0000000000
  | 8, 10 => 0xffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff00ff00ffffffffff00ff00ffffffffff000f000fffffffff000f000fffffffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff0000ffffffffffff00000000ffffffffffffffffffffffff00000000ffffffff0000ffff
  | 8, 11 => 0xffffffffa0a0a0a0a0a0a0a0a0a0a0a0ffffffff88888888ffffffff88888888ffffffff5f5f5f5fffffffff5f5f5f5fffffffff55555555ffffffff55555555ffffffff555555555555555555555555ffffffff555555550000000000000000ffffffff33333333ffffffff33333333ffffffff333333333333333333333333
  | 8, 12 => 0xffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaeeeeeeeeaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaa0000000000000000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000aaaa0000aaaa0000ffffffffaa00aa00ffffffffaa00aa00ffffffffa0a0a0a0ffffffffa0a0a0a0
  | 8, 13 => 0xffffffffcccc0000ffffffffcccc0000ffffffffcccc0000ffffffff00000000ffffffffcccc0000cccc0000cccc0000ffffffffcccc0000cccc000000000000ffffffffcccc00000000000000000000ffffffffcc00cc00ffffffffcc00cc00ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaaaaaa
  | 8, 14 => 0xffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffffffccccccccffffffffccccccccffffffffccccccccffffffff00000000ffffffffcccccccceeeeeeeeccccccccffffffffccccccccececececccccccccffffffffccccccccccccccccccccccccffffffffccccccccaaaaaaaa88888888ffffffffcccccccc0000000000000000
  | 8, 15 => 0xfffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0aaaaaaaaa0a0a0a0fffffffff0f0f0f00000000000000000fffffffff0f00000fffffffff0f00000fffffffff000f000fffffffff000f000ffffffffeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeee
  | 9, 0 => 0xffffffffff00ff00aaaaaaaaaa00aa00ffffffffff00ff000000000000000000ffffffffff000000ffffffffff000000ffffffffff000000ffffffff00000000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffafafafafffffffffafafafafffffffffafafafaaaaaaaaaaaaaaaaafffffffff0f0f0f0fffffffff0f0f0f0
  | 9, 1 => 0xffffffffffccffccffffffffffccffccffffffffffccffccccccccccccccccccffffffffffccffcc0000000000000000ffffffffffaaffaaffffffffffaaffaaffffffffffaaffaaaaaaaaaaaaaaaaaaffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffffff00ff00ff00ff00ff00ff00
  | 9, 2 => 0xffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffffff0000ffff0000ffff0000ffffffffffff0000ffff000000000000ffffffffffff0000aaaaaaaaaaaa0000ffffffffffff00000000000000000000fffffffffff0fff0fffffffffff0fff0fffffffffff0fff00000000000000000
  | 9, 3 => 0xffffffffffffff000000000000000000fffffffffffff0f0fffffffffffff0f0fffffffffffff0f00000000000000000ffffffffffffccccffffffffffffccccffffffffffffcccc0000000000000000ffffffffffffaaaaffffffffffffaaaaffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffffffaaaa0000000000000000
  | 9, 4 => 0xffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff00ff00ff00ff00ffffffffffffffffff000f000f000f000fffffffffffffffff0000ffff0000ffffffffffffffffffff00000000ffffffffffffffffffffffff000000000000ffffffffffffffffffff0000000000000000ffffffffffffff00ffffffffffffff00
  | 9, 5 => 0xffffffffffffffff5555555500000000ffffffffffffffff5555000055550000ffffffffffffffff5050505050505050ffffffffffffffff3f3f3f3f3f3f3f3fffffffffffffffff3333333333333333ffffffffffffffff2222222222222222ffffffffffffffff1111111111111111ffffffffffffffff0fff0fff0fff0fff
  | 9, 6 => 0xffffffffffffffffa0a0000000000000ffffffffffffffff8888888888888888ffffffffffffffff7777777777777777ffffffffffffffff5f5f5f5f5f5f5f5fffffffffffffffff55ff55ff55ff55ffffffffffffffffff5555ffff5555ffffffffffffffffffff55555555ffffffffffffffffffffffff5555555555555555
  | 9, 7 => 0xffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaaaa000000000000ffffffffffffffffaaa0aaa0aaa0aaa0ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffa8a8a8a8a8a8a8a8ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffffa0a0a0a000000000ffffffffffffffffa0a00000a0a00000
  | 9, 8 => 0xffffffffffffffffaaaaaaaaaaaa0000ffffffffffffffffaaaaaaaaaa00aa00ffffffffffffffffaaaaaaaaa0a0a0a0ffffffffffffffffaaaaaaaa88888888ffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaaaaa00aaaaaa00ffffffffffffffffaaaaa0a0aaaaa0a0ffffffffffffffffaaaa8888aaaa8888
  | 9, 9 => 0xffffffffffffffffcccc000000000000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffcc000000cc000000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffafafafafafafafafffffffffffffffffaaaaffffaaaaffffffffffffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaaaaaaaaaa
  | 9, 10 => 0xffffffffffffffffecec0000ecec0000ffffffffffffffffecec000000000000ffffffffffffffffeaeaeaeaeaeaeaeaffffffffffffffffe0e0e0e0e0e0e0e0ffffffffffffffffddddddddddddddddffffffffffffffffccccccccccccccccffffffffffffffffcccccccc00000000ffffffffffffffffcccc0000cccc0000
  | 9, 11 => 0xffffffffffffffffeeeeeeeeaaaaaaaaffffffffffffffffeeeeeeee00000000ffffffffffffffffeeeecccceeeeccccffffffffffffffffeeeeaaaaeeeeaaaaffffffffffffffffeeee0000eeee0000ffffffffffffffffeeee000000000000ffffffffffffffffeeaaeeaaeeaaeeaaffffffffffffffffecececececececec
  | 9, 12 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffffafafafafafafafafffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f000000000fffffffffffffffff0f00000f0f00000fffffffffffffffff000f000f000f000ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffeeeeeeeecccccccc
  | 9, 13 => 0xffffffffffffffffffff0000ffff0000ffffffffffffffffffff000000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffccffccffccffccffffffffffffffffffaaffaaffaaffaaffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff0000000000ffffffffffffffffff000000ff000000
  | 9, 14 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffccccccccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffff00000000ffffffffffffffffffffff00ffffff00fffffffffffffffffffff0f0fffff0f0ffffffffffffffffffffccccffffccccffffffffffffffffffffaaaaffffaaaa
  | 9, 15 => 0xffffffffffffffffffffffffffff0000ffffffffffffffffffffffffff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x128627bed7769ed4004427aedbd832365943101f6b6f60c8d98004a189efb5cdb4150010ddf036f60c8d940046c7d0dbd831b6500128627bed7769f940046d7d0dbd831b659ad13df6b6f60c8d98004948e4dbd831b65
  | 6, 0, 0 => 0x13221bbe86dec191b300094313db7b065222f18004d289efb5b7afa44cc00250c3d7dadbd83232697f2c227bed6dec191b380092513db7b065228d98004a189eec5b7af246cc00227bed6dec191b1a460012863944f7dadbd71b00094313df1b6f5f48d9a50c4a7d0dbd8323636ce00250bed76cdbd332366001249e6b6f46c6d8453000942fb5b7b0646c0d18004a189efb5b7b064eac00227bed60c8d8db06f6
  | 6, 0, 1 => 0x94325627b6f60ca951b38009430fdf6b6f5c46d98004a189ef71b7b063fcc00250bed6a2c191b1b6600113df6b6f5f48d80d300094313df6b6f5f431da684a189efb5b7b0652ae00250bce6dec191b1b6600128649bcd6dec191b30008e50ddf436f60c6d98004a189ef8db7b063fcd2861f3ed6dec18ff185700128627b6f60c7f825300094313df6b6f5c68d980044f7daef1b7a6646cc00250c4f7dadbda1a646
  | 6, 0, 2 => 0x94325627b6f5c48d8db380094310df6b6f60c8d98004a189efb5c1b064f6c00250c4f7dadbd7aa366001285f6b0646c6d8393000924f35b7b063fc6d98004a18e5115f6b6f60cc0026a44f7dadbd76a36600128627be36dec19143000943115f6b6160c8d980044a7aedbd832361f2c00250c4f7dadbd830ac600128627c126dec18ff300094313df6bc17569f9a50c4f6dec1948a361d2e0021bbe86dec191b1b66
  | 6, 0, 3 => 0x128627bed6debe8ff34a189ef8db7b0646c3e5c0046586efa1b7b0646cc00227bd86dec191b1b660013d236bed6dec18db300094313df6b9b5e48d98004a189efb5dd3064f6c00250bed6dec18db0cf600124a27b6f60c7f8b1b00089efb5b7b06474069a50c4f7dadbd1b13622ae00250c4f7dadbd7ca36600128627bdc6dec1904b4a189ef75b7b0646c58dc004a189efb5b7b06252c00250c457dadbd832366
  | 6, 0, 4 => 0x924f35b7b0646c6d87cb80089edbd8323636c12d8004a189edbd83291492d2861e3ed6dec191b216794313df6b6f60c9ec8cbca189edbd831fe2c63a5c004a189edbd832362d6c00227bed6debb91b1b6600128627bed60c8d8a8b00094313df6aca46c6d980044a7aedbd8322d36cd34250c4f7dadbd6f9b67000fb5de3b65928d8db30009431d9f6b6f60c9e580044a7aedbd832362c6c002493cd6aec191b1b66
  | 6, 0, 5 => 0x128627bed60c9ec34b0009a5115f6b6f60c899a50c9489edbd8323636ce0021bbe86de8d8db08a6001129ebb6f60cb091b300094313df6b6f5e88d98004a189ef71b79fe114c00250bb6692b451b1b6600124a2536f60c8d8db3000943115f1b6f60c8d98004a189ef8db130646cc0021bbe86dec18db0c7600113dee36f60c7f80d300094313df6b9b60c9f980044f7dadbd832361fec00250bed6dec193d8326
  | 6, 0, 6 => 0x94313df6b6f5f48d87cb80088afb5b7b0646c0698004377d0dbd831fd36cc00250bed6dec191b18b600137a1bbed6dec191b300089eef1a4ad146c6d98004a188afb5b7b0618ec0021bb6f60c8d8db0486942fb5b7b0654a8d860380086efa1b7b0146c6d98004a189efb5e0b31584c002493cd6dec191b0f9600113df6b6f46c6d847b00094313db7b064f611d8004a189efb5dfba936cc00250c4f7dadbd8311e6
  | 6, 0, 7 => 0x128627bed6deced8330009431c5f6b6f60c8598004a187afa5b7b0646cc00250c727dadbd832a56001286223ed6dec191b3000894f5db7b0646c4d98004a189efb5b7af846cd2864a44a6dec191b1b670012861fbed6dec1955b4a189ef5db7b0651a8d9c0044a7aec191b1b60d2d28627bed6cabf11b1b670012861ebed6dec1918b000894f5db330646c6d98004a188afb5b7a36114c00250bb6762b251b1b66
  | 6, 0, 8 => 0x10ddf436f60c8d8d8b0009430f5f436f60c8d98004a16dec1949236064c002493cd6dec191b1636001129ebb6f60c8d8c2b00094313dee36f60c3558004377d0dbd8323136cc00250bed76cdbcfc136694313e213ed6dec191b380086efa1b7b063fc6d98004d08dcfb5b7b0636cc00227bbc762b251b1b6600128627bdc6dec1916b00089efb5b7b0636c32d8004a17dadbd6e23636cc0021bbed6d4c051b1b66
  | 6, 0, 9 => 0x128627b6f60c8d824b000943115f6b6f60c7f98004a1896f71b7b0646cc00227bed778dbcfc136694313dee36f60c8d874b8009290ddb7b0646c6d980049279adbd8323633cc00250c437dadbd831fe600128627bed60c6d86bb00094313e0a36f60c7f980044a7aedbd8323635ac00250c4f7dadbd7a9fe600128627b6f5a68d8db300094313df6b6f60c9f18004a188afb5b7afa46cc00250c4f7dad897d2366
  | 6, 0, 10 => 0x128627bed6de8d8a0b00094313df6b6f60c9ed80049279adbd832c246cc00250c4f7dadbd7127e6001285b7b0646c6d826b00089ef5db32fd46c6d98004a189efb5ccb0636cc001f6bbc76cdbd1b1366001285f6b6f46c6d849b000942fb5b7b064306d98004a16dec18ff166064c00250be36dec191b0326000fb5b7b0646c6d81b300094313df6b063e46d98004cf8defb5b7b0636cc00250c4f7dadbd832736
  | 6, 0, 11 => 0x1129ebb6f60c8d8db300094313dceb6f60c58da774ba89efb5b7b0646ce0021bbe86d4c191b1b6600128627bed7768d89834d094313dee36f60c7f9c004a189ef69b7b063fcd2861bbed6dec193ca36794313dee36f60c7f87cbca189efb5b7a3626c399c004a18e8fb5b7b0642cd34250c4f7c6dbd831fe7001322253d76dec191b34a1894fb5b7b065488d9c004a188afb5b7b06450c00250c4f7c6c191b0696
  | 6, 0, 12 => 0x128627b6f46c6d84c3000942fb5b7afa46c0c98004a176cec5b7a3626cc001ebb6f60c8d8db033600128627bdf6dec191b34a188afb5b7b0646c3e5c004377d0dbd832361f2d28627bd76dec193a236700128627bed6de8d88a300094313dee36f60c8b98004a17dadbd8323620ac0024936f60c8d8db04e6001249e6b6f60c8d89b3000924f358323636c1a58004a189ee19b7b063fcd2fa50c4f7d0dbd832367
  | 6, 0, 13 => 0x128627be36c2c191b300094313df6b6f5c08d98004a189efb5e0b6f4f6c00250c4f6debe91b047600128627bed5f48d834b00094313da530646c6d98004a189ef6db7b063fcc00227bbc762dbd1b136600128627b6f60c8d885300094313db7b065248d9800499924f35b7b0646cc00250c4f7c0dbd832366001286403ed6deb693db0009431ce27bed6dec198004a189ef89b7b0646cc002493cd6dec191b1856
  | 6, 0, 14 => 0x97f28627bed6dec1918b80094313df6bba5e48d98004a189edbd831fe2ccc00250c4f7c6dbd8323669430f9f6b6f60c8d8c2b80094313df0b6f60c8d98003cd6dec191b1b603ac0021bbe86dec191b16369430f5ebbcd6dec191b380094313df6b6f4f62298004a189efb5d5b064e0c00227bed6dec193d81a6001249e6b6f60c8d8ae3000943115f6b6260c8d98004bf89ef5db7b063fcc0022536f60c8d8db04c6
  | 6, 0, 15 => 0x128627b5760ca451b300094313df6b6f67899980049279adbd8323636cc0025bc4f7dadbd83236600128627bed7768d89b3000894f5db7a3636c2298004a189efb5e0ba926cc002253d76debf51b1b6600128627bac6dec191b300094313df6b6f6827a58004a189efb5d4b3536cc00250c4f7dae6da1ac26001129ebb6f60c6d863b0007d0dbd8323636c0dd8004c8924f35b7b0646cc00250bcd6aeba51b1b66
  | 6, 1, 0 => 0x1285f6bb66debc91b300094313df6b615f48d98004a17b8dbd831fe064c00250c4f7daead9aa876001286253dc6dec191b300094313df6b6f5e47e180044f7dadbd8322736cc00250c4f7daead9aac2600128627bed6de7b0db34a17dadbd832a546c3b9c004a189efb583236220c0021bbe86dec1961236600113df6b5c60c8d8db300094313df6b6f36c365a5fca189efa1b7b0646ce00250c4f7dadbd1b08d6
  | 6, 1, 1 => 0x128627bed7749991b34a189ef5db7b0651e8d9c004f492b1c9b7b0636cc0021bbe860c8d8db069600134a27be36dec1913300094313d8323636c1d1a5fca189efb5b530646ce00250c4f7dadbd7d2366001249e6b6f60c888db300094313dee3063fc1a5a50c4f7dadbd8327246ce00250c4f7dae1583271600128627bed6deb893db0009b713debb6f60c8d98004a189edbd8320336cc00250c4f758ea5b7b066
  | 6, 1, 2 => 0x9b528627bed6dec191b380094313db7b0636c351a684a189efb5b7af53fcf286253ed6dec1952a36700113df1b6f60c8d80d3000894f5db7b0646c611a6bca189efb5b7b0646ce00250c4f7c6dbd830c7600128627bed736d0d37b4d197f13df6b6f60c8d9c0044a80af5db7b0646cc0021c3ed6dec191b1b66001129ebb6f60c7f8db300086efa1b7b0646c4d98004a189efb5b7af746cc0021bbe86dec191b1626
  | 6, 1, 3 => 0x128627bed6decd555b00094313df6b6f60c9dd8004a189efb51b1b6138c00250c4f7dad85832ab694313df6b6f5f88b0db3c9492513db7b0646c6d9c004a188adbd8323608ec00250c457dac191b069600128627bed702c193f300094313daaae746c6d98004a189ed5d831fe2c6c00250c4f7c6dbd1b08a69a113debb6f60c7f8b1b80086efa1b7b0646c6158004a1882fb5b7b0646cc00250c4f7dadbd832aa6
  | 6, 1, 4 => 0x4a189efb5b7b0646c3fde50c4f7dadbd8327b1f2e00250c427dadbd832366001249e6b6f5d28d8db3000924f35b7b0636c31d8004a189efb5b7b06474c00250c4f7dadbd7b2366
  | 7, 0, 0 => 0x128627bed6dec191b0ee700128627bed6dec191b0a1700128627bed736c18ff1b6700124a27bed60c8d8db069700128627bed6dec191b187700128627bf16dec191b1b6794313df6b6f60cb091b0f3800128627c166dec1948a36700128627bed60caad1b069794313df6bd76dec193f236800131250c4f7dadbd83236700128627bed6debb11b1b67001286303ed6dec191b185700128627bed6dec18b90c7700128627c30692c1961236700128627bed6dec18db0bb7
  | 7, 0, 1 => 0x13d21bbed6dec191b1b67001285f6bba76cc191b1b6700113df6b6f60c8d8b901a700128627bed700c191b0e470012864bbcd6dec19111b67001286453ed6a0c1961236700124a27b6f60c8d8db047794313df6bc16de8d89b0f9800137250c4f7dadbd831fe700128627bed6dec191b1df7001285f6bb66dec191b156700128627b0646c61434847700128627b6f60caad1b047700128627bed6dec19011b6700128627bed60c8b4db069700128627bed6dec18a80c77
  | 7, 0, 2 => 0x128627bed706c191b185700134a50c4f7dadbd832ab70012861a3ed6dec191b1b6700128627bed73edbd831b6700128627bed6dec1916936700124a27bed6dec191b136700128627bed6dec191b1cd7001286403ed6deb68ff1b6700128627bed6dec191b144700128627bed620c191b1b6794313df6b6f60c8d8cc8f9800128627bb5692c191b1b6700128627bed782dbd1b12c700128627bed6dec191b0b4700128627b6f60c8b4db047700128627bed6dec191b1017
  | 7, 0, 3 => 0x128627bed782b251b15a700128627bed6decc91b1b6700128627bed6de8d8ec88a799128627c4a7dadbd83236800113df6bbe778dbd1b1b67001285f6b6f60c8d8e1832700137e50c4f7dadbd83236700128627bed6deb690e1b6700113df6bbc6dec191b16370012863b3ed6dec190b1b6700128627bed6dac191b1b6700128627bed60c6d85e069700128627bed6dec1950236700128624bed6dec191b1b67001286453ed76cc191b1b6700128627bed6dec18638b27
  | 7, 0, 4 => 0x128627bed718dbd83236700128627bed6f48d8db081794313df6b7d6dec191b1b6894313df6b6f60c8d8db0f9800128627bed6dec18960c7700128627bed6de8d8b908a794f28627bed6dec191b1858001285f6b6f60c3e463832700128627b6f60c6d85e047700128627bed60c8d8cf069700128627bed6dec191b135700128627bed60c6d86a8697001285f6bc15928d8db032700113e253d76dec191b1b670012863b3ed6dec18db0d0794313df6b6f60cbc91b0f98
  | 7, 0, 5 => 0x113df6b6f60c8d89b81a700128627bed6dec18fb1b6700128627b6f60c8d8cf047700128627b6f60c6d86a847700128627bed6dec1950a36700128627bed6dec191b1e2700128627bed782b24fc1b6700113df6b6f60c8d85901a700128627bed6dec189b0bc700128627bed6ded0cf49b6794313df6bd96dec191b1b68001285f6b6f60cb091b032700128627bed6de8d8db088700128627bed6de7f8f008a70013be50c4f7b8dbd83236700128627bed6d4c191b1b67
  | 7, 0, 6 => 0x12863cbed6dec1952a36700128627bed6b2c191b1b67000fb5b7b0646c3e41901a700128627bed6dec196120e700139627bed6debb51b0f9700128627bba60c8d8db047700128627b064926d834847700128627bed6dec19331fe700128627bed774c191b158700128627bed6dec19611f8700128627bed6dec189b0d57001285f6b6f60c8d81901170012864ac4f6deb9d1b1b6700128627bed6dec194e0c77001285f6b6f60c8d8d403279dd28627bed6dec19161b68
  | 7, 0, 7 => 0x128627bed772c191b1b6700128627bed774c191b136700128627bed77cdbd1b185700128627bed77ed851b1b6700113df6bbc6deb451b1b6700136250c4f7dadbd83236700132227bed6dec18ff01a700128627bed770dbd1b136700128627bdc6dec18ff1b6700113df6b6f60c8d89601a70012861834960c8d8db032700128627bed6dec19029b6700128627bed6dec191b15f70012fe27bed6dec191b1a27001285f6b6f60ca1d1b032794313df6b6f60c8d8db0f78
  | 7, 0, 8 => 0x128627bed6c2c191b0f9700128627bed6dec192da36700128627b6f60c8d8bf847700128627bed6dec195ea36700132250c4f7dadbd7f236700128627bed6dec1960a36700128627b6f60c9249b047700128627bed6de8d8db086700113df6b6f60ca711b01a700128627c166dec18ff0f9700128627bed6de8d85908a700128627bed60c8d897869700128627bed6dec191b0ae700128627bed60c8d8bf86970012862f3ed6dec191b185700128627bed6dec191b0ed7
  | 7, 0, 9 => 0x128627bed6dec191b10c700128627bed6dec191b1c470012863944f7dadbd830f9700132250c4f7dadbcff08a700113df6b6f60cb089381a700128627bb16dec191b0f9700128627bd76dec1948a36700128627bed6dec191b1ba794313df6b6f60c8d8db113800128627bed6de8d89608a700128627bed6dec191b0e1700128627bed6dec18ff0a27001285f6b6f46c3e445032700128627bed6dec191b19a7001285f6b936dec191b032700128627b6f60c8d8978477
  | 7, 0, 10 => 0x128627bed782b951b1b6700128627bed6decd51b0f9700128627bed6dec19528c7794313df6b9b60c8d8db0c7800128627bed6dec191b03c700128627bed6dec191b188700128627bed6dec190e163700128627bed6dec191b104700128627bed6dea711b08a700124a27bed6dec191b185700128627c026dec191b185700138250c4f7dadbd83236700128627bed6dec195b1fe794313debbcd6dec191b1368001285f6bc176cb251b1b670012863b3ed6dec1953a167
  | 7, 0, 11 => 0x94313df6b6f60c8d8db0258001285f6b6f60c8d8ad032700128627bed6dec191b131700128627bed6aec19111b679dd28627be86dec191b1b680012861ebed79adbd8323679dd28627bed6dec191b1ac800128627bed71cdbd8323670012ae27bed6dec18db0c3700128627bed6dec191b005700128636c4f7dadbd831b6794313df6b6f60ca9d1b0f9800128627bed6ded0d832ab7001285f6bb66dec1961236700127627bed6dec191b1b6700128627bed6dec19169857
  | 7, 0, 12 => 0x128627bed6dec194a236700128627bed6dec18fc15a700128627bb36deb451b1b6700113df6b6f60ca951b01a79c328627bed6dec191b0f9800132250c457dadbd83236700132250c4f7dad89832367001285f6b6f60c8d8e2832700128627bed6dec191b19d700128627bed6dec19179b6700128627bed6dec1924963700128627bb16dec191b153700130e50bed6dec191b032700128627b6f60c8d8e4847700128627bed6ccc1961236700128627bed6deb089388a7
  | 7, 0, 13 => 0x128627bed6dec194ea36700128627bed6dec18c28d5700128627bed6decd51b142794313df6b6f60cb08ff0f9800128627c057dadbd830c7700128627bed7b8dbd831fe700113df6b6f60c848db01a700128627bed6deba4ff1b6700128627bed60c3e463869700128627b6f60c8d8db02f700128627bed6dec18db0c8700128627bed6dec191a1b67001285f6b6f60c838db032700132250bed60c8d8348327001285f6b6f60c7e0db032700128627bed6dec18c28bc7
  | 7, 0, 14 => 0x128627bed60c8d8d4069700128627bed774c191b1857001285f6b6f60c8d874832700128627bed6dec191b0b6700128627bed6dec191b05d70012664944f7dadbd83236794313df6b6f60c8d89b0e9894313df6ba86dec18ff1b6800128627bed77edbd1b1b6700128627b6f60c3e463847700128627bed6dec1937236700128627bc15928d8db047700128627bed60cb091b069794316e27bed6dec191b1b6894313df6b6f60c9f91b119800132250b6f60c8d8238327
  | 7, 0, 15 => 0x113e02bed6dec191b01a700128627bed6dec191b1a3700128627bed60ca1d1b069700128627bed6dec191b1b4700113df6b0646c3e43481a700128627bed6e6c191b1b6700128627bed6dec18d88c7700128627bed6228d8db060700128627b6f60cb091b047700128627bed782b251b136700128627bed60c8d834811700128627bed6dea951b08a79a128627bed6dec19611fe800128627bed6dec191b143700113df6b6f60c7f8db01a794313df6b6f60c8d89b1128
  | 7, 1, 0 => 0x128627c3060c8d8db07570013aa27bed60c8d8db070700128627bed6debf91b1b6700128627bed6debf4ff1b6700128627bed6dec190a1b6700128627bed6dec191b179700128627b6f60c8d823811700128627bed6dec191b0f9700128627b6f60c8d8d4047700128627bed6de848db08a700113df6b6f60c8c4db01a700128627b6f60c8d89d847700128627bed6dec191b16a794313df6b6f60c8d89b121800128627b6f60c924c284770010ddf6be86dec191b1b67
  | 7, 1, 1 => 0x113df6b6f60c8d8d881a794313df6b6f60c8d89b119800128627bed756c18fc1b6700128627bed6dec1960231700128627b6f60c74063847794313e1236f5a28d8db0f9800128627bed60c8d8db082700128627bed6ded15832367001285f6b6f60c800db032794313df6b6f60c8d8db026800128627bed6dec19169ad700128627b6f60ca1d1b047794313df6b6f60caad1b0a4800113db7b0646c3e42381a700128627bed70ac191b14e700128627bed7b2dbd832367
  | 7, 1, 2 => 0x94313df6b6f60c8d89b0f3800128627bed6dec6983236700128627c057dadbd1b08a700128627bed46c4d834860700128627b6f60cb111b047700128627bed46c3e445069700000250c4f7b8dbd831fe694313debbcd6dec191b185800128627bed726c191b069700128627bed6dec191b0f7700128627c30692c191b1367001285f6bb66dec191b15a700128627bed6de7f8db08a79e92864ac4f6dec191b1b68001285f6b6f60c8d88c832700128627bed6dec18db0c67
  | 7, 1, 3 => 0x943129f6b6f60c8d8db0f9800128627bed6dec191b191700128627b6f60c6d86a8bc700113db7b0646c7402381a700128627b6f46c3e445047700128627b936dec191b047700128627b6f60c8d8e7847700128627bed6de8d8db08c7001285f6b6660c8d8db03279a328627bed6dec18ff1b68001285f6bb66dec18fc1b670012864535060c8d8db047700128627bed6dec191b1537001286343ed6dec18ff185700128627bed6dec191b1d0700128627bed6de8c4db08a7
  | 7, 1, 4 => 0x13be27bd76dec18ff1b6700128627bed5a48d8db069700128627bed6de8d8d888a7001285f6b6f60c9f91b03270013aa27bed77cd6d1b1b6700113df6bc1778b251b1b67001286453ed6a0c191b13670013aa27bed6b6c191b163700128627bed6dec191b13d700128627bed6de8d8db061794313df6ba96dec18db0f9800113df6b6f60c7a8db01a700128627bed6dec191b142700128627bed6deb88db0c7794313df6b6f60c8d8ca8f9800128627bed6dec191b0357
  | 7, 1, 5 => 0x128627bed722c191b14c700128638c4f7dadbd83236700128627bed60c8d8ad069797f28627bed6dec191b08a80013be27c057aedbd83236700128627bed6dec18638c4700113df6bbc6dec1961236700128627bed6dec1941a36700128622bed6dec191b1b67001285f6b6f60c8d89c832700128627bed6dec191b113700128627bed6dec191b14a700128627bed6c4c191b1b670000021bbe86dec191b1b6600139627bed6de8d8db090700128627bed6dec18638af7
  | 7, 1, 6 => 0x128627bed60c7e0db0697001285b7b0646c6d823832700128627bed6dec04ff1b6700128627b6f60c8d8ad047700128627bed6de8d8db050700128627bed6dec191b0f1794325a27bed6dec191b136800128627b6f46c7404504770012864bbcd6deba51b1b6700128627bed60c8d8e2869700113df6b6f5c48d8db01a794313e1cbed6dec191b1b6800130e50c4f7dac191b06970012864bbcd6dec18db0c77001285f6b0646c6d834832700128627bed78adbd832367
  | 7, 1, 7 => 0x128627bed6dec05189b6794313df6b6f60c8d8db097894313df6ba16dec18ff1b6800128627bed6dec191e9b670013d232c377dadbd83236794313df6b6f60c8d8c291280012864ac4f6dec18ff1b6700128627bed72ec191b1b6794313df6b6f60c888db0f9800128627bed60c8d8b4069794313df6b6f60c8d8c28e9800128627b6f60c8d8e2847700128627bed60c838db069700128627bed6dec1978a36700130e50c4f6dec191b047794313df6b6f60c8d8b19008
  | 7, 1, 8 => 0x128627bed60c8d87486970012ee50c4f7dadbd83236700128627bb16deb691b1b6700128627c1e6dec191b1b6700128627bed6dec191b1ae700128627b6f60c838db047700125de6b6f60c8d8db01a700128627bed6dec191b025700128627c166dec194b9fe700128627c147dadbd83236700132250c4f60c8d834847700128627b6f60c7e0db047700128627bed6dec194a9fe700128627bed6dec191b1d67001285f6b6f60c8d89b032700128627bed782b251b1857
  | 7, 1, 9 => 0x1285f6b6f60c58c63832794313df6b6f60c8d8db1088001285f6b6f60c8d8830ee794313df6b6f60c8d8c2919800128627b6f60c8d874847700128627bed6d0c191b1b6700128627bed6dec191b180700128627c086dec1948a367001285f6b6f60ca451b032700128627bed6dec19159b6700128627bed6dec051b1b1700132227bed6dec191b1a2700128627bed6dec1907136700128642bed6a0c191b1b6794313df6b6f60c8d8db118800128627bed6dec18fc1367
  | 7, 1, 10 => 0x128627bed6dec192d0c7700128627bed6dec191b197700128627be86dec18db0c7794313df6b6f60c8d8c28f3800128627bed6ded0cdb0db700128627bed6dec191b1697001285f6b6f60c8d8c8032700128627bed6dec186380a70012864bbcd6de8d8db08a794319627bed6dec191b0f9800128627bed6dec191a9b670012862dc4f7dadbd83236700128627c30692c191b18579df28627bed6dec1952a36800128627bed6fedbd83236700128627c086dec18b18c77
  | 7, 1, 11 => 0x128627bed6dec196121c700113e0436f60c8d8b181a700128627bed6dec19231b67001286453ed6a0c191b1857000fb5b7b0646c58c1901a700113df6bbc6dec191b15a700139627bed6debb51b163794313e1ebed7aedbd832368001285f6bb660c8d8db069700128627bed6dec1938236700128627bed60c8d88c86970012c250c4f7dadbd830c7794313df6b6f60c8d8b189e894313df6b6f60c9991b0ae800128627bed6dec191b1ab70013225844f7dadbd832367
  | 7, 1, 12 => 0x1285f6b6f60c8d89d032700128627bed764dbd1b1b6700113df436f60c8d8db01a700128627bc26dec191b1b6700128627c246deb451b0f9700138650c4f7dad89832367001285f836f60c8d8db02e7001285db36f60c8d8db047700113df6b6f60c8d80d00a700113df6b6f60c8d8db01d700128627b6f60c8d88c847700128627bed6dec191b130700128627bed6dec18ff1727943171f6b6f60c8d8db0ee800128627bed6dec19069b67000fb5de36f60c8d8db0327
  | 7, 1, 13 => 0x128627bed6dec1961249700128627bed6dec191b0de700128627bed60c9f91b069700128627b6660c8d8db047700128627c076dec191b1637001285f6bb66dec191b136700128627c166dec18ff163700128627b6f60c7f8db03a70012c227bed6dec191b01a700128627bed6f8c18db0ba70012c650c4f7dadbd83236700128627bed6dec192f236700128627c246deb451b179700113df6bbc6dec18fc1b6700138650c457dadbd83236700113df6b6f60c9691b01a7
  | 7, 1, 14 => 0x128627bed6deba11b1b6700128627b6f60c9f91b047700128627c086de8d8b188a7001285f6b6f46c58c45032700128627bed6ccc191b136700128627bed6dec191b1c070012ca50c4f7dadbd832367001285f6b6f60c8d8b3032794313df6b9b60c8d8db0f9800128627bed6debc96d236700128627bed6c2c191b163700128627bed6dec191b1c87001285f6b6f60c8fcdb032700128627bed6c0c191b1b6700132250c4f7daef9b7a36700113df6b6f36c31c4501a7
  | 7, 1, 15 => 0x128627bed6de9691b08a7001285f6b6f60c8d8c2832700128627bed6dec191b19b700128627be86de8d8db08a700128627bed60c8d89f06970012863944f7dadbd83163700128627bed752dbd830f9700128627bed6dec193d92f7001286253ed6dec191b0f9700128627bed6dec195d236700128627bb16dec191b163700128627bed6de8d84500a700113df6b6f60c824db01a700128627bed6eac191b1b6794313dfc36f60c8d8db0e9800128627bed736d0cf49b67
  | 7, 2, 0 => 0x128627bed6dec18fc185794313df6b6f60c7f89b0f9800128627bed6dec1962249700128627bed6decd51b163794313debbcd6dec191b15c800128627bf46de8d8db083700128627bed6aeba51b1b67943201f6b6f5b48d8db0f9800128627bed6dec194ba36700128627c036dec191b15c700128627b0646c6d834847700128627bed6dec191b0a970012c250c4f7dadbd1b08a700128627bed6aec18db0c7700128627bed6dec191b008700128627bed6dec18ff0b27
  | 7, 2, 1 => 0x134a50c457dadbd83236700128627bc1692b451b1b6700128627bed6dec191b14770013224944f7dadbd83236700128627bed6dec191b170700128627bed6dec18ff12c700128627bed60c8d89b069700128627bed702c191b1367001285f6b6f60c7f87c832700128627bed756c18f88f9700128627bed6dec1907185700128627bed6dec191b010794313df6b6f60c8d88f8b2800000250c457dadbd8323660012864bc4f6dec1948a36700128627bed5928d8db04f7
  | 7, 2, 2 => 0x128627bed6dec18a00c7700128627bed6debc91b1e97000fb5de3b66dec191b1b6700128627bed706c191b1b67001286403ed6de8d8db094700128627b6f60c8d89b047700113df6b5760c8d8db01a79a128627bed6dec18ff136800128627bed6dec191b106700128627bed6de824db08a700128627b6f60c8d8e5847700128627bed6dec191b0a0794319627bed6dec191b025800128627bed74adbd831b6700132250c4f7dadbd8322d700128627bed6dec19301fe7
  | 7, 2, 3 => 0x128627bed6dec194ca36700128627c106dec18ff1b6794313e1bbed6dec1952a36800128627b6f60ca451b047700128627bed6dec1940a3670012862cbed6dec18db0c0700128627bed6de8d8ec08a700128627bed60c58c638697001285f6b6f60c870db032700128627b7860c8d8db042700128627bed6dec5d1b1b670013a627bed6b6c191b1b6700128627bed6dec19110f9700128627bed60ca451b069794313df6bd76c2c191b1b6800128627bed6dec194e1fe7
  | 7, 2, 4 => 0x94313df6bd76decd51b1b6800128634bed6deb691b1b6700128627b6f60c91cdb0477001286373ed6dec18ff1b6700128627bed6ae8d8db08a700128627bed6dec191b116700128627bed6dec1929236700128627b6f60c58c63847700128627be86dec051b1b670012ea50c4f7dadbd83236794313df6b6f60c9991b0f980012fe50bed6dec191b032700128627bed60c8d8c8069700113df6b6f60c8d80d00e7001285f6b6f60c9bd1b032700132250c4f7dadbd830bc7
  | 7, 2, 5 => 0x1285f6bb66dec191b18570013aa27bed6b6c1961236700128627bed6dec1945a36700113df6b0646c58c3481a700128627bed6dec191b108700113df6b6f60c8d8db016700134227bed6dec19131b6700128627bed6dec191b117700132e50c4f7dadbd1b08a794313df6b6f60cb091b0c0800128627bed6dec186a8b5700128627b6f60c8d8c804779a513df6b6f60c898db0f9800128627b6f61c8d8db0477001285f6b6f60c924db032700132250c4f7dadbd830d57
  | 7, 2, 6 => 0x113db7b0646c58c2381a700132a50c4f6dec191b04770012864ac4f6dec191b19c700128627c2b692c191b1b6700128627bed6dec18db0c5700128627bed60c8d8db06d700128627bed77cdbd1b1b6700128627bed6deccd1b1b6700128627bf360c8d8db062700128631bed6dec191b185700128627bed6dec191b163700132250c4f7daee983236700128627bed6dec191b1b87001285f6b6f60c8d8d6832700128627bed60c8d8ea069700113df6bbc60c8d8db0697
  | 7, 2, 7 => 0x94313df6b6f60c8d8cc902800137a50c4f7dadbd83236700113df6bbc6dec191b136700128627bed728d85832367001285f6b9660c8d8a7032700128627bed6dec19529fe794313e1bbed6dec19189b6800128627bed6dec18770c7700132250c4f6dec1924847700128627bd76dec18ff163700128627bed75cdbd83236797528627bed79adbd83236800113dde36f60c8d8db047700128627bed6ccc191b185700128627bed6dec1968236700128627b6f60c8d8db0487
  | 7, 2, 8 => 0x128627bfb6dec191b163700128626bed6dec191b1b6700128627bb16dec18fa1b6700128627bed6dec1947236794313df6b6f60c7f8c28f9800128627bed6dec19061b6700128627bd56dec191b1b6700128627bed6dec192d0dd794313df6b6f60cb091b10080013d21bbed6dec18db0c7794313df6b6f60cad91b0f9800128627bed6dec191b154700113df6b6f5da8d8db003700128627bed46c58c4506970012862e3ed6dec191b0ee700128627bed6dec18fb9b67
  | 7, 2, 9 => 0x124a27bed6dec191b1b6700128627c026dec191b1b6700128627b6f60c8d8db054700113df6b6f60c8d87701a70013aa27bed726d6d83236794313df6b6f60c8d8ad10e8001285f6b6f65c8d89b032794313df6b6f60c8d880011800128627b6f46c58c45047700128627bed60c8d8c2869700128627bed6dec1955a36700128627be86dec18fe9b6799128627bd779adbd8323689430ddf6b6f60c8d90b185800128627bed6debc968a3670012fa50c4f7dadbd832367
  | 7, 2, 10 => 0x97d28627bed79adbd83236800128627b6f60c7f87c847700128627be46dec18ff1b6700128627bed6debad1b1b6794313df6b6f60c7f8db11f800128627c057dadbd831fe700128627bf86dec191b0e9700128627bed6dec192e236700128627bed60c7f87c869794313df6b6f60c8d8db10289df28627be86dec191b1b6800128627bed736c191b0f9700128627b6f60c8d8c2847794313df6b9c6dec191b1b6800128627bed6dec19169b679a128627bed6dec18ff1858
  | 7, 2, 11 => 0x128627bed6dec18ff1b1700128627bed6dec18db0bc700128627bed6dec193f22670011d9f6b6f60c858db01a700128627bed6de808db08a7001286403ed6deb691b0f9700128627bed7b4dbd83236700128627bed6de8d87708a700128627bed6deb851b1b6700128627bed6dec1955925700128627bed6dec1954985794313df6bdc6dec191b0f9800113df6b6f60c31c5901a7001285f6b6f60cb0863832794313df6b6f5d28d8db0f9800128627bed6d4c18db0c77
  | 7, 2, 12 => 0x128627bed6dec19189b1700128627bed782d8d1b1b6700128627bed6dec191b07f700128627bed6ccc191b1ad70013d21bbed6de8d8db08a7001285f6b6f60c8d8b3832794313df6b6f60cb091b09e800128627bed60c870db069794313e1bbed6deb891b1b680013a9f6b5b60c8d8db0327001285f6b6f60c8d8e1032794313df6b6f60c8d89b11d80012864544f7daf051b136700128627bed72cd7983236700128627bed6de8d8ef88a796128627bed6dec18ff1b68
  | 7, 2, 13 => 0x99128627bed6dec191b112800128627b6f60c7f8e8047700128627bed6dec191b1567001285f6b6f60c8d8ae032700128627b6f60c870db047799128627bed6dec191b0e9800113df6b6f6867a4db01a7000fb5b7b065848d81901a700139627bed6debb561236794313df6b6f60c8d8db0e6800113df6b6a60c8d8db01a70012fe50c4f7dac191b069700128627bed60c8d8a7058700128627bed60c9bd1b069700128627bed6dec191b19e700128627bed6dec18db0d57
  | 7, 2, 14 => 0x128627bed6dec1947a36700128627bed6dec190e13670012863b3ed6de858db08a7000fb5b7b0646c0c80d011794313df6b6f5fa8d8db0f980012fe50c4f6dec191b047700128627bed6dec191b178700128627b6f60c9bd1b047700139627bed6debb51b1a8700128627bed774c191b1b6700128627bed60c924db069700128627bed6dec1934236700132250c4f7daf0564a36700128627bad6dec1961236700128627bed6de31c5908a700128627bed6dec193c2367
  | 7, 2, 15 => 0x128627bed6dec18860c77001285f6b6f5848d845032700128627bed6d48d8db08a700128627bed6c2c1961236700128627bc1762b251b1b6700128627bed46c6d89f869700132250c4b7dadbd83236700113df6bbc6dec191b1857001286343ed6dec1952a36700128627bed6dec18fa1b6700128627b6f60c924db047700128627bed60c8d8d6869700128627bed6dec192ea36700128627bed728dbd83236700128627c166dec19611fe700128627bed6dec195c2367
  | 7, 3, 0 => 0x128627bed6dec191b12f7001285f6b6f60ca5cff032700128627bb16dec1961236700132250c4f860d2583236700128627bed6dec185e0b0700134a27bed6dec19130f9700124a27bcd6dec191b1b6700128627bed6dec191b17f700128627bed6dec1929a36794313df6b6f46c4d87c8e0899128627bed6dec191b119800128627b6f60c8d8d6847700128627bed6dec191b0a7700128627bed6deb88ff1b670012861ebed6dec191b032700128627bed6dec19249367
  | 7, 3, 1 => 0x12864bbcd6dec18ff1b670013d24ac376dec191b1b6700128627bed6decd56123679431b627bed6dec191b1b6894313df6b6f60c7f8db024894313df6b6f6268d8db0f9800128627b9660c8d8a7047700113df6b6f60c8d8dd01a7001285f6b6f60c8d8f0032799128627bed6dec191b0f380013d21bbed6dec051b1b6794313df6b6f60ca951b0c7894313debbcd6dec191b1b680012863944f7dadbd832c27001285f6b6f60c8d87003279431a1f6b6f60c8d8c28f98
  | 7, 3, 2 => 0x128627bed6decd543a3670012863a44f7dadbd83236700128627bed6dec193f1e9700128627bed60c8d8db066700128627bed6dec191b9b6700128627bed6dec194da36700128627bed6dece9831b67001285f6b6f60c71463832700132250c8a7dad4183236700128627c246deb451b163700128627bed65c8d89b069700128627bed736d0d1b1b6700128627bed6dec191b12b700128627bed70cdbd83236700113df6b6f60c8d88601a700128627bed6de9311b1b67
  | 7, 3, 3 => 0x128627bed6de8d8db091700128627bed6d4c051b1b67001395f6b6f5da8d8db032700128627bed6deca183236794313df6b6f6028d8db0f9800128627bed6dec18db021700128631bed6dec191b15c700128627bed6de8d8db085700128627bed6dec191b1c9700128627bed6dec192ca36794313df6b6f60c8d8db10f800128627bed6dec051b135794313e1bbe86dec191b1b6800128627bed6dec19211b6794313df6b6f60c8d8db0a5800128627b6f65c8d89b0477
  | 7, 3, 4 => 0x128627bed6dec191b102700128627bed6dec19101b6700128627c2d7dadbd83236794313df6bc16de8d89b119800128627bed77cea5b79b6796b28627bed6dec191b1b6800128627bed752dbd83163700128627bed6dec1965a36700128627bed6dec191b1de794325627b6f60c8d8db0f9800128627bed70ac191b12a7001286253ed6dec191b163700128627bed60cb0863869700128627bed6de8d88608a794313df6b6f60c8c4db0c78000fb5b7b0646c7141901a7
  | 7, 3, 5 => 0x128627bed782b251b1b6700128627c086dec18ff163700128627bed6dec191b1db7001285f6b6f60c7f8b1832700128627bed756c18f89637001285f6b6f656c191b032700128627bed6dec18d18c7794313df6b6f60c8d8db112894313df6b6f60c8d8db0f0800132250bed6dec191b032700128627bed6dec191b1c3700128627bed6dec1949a3670012860b36f60c7f8db032794313df6b6f60c8d8db0e9800128627bed6dec191b194700128627b6f60cb08638477
  | 7, 3, 6 => 0x132250c4f7dadbd831f8700128627bed6dec191b1e3700128627bed60c8d8ae06970012a650c4f7dadbd83236700128627bed6deba51b0f970013aa27b5b60c8d8db047700113df6b065848d83481a700128627bed6dec18ff00a700128627bed6dec18bc8c77001285f6b6160c8d8db032700128627bed6dec19109b6700128627bed77cdbd1b1597001285f6b6f5b48d8db01f700128627bed6dec187c8c7700128627bed6dec190e185700128627bed6dec18b50c77
  | 7, 3, 7 => 0x1286393ed6dec18db032700128625bed6dec191b1b670013aa27bed6b6c191b136700113df6b0646c1a40d01170012c250c4f7dadbd831fe700128627bed6dec1962a367001285d8b6f60c8d8db032700128627bb16dec191b15a700128627bed6dec1961236700128627bed6dec192d1fe700128627be86dec18ff1b67001285f6b6f46c71445032700132250c4f7dadbd8320e794313df6b6f60c8d8db0fe894313df6b6f60c8d8db07c894313df6b6f60c8d8db1218
  | 7, 3, 8 => 0x1286453ed6a0c191b199700128627bed6dec193d936700128627bed760c193fa36700128627bed6dec191b011700128627bed6ded1933236700128627be86dec19189b6700128627bed6dec1911163700128627bed6dec191b004700128627bed6dec191b1a8700128627bed6dec191b13b700128627bed6dec1924985700128627bed6deb7cff1b6700128627b6f60c8d8ae047700128627bed6ded0d33236700113df6b7360c8d8db01a700113db7b065848d82381a7
  | 7, 3, 9 => 0x128627bed6dec191b0e6700128627bed6dec191b0e3700113df6b6f60c8d8bc81a700128627c30692c191b1b67001285f6b6f66a8d8db032700128627bed6dec191b145700113db7b0646c11c0d011700128627bdc6dec191b1fe700128627bed6dec1943a36700128627bed736b691b1b6700128627bb16dec18fc1b6700113df6b6f60c8d87c81a7001286253ed6dec19169b6700128627bed782dbd1b14a700128627bed6bac191b1b6794313df6b6f60c8d8db1198
  | 7, 3, 10 => 0x128627bed60c8d870069794313df6b6f60ca9d1b0a5800128627bed60ca5cff069700128627bed6debf51b0f9700128627bed6decd4fc1b6794313df6b6f60c8d8b90f9800130e27bed6dec191b182794313df6b6f60c8d8db0f3800128627be86dec191b1b17001285f6bba6a0c191b1b6700128627c3d7dac191b069700128627bed5848d845069799128627bed6dec191b06e800134e50c4f7dadbd83236700128627bed6dec18e80c770012862abed60c8d8db0637
  | 7, 3, 11 => 0x128627b6f60c8d870047700128627bed6de8d87c88a700128627bed726dbd83236700128627bed6dec18a50c7700128627bed6dec191b1cf700128627b6f60ca5cff047700128627bed60c8d8f00697001286453ed6a0c191b1b6700128627bed6dec1941236700128627bed6dec191b1dc700128627c3d6dec191b047794313df6b6f60c8d89b100800128627b6f5848d845047700113df6b6f3fc6d84501a700128627bed6dec1962236794313df6b6f5c48d8db0c78
  | 7, 3, 12 => 0x9a113df6bd76dec18ff1b6800132250bed76cdbd83236700128627b6f60c8d8f00477001285f6b6f60c8d8cc832700128627bed6dec191b0077001285f6b0636c31c34832700124a27bed6dec19111b6794313def3cd6dec191b1b6800128627bed6deb9161236700128627bed6dec194f20e700128627bed6de8d8bc88a700128627bed6de8d89b0607001285f6b6f61a8d8db02b700128627bf96dec18ff1b67001285f6bc16de8d89b032700113df6b6f60c8d8e801a7
  | 7, 3, 13 => 0x94313df6b6f60c8d8db0fc800128627bed756cd51b1b679dd28627bed6dec191b163800128627bed752c18f89b6700128627bed6deb491b1b6700113df6b6f60c8d8a501a700132250c4f7dad9983236700128627bed696c191b1b67001285b7b0636c31c23832700128627c0c7dadbd831b6700128627bed6dec18938a2700128627bed6decfd83236700128627bed6aec18ff1b6700128627bed782dbcfc136700128627bed6dec2d1b1b6700128627bed6dec194b2367
  | 7, 3, 14 => 0x128627bed6dec19610b2700139627bed5da8d8db06970012e650c4f7dadbd83236700128627bed6de8d8e808a794313df6b6f60c8d8db0dc80012864bc4f6dec18ff1637001285f6b6f60cbc91b0327001285f6b6f60c4d863832700128627c246de8d8db09970013be27bd76dec191b0f97001285db3b16dec191b1b67001286253d76dec191b1b6794313df6b6f60c8d8db0f4800128627bed6dec8183236700128627bed6dec4d1b0f9794313df6b6f60c8d87c8b28
  | 7, 3, 15 => 0x128627bed720dbd83236700128627bed6dec191b1c5700128627bed6dec191b189794313df6b6f628c191b1b6800130e50c4f7dadbd83236700113df6b7460c8d8db0157001285f6b6f60c8d8db032700128627bed6dec18db0cd700128627bed6dec193b236700128627bed6dec151b1b6700128627bed6dec191b15a700128627bed6deb6933236700128645c4f7dadbd83236700133e27bed6dec191b1b6700128627bed6dec191b1bf7000fb58323636c1a41901a7
  | 7, 4, 0 => 0x128df6b6f60c8d8db030700128627bed736c191b163700132250c4f7dac191b069700128627bed6dec18fc1b6700128627c3a7dadbd83236700128627bed6dec191119e700128627c1660c7f8db069700128627bed6dec191b0a5794313df6b6f60c8d89b09e899128627bed6dec18ff0f980012b650c4f7dadbd83236700132227bed6dec18d10c7700128627bed6dec191b1b77000dbd8323636c11c1901a700139627b6f5da8d8db047794313df6b6f60c8d8960f98
  | 7, 4, 1 => 0x9a132250c4f7dadbd831fe800132250c4f7dadbd81236794313df6b6f60ca711b0f98000fb5b7b0646c4d81901a700139627bed6debb51b136700128627bed6dec051b0f9700128627bed6dec191b16870013aa27bed6b6c191b185700128627bed60c7f8b1869700128627bed6de8d8a508a700128627bed6dec192c236700128627bed6dec191b17c700128627bed6dec19121b6700128627bed656c191b069700128627bed6dec19071b6700128627bed782ead1b1367
  | 7, 4, 2 => 0x128627c166dec18ff136700128627bed6dec19119b670012863944f7dac18db0697001285f6bc176cdbd1b136700128627b6160c8d8db047700128627bb160c8d8db069794313df6b6f60c7f8db10c800128627bed6dec191b186700128627b6f60c7f8b1847700128634bed6dec190b1b6700128627b6f656c191b047700132250c4f6dec191b0477001285f6a3636c22834832700128627b6f60c8d8db01c70012864ac4f6dec191b0f9700128627bed6dec193d9857
  | 7, 4, 3 => 0x128627bed6dec191b17a794313df6b6f60c8d8c29008001285f6b6f46c4d84503270012863944f6dec18db047700128627bed66a8d8db069700128627bed6c2c191b136794313df6b6f60c8d8db06e800128627bed6dec191b0f0794313df6b6f60cb08938f9800135650c4f7dadbd832367001285b7a3636c2282383270012863b44f7dadbd8327e700128627bed6dec191b0e97001286403ed6deb691b163794313df436f60c8d8db0c7800128627bed6dec19021b67
  | 7, 4, 4 => 0x128627c246deb4561236700128627bed6dec1931a36794313df6bd7736c191b1b6800132227bed6de8d8d108a700128627bed6dec18ff0ee700128627bed6dec19001b67001285f6b6f60c8d8c2824700128627bed6dec8d1b136700128627b6f66a8d8db04770012863944f7dadbd83136700128627bed6cac191b1b6700128627bb16dec191b136794313e1f3ed6dec191b1b6894313df6b6f60c9bd1b0ad894313e02bed6dec191b03c800128627bed6dec18ff9b67
  | 7, 4, 5 => 0x128627bed60c8d8cc869700128627bed7b6dbd83236789f0ddf6ba86dec191b1b68001285f6b6f60ca9d1b032794313df6b6f60ca951b0f988e113df6bd76dec191b1b689431ae27bed6dec191b1b6800128627bed7828d89b06970012864bbcd6aec191b1b670013d21bbed6dec18ff1b6700128627bed6dec191b1c77001285f6bb66dec191b1b6700128627bed60c85cdb069700128627bed6decd51b136700128627bed6dec191b119700128627bed5b68d8db0697
  | 7, 4, 6 => 0x128627bed6dec1950a127001286253ed6dec1961236700128627bed60c8d8db06b700128627b0636c31c34847700128627c086dec1904963700132227bed778dbd83236700134a27bed6dec1913163794313df6b6f60c848db0f98001285f6b6f60c61463832700128627bc16de8d89b04779431d61bbed6dec191b1b6800128627bed6d2c191b1b6794313df6b6f60c9f91b0ab80013d21bbed6dec19189b6700128627bed6ccc191b1b6700128627bed6de8d8b488a7
  | 7, 4, 7 => 0x128627bed6dec1978236700128627bed60cbc91b069700128627bed60c4d863869700128627bed6dec191b139794313df6b6f60c8d8c289e897f28627bed6dec191b21680013d21bbed6dec191b1b170013d250c3d7dadbd83236799f28627bed6dec18ff1b6800128627bed6decc8ff1b6700128627bed6dec193f236700128627bed752dbd832c2700138650bed6dec191b032700128627b6f60c8d8cc847700128627bed6dec194b8c770012863fbed6deb691b1b67
  | 7, 4, 8 => 0x94313e02bed6dec191b0f9800128627b6f60cbc91b047700128627b6f60c4d863847700128627bed6dec18830c7700128627bed6ded05832367001285f6b6f60cb08ff032700128627bed756c19611f170012ea50c4f7daf05b7a36700128627bed60c8d8db0697000fb5b7b0646c6141901a700139627bed6debb51b185700128627bed702c191b1b6700128627bed6d4c18ff1b6700113dde3b16dec191b1b6700128627bed6dec18db0be794313df6b6f60c7f8db0f98
  | 7, 4, 9 => 0x1285e6b6f60c8d8db01b700113df6b0646c4d83481a700128627bed756c19439f1700128627bed6dec191b162700113df6b6f60c8d80d010794313df6bcd6dec193f236800128627b6f60c8d8db047700128627bed6dec191b158700128627bed6d4c19189b679a128627bed6dec18ff1b6800113df6b6f60c8d8db051700128627bed6dec091b1b6700113df6b6f60ca5d1b01a794313df6b6f60c8c4db0f9800113d8323636c1a42381a700128627bed6dec191b13e7
  | 7, 4, 10 => 0x113db7b0646c4d82381a794313df6b6f60ca1d1b0aa800128627bed752e4db7b06700128627bed60c8d8ea85c700128627bed6d4c191b1b1700128627bed6c2c191b185700113df6b6f60c8d88301a700128627bed6dec191b136794313df6b6f60c8d8d88f9800128627bed6dec19612227001285f6b6f60c8d8c28ee7001286403ed774b691b1b670012fe27bed7aedbd8323679a313e1bbed6dec191b1b6800128627bed6dec191b1cb700128627c166dec18ff1857
  | 7, 4, 11 => 0x113df6bc1778dbd1b13670012863944f7dadbd8318570012861236f5a28d8db032700128627bed6dea5d1b08a700128627bb16dec191b185700128627a3636c22834847700128627c177dadbd83236700128627bed6dec197d236700128627bed6dec19549b67001286263ed6dec191b1b67001285f6b6f46c61445032700132250c4f7dadbd8322e7001145f6b6f60c8d8db018700128627bed6dec191b01370012ea50c4f7dadbd830c770012864abcd6dec191b1b67
  | 7, 4, 12 => 0x12ea27bed6dec191b01a700128627bed6dec19239b6700113df6b5b60c8d8db002700128627bed77cdbcdb0c7700128627bed6decd51b185700128627c246deb45071b6794313df93ed6dec191b1b6800128627bed6dec18b18c77001286403ed6deb691b12f700128627bed6dec191b16d700128627bed6dec191b1d7700128627bed46c4d845069700128627bed6dec1928a36700128627beb6dec191b1b6700128627bed6dec195f236700128627bed6dec1948a367
  | 7, 4, 13 => 0x128627bed6dec193f1227001285f6b6f60c8d8ca832700128627bed60c8d8db071794313debb6f60c8d8ff16380013223244f7dadbd83236700132250c4f7dadbd8321c794313df6b6f60c8d8db095800128627b6f46c4d84504770012863b3ed6deb890b1b6700128627bed6dec191b190700128627bed6dec191b161700128627bed6dec391b1b6700128627bed6de8d88308a700128627bed6dec18ff10c700128627bed6deba51b163794313df6b6f60c8d8db1098
  | 7, 4, 14 => 0x9dd28627bed6dec1961236800132250c4f7dadbd83249700128627bed6dec191b1d4700128627bed6dec18db0c9700128627bed6dec191b009700113df6bbe6de8d8db01a700113df6bbc6dec191b1b6700128627bed60ca9d1b069700128627bed6dec192fa36700113df6b6f60c8d8b181a700132a50c4f7dadbd8323670012862fc4f7dadbd83236700128627bed6dec191b17b794313df6b6f60c8d8db022894313df6b6f5c48d8db0f98001285f6ba96dec18db0327
  | 7, 4, 15 => 0x124a27bed6dec18db0c7700128627bed6debf51b163700128627bed6dec191b173700128627bed6dec1d1b1b6700128627bed6dec19181b679a128627bed6bec18ff1b6800128627b6f60ca9d1b047700128627bed6dec191b13a700128627bed6dec191b146700128627bed60c614638697001285f6b6f60c7f8e2832700128627bed6dec19558c770012ea50c4f7dadbd1b08a700128627bed746c18f89b67001285f6bab60c7c4db032799128627bed6dec191b0ca8
  | 7, 5, 0 => 0x128627bed6dec195a236700128627bed736c1961236700128627bed6dec191b18e700138650c4f6dec191b047700128627bed6de8d8b188a700128627b6f61e8d8db041700128627bed6dec191b1667001285f6b6f60c888db032700128627bed6dec1954236700128627bed6dec191f9b6700128627b6f60c61463847700124a27bed6deba51b1b6794313db7b0646c58c7c8e9800138650c4f7dac191b069700128627bed6dec194a1fe794325de6b6f60c8d8db0f98
  | 7, 5, 1 => 0x113db7b0646c6142381a70013d21bbe86dec191b1b6700130250c4f7dadbd8323679a328627bed6dec191b163800113df6b6f60c8b4db01a7001285f6b6f60c900db029700128627bed6dec191b185700128627bed6dec191b0b1700128627bed60c7c4db055700128627bed6dec19090f9700128627bed60cb08ff06970010ddebbcd6dec191b1b6700113df6b0646c6143481a700113df6b6f60caad1b01a794313df6b6f60c8d8db103800123627bed6dec191b1b67
  | 7, 5, 2 => 0x128627bed6deaad1b08a700128627bed6deba51b19e700128627bee6dec191b1b6700128627bed6debf5169b6700128627bed6dec18ff179700128627bed6dec18cf0c770013be27bd76dec191b163794313df6b6f60c8d8db11d800128627bed6dec18ff0f9700128627bed6dec191b1647001286403ed6deb6961236700128627bed6dec19171b6700128627bed60c92cdb05e700128627bed6dec591b0e0700128627be36dec1961236700128627b6f60cb08ff0477
  | 7, 5, 3 => 0x128627bed6dec1959a367001285f6bc86dec191b1b6700128627c245a28d8db069700113df6b6f60c6d85e01a700128627bed782dbd1b12f700124a27bed6de8d8db08a700128627bed774c18db0c7794313df6b6f60c7f89b119800128627b6f60c920db047700128627bed6deb991b1b67001286253ed6ccc191b1b6700128627bed6dec191b0a8794313e0436f60c8d8b18f9800128627bed6dec19188f9700128632bed6dec191b032700128627bed46c614450697
  | 7, 5, 4 => 0x113df6b6f60c8d8cf01a700128627bed6c2c18f49b6700113df6b6f60c6d86a81a700128627bed6dec191b193700128627be86d4c191b1b67001285f6b6f60c8d8b2832794313df6bd76acc191b1b6894313df436f60c8d8db0f9800128627bed734c191b1b6700128627b6f46c61445047700113df6bc96dec191b1b6700128627bed736c190b1b670012864bc4a6dec191b1b6700128627bed6de8b4db08a700128627bed6dec196111f700128627bed6dec194d2367
  | 7, 5, 5 => 0x128627bed6dec19199b670012fe50c4f7dadbd83236700128627bed6de8d8f007e70012864ac4f6dec191b163700128627bed6dec1937a36700128627bed6dec1953236700128627bed6dec194e127799128627bed6dec191b0c0800128627bed60c8d8db052700128627bed6dec1956236700128627bed6dec191b148700128627bed6decb91b119700128627bed6dec18ff1d0700128627bed6dec196125a700128627bed6dec051b163700128627bed6dec190e1b67
  | 7, 5, 6 => 0x113db7b064926d82381a700128627bed6dec191b07970013be27bd76dec19169b6794313df6b6f60c824db0f9800128627bed6dec19249b6700128627bed6de6d85e08a700128627bed752c18db069700128627bed6dec18978c7700128627bed60c8d8ca8697001286253ed60c8d8db069700128627bed6dec18bf8c7700128627bed6dec191b0df700113df6bba60c8d8db01a700128627c246deb451b13670013aa6444f7dad6d8323670012864cc4f7dadbd832367
  | 7, 5, 7 => 0x128627b6f60c8d89e047700128627bed6dec191b1097001285f6b9b60c8d8db032700128627bed6dec191b1ad700128627bed6de8d8cf08a700128627bed6de6d86a88a700128627bed6dec1961219700128627ba96dec18db047700128627b6f60c8d8ca84770012862536f60c8d8db047700128627bed6de8d89b04f700128627bed730c191b1b6700128627bed6decd4f49b6700128627bed6dec18ff14a700134a27bed6dec1961226700128627bed77adbd832367
  | 7, 5, 8 => 0x128627bed72cc191b14e700128627bed6deb891b0f9700128627bed6dec191b1747001285b7b063fc6d823832700128627bab60c7c4db047700128627bed736c18fc1b6700128627bed7748d8db08a799128627bed6dec191b100800113df6b6f60c8d89781a700128627bed752dbd83136700113df6b6f60c8d8bf81a700128627bed6dec19209b67001286253ed6dec191b136797f28627bed79adbd83236800128627bed6de8d8db13f7001285f6b063fc6d8348327
  | 7, 5, 9 => 0x128627bed6de8d8bf88a7001285f6b6f6188d8db032700128627b6f60c888db047700128627bed60c8d8db064794313df6b6f60c8d8db0e8800128627bed6dec19611ed700128627bed6dec918323679dd28627bed6cac191b1b68001285f6b6f60c7f89b032700128627bed756c18f8936700128627bed60c888db069700128627b6f4926d845047794313df6b5760c8d8db0f9800128627bed6b0c191b1b6700128627bed72ec18ff1b670012564944f6dec191b1b67
  | 7, 5, 10 => 0x128627bed782ea5831b6700128627bed782b24db0c7796728627bed6dec191b1b68001285f6b6f46c78045032700128627bed6dec1935236700132250bed6dec1863832700128627bed6dec1911136700128627bed6dec1959236700128627bed782dbd1b1a8700128627bff7dadbd83236700128627bed6de8d89788a794313df6b6f60c8d8db10e800132227bed6dec18ff1a270012864bbcd6dec191b0f9700128627bed6decb91b13670013ae50c4f7dad79832367
  | 7, 5, 11 => 0x128627bed6dec18d40c7700128632c4f6dec191b047700128627bed6dec291b1b6700128627bed6deba561236700128627bed776c191b1b67001285f6b6f60c9991b032799128627bed6dec191b09e800128627bed6dec19610c7700128627bed6dec18db02a700128632c4f7dac191b069700128627bed6dec18f18c7700128627bed6dec1957a3679dd2864bc4f6dec191b1b6800125a1bbed6dec191b1b6700128627bed6dec191b12d700128627bed6dec191b1037
  | 7, 5, 12 => 0x128627bed6dec19438c7700128627bed6dec191b167700128627bed6dec191b18c700113df6b6f60c3e46381a700113df6bc15928d8db01a70013aa27bed6b6c191b1b6700128627bed6dec191b1c2700128627b4960c8d8db0387001349f6b6f60c898db032700128627bed6dec1863811700139627bed6decad76a36700128627b7760c8d8db0477001321f6b6f60c8d81901a70013966444f7dadbd76a36700128627c246deb451b185700132227bed6dec191b0117
  | 7, 5, 13 => 0x132250c4f7dad85832367001286253ed6dec191b185700128627be86dec191b0f97001285f6b6f60c8d851032700113df6b6f60c8d8d401a700128627bed6dec19611f3794313df6b6f60c8d8ca903894325627b6f60c8d8db08a800132250c4f82cdbd831fe700128627bed6dec191b15c794313df6b6f60cb091b0db800128627bed6de8d8ef08a700113df6b6f60cb091b01a700128627bed6dec191da36700128627bed6dec193d9b6700128627c30692c18db0c77
  | 7, 5, 14 => 0x132250c4f762dbd83236700128627bed6de3e46388a700128627bed6dec19079b6794313df6b6f60c8d8db100800128627bed6de8d8ed88a700128627bed726dbd830c7700113e1834960c8d8db01a7001286453ed6a0c18db0c7700113df6b6f60ca1d1b01a79dd28627bed6dec191b136800128627bed6dec1936236700128627bed6debf561236700128649c4f7dadbd83236700132250bed6de8d845032700128627bed752dbd83185700113df6b6f60c8d80d0117
  | 7, 5, 15 => 0x132250c4f7dadbd9aa36700128627b063fc6d834847700128627bed6dec19048f9700128627b9b60c8d8db047700128627bed6deb151b08a70013d21bbed6d4c191b1b6700128627bed60c804db069700128627c3d7dadbd83236700128627bed6deb091b08a7001285f6b6f60c7f8c2832700128627bed756c18f8985700128627bed6dec191b132700132250c7289efb5b7b06700128627bed6dec196ea367001285f6b6f60cad91b032700128627bed77cd251b1b67
  | 7, 6, 0 => 0x128627c306928d8db08a700128627bed6dec191b1a6700128627bed6dea1d1b08a700128627bed60c7f89b069700113df6b6f46c3e44501a700128627bed6ba8d8db08a700128627bed736c191b136700113df6b936dec191b01a70013be4944f6dec191b1b67001286403ed5b48d8db0697001229f6b5060c8d8db01a700128627bed6de8d84501179b934250c4f7dadbd831fe800128627bed6dec191b0e0700128627bed6de8d8d408a700128627bed6dec194b9fe7
  | 7, 6, 1 => 0x1285f6b6f60c6d863832700134a50c4f7dae6d831b6700128627bed6dec18ad0c7700128627bed6dec18ff10670012864036f5b48d8db047794313df6b6f60c9511b1b6800128627bed6dec191b0a4700128627bed6dec190e1957001285f6b6f60cb0d1b032794313df6b6f46c4d88c8e0800128627bed6dec1911185700128627bed6dec191b1e1700128627bed6dec191b1dd700128627bed6dec191b12e700128627bed6dec191b1e0700128627bed768c191b1b67
  | 7, 6, 2 => 0x128627bed6aec191b0f9700128627bed6de8d8ee08a700128627bed6deb891b130794313df6b6a60c8d8db0f9800134a3844f7dadbd831b67001286273ed6dec191b1b67001286403ed6deb691b136700128627c087b8dbd832367001285f6bdc6dec191b032700128627bed6decf4f49b67001285f6b6f5d28d8db032700128627bed6dec18e28c770013be27bd76dec1961236700128627b6f60c7f89b047700130e50c4f7dadbd830c7700128627bed6dec185e0b27
  | 7, 6, 3 => 0x128627bed6dec193ea3670012862c44f7dadbd831b6794313debbd26dec191b1b6800128627b6f692c1948a36794313df6b6f60c8d8db03d800128627bed6dec19409fe794313df6b6f60c8d8db096800128627be56dec191b1b6794313df6b6f60c8d8db09e800128627bed726dbd1b08a794f28627bed6dec18ff1b6800128627bed46c78045069700126227bed6dec191b1b670012864ac4f6dec19101b67001286453ed6a08d8db08a700132250c4f7dac18638697
  | 7, 6, 4 => 0x133a27bed6b6c191b1b6700113df6b6f60c8d8e281a700128627bed6dec0561236700128627b6f46c78045047794313df6b6f60c8d8db0fa800128627bed6dec1959a227001286253ed6dec191b1ad70012ea50c4f7dadbd831fe700130e27bed6dec191b01a7000fb5b7b0646c6d81901a700128627bed6debcd1b136700132250c4f6dec1863847700139627bed6debb51b1b6700128627bc1762dbd1b136700128627c196dec1948a36700113df6b6f60c8d8ad01a7
  | 7, 6, 5 => 0x128627bed6968d8db08a700128627bed79edbd83236700128627bed782dbd1b119700132227bed60c8d83481a700113df6b6f60c7e0db01a79431b9f6bd76dec191b1b6800128627bed6dec18748c770012864ac4f6dec1961236794313df6bdd6dec191b1b6800128627bed6dec191b17e700124227bed6dec191b1b6700128627bad6dec191b1b6700128627bed6dec19559f1700128627bed6dec191b10e700128627bed60c9991b069700128627bed6dec19091637
  | 7, 6, 6 => 0x132250c4f7dadbd83232700128627bed6dec194e124700128627bed6decad83236700128627bed6dec191b0b5700128627bed6dec191b19f700128627bed6dec190e9b6700132250c4f7dadbd83236700128627b6f60c924db040700128627c166dec18ff1b6700128627c187dadbd83236794313df6b6f60c8d8d40fd800128627b6f60c9991b0477001285f6b6f5fa8d8db032794313e1bbed6dec1955a36800134a27bed60c898db069700113df6b6f60c838db01a7
  | 7, 6, 7 => 0x128627bf56dec18db0bc700128627bed6dec1918963700128627bed6de8d8e288a700128627bed6de8d8c488a700130e50c4f7dadbd1b08a7001285f6b6f46c6d845032700128627bed6de8d8ad08a700113df6b6f60c8d8c301a79dd28627bed6dec191b185800134a27b6f60c898db047700128627bed6c2c191b1b6700128627bed6dec191b0ad700132227b6f60c8d82381a700128627bed77cdbcff1b6700128627bed6dec18fc9b6700128627bed6dec18ff1637
  | 7, 6, 8 => 0x128627bed6de838db08a794313df6bd76dec1952a36800132250c4f7da8d845069700128627bed6de7e0db08a700128627bed6dec188c8c7700128627bed60c8d8db057700128627bed782dbd3f23670012863944f7dadbd831b6700134a27bed6dec1913136700128627bed60c8d851069700128627bb16dec191b1b6700132227bed724dbd832367001286493cd6dec191b1b6700113df6b6f60c8d87481a700128627c017dadbd83236794313df6b6f60c8d8b191f8
  | 7, 6, 9 => 0x94313df6b6f60c8d8db05a894313df6bcd6c2c191b1b6800128627bed736c191b185700132250c4f6de8d845047700128627bed6dec9983236700128627bed6decd51b1b6700128627bed60cad91b069794313df6b6f60c8d8bf907896128627bed6dec191b163800128627b6f60c8d851047700128627bed6dec18db0ce700113df6b6f60c7fcdb01a700000250c4f7dadbd8327b694313e073ed6dec191b1b6894313df6b936dec191b0598001285f6bb66dec18db0c77
  | 7, 6, 10 => 0xfb5db36f60c8d8db01a700128627bed76edbd1b1b67001286343ed6dec191b106700128627b6f60c7f8c2847700128627bed6dec194f236700113df6b6f60c8d88c81a700128627bed6dec196ca36700128627bed6de8d87488a700128627bed6dec192aa36700124a27bed6dec18ff1b6700128627b6f60cad91b047700128627bed6dec191b1b570013bdebb6f60c8d8db032700128627bed6ccc18db0c7700128627bed60c7f8c2869700128627bed6dec19559fe7
  | 7, 6, 11 => 0x13aa27bed752d6d831b6700113df6b6660c8d8db01a700128627bed6b4c191b1b6700113e1bbe86dec191b1b6700128627bed782dbd1b136700128627bed6dec18db0bf700113df7b6f60c8d8db017700128627bed756c18db0d8700128627bed6dec19219b67001286403ed6deb691b185700128627bed6dec190b9b6700128627bed6deb6d1b1b6700128627bed6dec191b16f70012862944f6dec191b1b6700128627bed6dec5583236700128627bed6dec193f0c77
  | 7, 6, 12 => 0x128627bed6dec191b0b3700113df6b6f60c9f91b01a700128627bed6dec191b15e794313df6b6f60c8d8db07a800128627bed7b8c191b06970012864ab6f60c8d8db032700128627bed5d28d8db069700128627bed6dec191b199700128633bed6dec191b185700128644bed6a0c191b1b6700128627bed60c6d863869700128627bed6dcc191b1b67001285f6b6f6028d8db032794317627bed6dec191b136894313df6bd76dec19189b680013d21bbed6dec191b0f97
  | 7, 6, 13 => 0x128627bed6cc8d8db08a700113df6b0646c6d83481a700128627bed6dec1979236700128627bed6dec189b0c7700128627bed6dec192a236700128627be76dec191b1b6700128627bed6dec18ff19e700128627bed736c1937a36700128627bdc6dec191b04770012863b3ed6dec190b0f9700128627b6f5d28d8db0477001285f6bb66de8d8db08a700128627bed6ccbf51b1b6700128627b6f60c6d863847700128627bed6deb891b163700128627bed6de8d88c88a7
  | 7, 6, 14 => 0x128627bed6ded0cf48f9700113db7b0646c6d82381a700128627bed6dec19051b6794313df6b6f60c8d8bc8f980012864bbcd6dec191b163700113df6b6f60c8d8d100a700128627bed6d4c191b0f9700138650c4f7dad8583236700128627bed6dec19191b67001286403ed6deb690e1b6700128627bed774c18ff1b6700128627bed6dec191b1a1700128627bed6dec191b1b6794313df6b6f60c8d8b1824800128627bed6deba51b136700128627b6f60c8d8db0437
  | 7, 6, 15 => 0x128627bed6dec194ba09700128627bed6dec191b0fa700128627bed6dec191b1bc700113df6b6f60c8d89b01a700128627bfa7dadbd83236700128627bed6dec19441b6700134a27bed6dec1913185700128627bed6dec19488c7700128627bed6dec19251b6700128627b6f60c8d8b183b700128627bed5fa8d8db069700128627bed6dec190917f700128627bed6de9f91b08a700128627bed6dec194fa36700128627bed6dec1936a36700128627bed6debe9612367
  | 7, 7, 0 => 0x113df6b6f60ca451b01a7001285f6b6f60c8d8b9032700128627bed6debf51b136794313df6b6f60c8d8e80f9894313df6bd76deb891b1b6800128627bed6dec18ff12f70012c227bed6dec191b00a700128627bed6dec18ff17f7001129f6bd76dec191b1b6700128627bed6dec18c80c770013be27bd76ccc191b1b6700128627bed46c6d845069700128640c4f7dadbd83236700113df6b6f60c8d80d013794313df6b6f60c8d896119800128627b6f5fa8d8db0477
  | 7, 7, 1 => 0x128627c3b7dadbd83236700128627bed6deb911b1b6700128627bed6dec191b1967001285f6b6f60c8d8db031700128627bed6de8d89b08a794313e02bd779adbd83236800113df6bbc6dec18db0c7700128627bed6dec191b1af700128627bed6dec1932a3679431b627bed6dec18ff1b6800125e493cd6dec191b1b6700113df6b6f60c58c6381a700128627bed6dec191c1b6794313debbcd6dec18ff1b68001286343ed60c8d8c2869700128627b6f46c6d8450477
  | 7, 7, 2 => 0x128627bed6dec191b18a700128627bed6dea451b08a700128627be86dec191b1637001285f6b5060c8d8db01e700128627bed6f4dbd1b136700128627bed6ded0cf494a794313df6b6f60caad1b0c7800128627b6f60c910db047700128627bed60c8d8e9869794313df6b6f60c8d8a50f980013be27bd760c8d8db069700128627bed6dec1942a36700128627bed6dec191b0b0700113df6b6f60c8d8c801a700132250c4f848dbd68a3670012863436f60c8d8c28477
  | 7, 7, 3 => 0x2253d76dec191b1b6600128627c156dec18ff1b6700132250c4f7daea5b7b06700128627bed6dec111b1b6700128627bed6028d8db069700128627bed6dec1953a36700132250c4a7dadbd8323670013be27bd76dec191b13679dd28627bed6dec191b15c800128627bed6de58c6388a7001285f6b6f60c8d85903279df2864b44f6dec191b1b6894313df6b6f60c8d8db0eb800128627bed6de8d8eb88a794313df6b6f60c8d8db06c897f28627c3c7dadbd832368
  | 7, 7, 4 => 0x94313df6b6f60c7f8db0e9800128627bed6dec19612127001285f6b6f60c8d896032700128627bed6deba51b185700128627b6f6028d8db047700128627bed6dec190496370012864bbcd6dec191b19e700128627bed752d85831b6700128627bed6dec18c28c770012864ac4f60c8d8db069700128627bed6dec18638b1700128627bed6dec191b1da700132227bed6dec195aa36700128627bed6de8d8c808a700128627bed6dec19129b6700128627bed6bec191b1b67
  | 7, 7, 5 => 0x1285f6b6f60ca711b032794313df6b6f60c8d8a5113800128627c457dadbd83236700128627bed6dec191b10b70012863b3ed6dec1952a36700128627bed6dec051b136700113df6bbc6de8d8db08a799113df6b6f60c8d8d10f9800128627bed782b24ff1b6700113df6b6f46c58c4501a794313df6b6f60c7f8db112800132250bed6dec18ff032700132250c4f7daead831f1700128627bed6dec611b136700128627bed6dec19499fe700138650c4f7dadbd832367
  | 7, 7, 6 => 0x128627bed6dec18ff011700128627bed6dec194c236700128627bed6dec191b181700128627bed6dec18ff1a87001285f6b6f60c8d8e0832700132250c4f7dadbd83222700113df6b6f6128d8db014794313df43d76dec191b1b6800128627bf96dec191b163700128627bed6e4c191b1b6700128627bed6dec19611fe700113df6b6f60c8d8c281a700128627c30692c19091b670012864ac4f6dec191b136700128627bed6dec18fa9b6700128627bed6dec196d27b7
  | 7, 7, 7 => 0x128627bed6dec19439fe700128627bd66dec191b1b679912c227bed6dec191b0f9800128627bed6debf51b185700128627bed6dec191b0ab7001285f6b6f60cb0893832700113df6b6f60c7f87c81a700113df6b6f60c8d8b201a794313df6b6f60c7f8db119800128627bed6aec191b16370012863344f7dadbd83236700128637bed6dec18fd1b6794313df6b6f60cb091b11f800113debb6f60c8d8db0017001285f6b6f60c8d8e2827700128627bed6dec19612317
  | 7, 7, 8 => 0x13a227bed6b6c191b1b6700128627bed6de8d8c288a70013c250c4f7b8dbd83236700128627bed60c8d8db068794313df6b6f60c7f8db0f380012fe50c4f7dadbd830c7700128627bed6dec191b175700132650bed6dec191b032700128627bed6dec19378c7700128627bed6dec19241b6700128627bed782b191b1b6700128627bed6dec1956a1c700128627c30692c18ff1b6700128627bed756cd4f89b6700128627bed6debf11b1b6700128627bed6dec18ff1457
  | 7, 7, 9 => 0x128627bed6dec191b08e700113df6b6f60c9bd1b01a700128627bed6dec18d68c7700128627b6f60c8d8b9047794313df6bcd6debf11b1b689a328627bed6dec191b185800128627bed6de7f87c88a700128627bed726dbd831fe700113df6b6f60c870db01a7001286453ed6a0c18ff1b6700128627bed6dec19081b6700128627c246deb451b1b6700128627bed60c8d8db067700128627bed6dec191b155700128627bed60c8d8b9069700128627b6f5a28d8db0397
  | 7, 7, 10 => 0x128627bed752dbd831b679dd32250c4f7dadbd8323680012863946589efb5b7b06700128627bed6dec191b1957001286253ed6dec191b1b67001285f6b6f60c848db032700128627bed6dec191b028700113df6b6f60c924db01a70013be27bd76dec191b185700128627bed6dec194b1fe700124a27bed6aec191b1b6700139627bed778dbd1b1b6700128627bed6decb51b1367001285f6b6f60ca951b032794313df6b6f60c9bd1b0db80012fe27bed6dec191b01a7
  | 7, 7, 11 => 0x128627bed6de9bd1b08a700128627bed6f2dbd1b1b6700133e27bed6dec18ff1b6700128627bed6dec191b1a9700128627bed6dec1934a36700128627bed6deb8961236794313df6b6f60ca5d1b0f9800128627bed60c8d859069700113df6b6f60c8d8d681a700128627bed6de870db08a79a5286253ed6dec191b1b6894313e0e3ed6dec191b1b6800128627bed6dec191b13c70013ba27bd76dec191b1b67001285f6bb6692c191b1b6700128627bed72cc18a70c77
  | 7, 7, 12 => 0x94313df6b6f60c8d8db09d800128627bed6decb979236700128627bed6decb89b0c77001285f6b0646c3e434832700128627b6f60c8d859047700128627bed6dec18ff1c5700128627bed6dec051b185700128627bed6dec191b159700128627bed6de8d89b078700130e50c4f7dadbd831fe7001285f6b6f60c7f8db032700128627bed756c18f89b6700128627bed6dec193b1fe70012d250c4f7dadbd8323670012fe50c4f7dadbd1b08a700128627bed6dec18ff15a7
  | 7, 7, 13 => 0x128627bed6dec1935a36700132250c4f7dad9d83236794313df6bcd752dbd831b6800132250c4f7dac18ff069794313df6b6f60cb091b0248001285f6b6f60c8c4db032794313df6b6f60c8d8db0aa800132250c4f7dae6d83236700128602bed6dec191b03270012864ac4f6dec191b185700128627bed6de924db08a700113df6b9660c8d8a701a700128627bed60c8d896069700128627bed72cc191b112794313df6b6f60c8d8b9109800128627bed6debf51b1ad7
  | 7, 7, 14 => 0x128627bed6dec191b11c700128627bed6de8d8db0b9700132250c4f6dec18ff047700128627bed60ca711b069700128627b6f60c914db047700128627bed6dec19111b67001286423ed6dec191b1b6700128627bed6de8d8d688a700128627b6f60c8d896047700131a50c4f7dadbd83236700128627bed798dbd832367001285b7b0646c3e42383270012864bbcd6dec1961236794313df6b6f60c8d8db0e5800128627bed6aec191b19e700128627bed6dec191b0eb7
  | 7, 7, 15 => 0x128627bed6dec18db0d2700128627bed6dec191b03f797528627bed6dec191b0f9800128627bed72c8d8a708a700129e27bed6de8d8db087700128627bed6dec192b236700128627b6f60ca711b047700128627bed6deb890b1b6700128627bed6dec18ff0e9700132250c807dadbd6d236700113df6b6f65c8d89b01a700128627bed6de8d8db077700128627b6f692c18ff1637001285f6b6f60c8d8d883270013d21bbed6dec191b163700132250c4f7c6dbd832367
  | 7, 8, 0 => 0x113df6b6f60cb086381a795928627bed6dec191b1b6800128627b6f60cb0893847700128627bed6dec191b17d700128643c4f7dadbd83236794313e1f3ed6dec18ff1b6894313e1bbed6dec193f236894313dfb3ed6dec191b1b6800128627c1f6deb451b1b670013be27bd76dec191b1ad700128627bed6dec196122879a128637c4f7dadbd831b68001285b7b0646c7402383270012863b3ed6dec190b16370013aa27bed6b6c18db0c7700128627bed60cb08938697
  | 7, 8, 1 => 0x128627bed710dbd83236700113df6b6f60c31c0d011700128627bed6dec18ff119700128630bed6dec191b185700128627bed6ded0cf496370012aa50c4f7dadbd83236700128627bed6d4c191b163700128627bed72cc193fa36794313df6bbe6de8d8db0f9800137650c4f7dadbd83236794313df6b6f60c8d8b18f9800128627bed6eec191b1b6700128632c4f7dadbd83236700128627bed6dec18ae0c7794313df6b6f60c8d8bc9088001285f6bc36dec191b1b67
  | 7, 8, 2 => 0x128627bed6ccc18ff1b6700128627bed60ca951b069700128637bed6dec190b1b679dd28627bed6dec191b1b6800138627bed6dec195aa36700128627be86dec1961236700113df6b6f60c8ed1b01a7001285f6b6f5c48d8db03279a128627bed6dec191b1638001285f6b6f60c8d8e2985700128627bed6dec191ca36700128627bed6dec191b16570012be50c4f7dadbd8323679431ae27bed6dec18ff1b6800128627bed6debb5332367001285f6bb66dec18ff1b67
  | 7, 8, 3 => 0x94313df6b6f60c8d8e2824894313df6b6f60caad1b0f9800128627bed6dec18700c7700128627bed6dec193f1fe700134a27bed6c2c19131b6700128627b6f60ca951b047700128627bed60c848db069700128627bed6deba51b132700128627c3d7dadbd830c7700128627bed6deb086388a700134a6444f7dadbd83226794313df6b6f60cb091b0ee894313df6b6f60c8d8db0f2800128627bed6deba91b1b67001285f6b6f60c8d89c032700113df6b6f60c8d8ae01a7
  | 7, 8, 4 => 0x128627bed6cec191b1b6700113df6b6f5848d84501a700128627bed60c7f8db069700128627bed736c191b1b670013d1f6b6f60c8d8db037700128627c0f6dec191b1b6794313df6b6f60c8b4db0f9800128627bed6dec18f00c7700128627b6f60c848db04770010ddf6b6f60c8d8db0007001285f6b6f60c8d8db033792513df6b6f60c8d8db0f9800113df6bbc692c191b1b6700128627bed6dec196120970013aa27bed6b68d8db08a70013d650c3d7dadbd832367
  | 7, 8, 5 => 0x128627b6f60c7f8db047700113df6b6f46c2280d011700128627bed60c8c4db069700128627bed6dec1938936700113df6b6f60c8d87001a700128627bed6dec19009b6700128627bed6dec191b177700128627c057dac191b069700128627bed6dec19269b6700113df6b6f60ca5cff01a700137250c4f7dadbd83236700128627bed6dec1909136794313df6bd76d4c191b1b6800128627bed6dec1932236700128627bed6de8d8ae08a700113e1ebed6dec191b01a7
  | 7, 8, 6 => 0x128627bed6aac191b1b67000fb5b7b0636c31c1901a700139627bed6debb4db0c7700128627bed60c8d8d8869700128627bed6de8d8db089700128627bed6aec1961236700128627c067dadbd83236700128627bed6dec193ca36700128627b6f60c8c4db047700128627bed6dec18ff136700128627c056dec191b0477001286403ed6deb691b1b6700113df6b6f60c8d8f001a700128627b0646c3e434847700128627be36dec191b1b6700128627b6f60c8d8e60477
  | 7, 8, 7 => 0x128627bed6dec190d9b6700128627b6f60c8d8d8847700128627bed6de8d87008a700128627bed6dec195ea2d700128623bed6dec191b1b6700128627c2f692c191b1b670012860436f60c8d8b1832700128627bed6dea5cff08a700128627bed6dec191b0aa794313df6b6f60c8d89b11f800128627bed6dec311b1b6794313df6b6f60c8d8cf0f9800128627bed6dec1918936700128627bed6dec1927a36700128627b6f60c8d8e8163700128627c3d7dadbd1b08a7
  | 7, 8, 8 => 0x128627bed6dec18ff190700128627bed6c2c18db0c770012c250bed6dec191b032794313df6b6f60cb091b0ae800132250c4f7dadbd74a36700128627bed6de8d8ee88a7001285f6b6f60c9691b032700128627bed6de8d8f008a700128627bed6decad830c77001285f436f60c8d8db032700128627b0646c74034847700132250c4f7dadbd830c7794313df6bba60c8d8db0f98001285f6b6f60c8d81900a700128627bed6dec19489fe700128627bed6dec191b1347
  | 7, 8, 9 => 0x128627bed6e2c191b1b6700128627bed6dec1946a36794313df6b6f60c8d8bf8f9899128627bed6dec191b0db800128627c096dec18ff1b6700132227bed6dec191b01a700113e0b36f60c7f8db01a797f28627bed6dec191b00c800128627bed6dec18db0d670012ba50c4f7dadbd83236700128627bb16dec18db0c7700128627bed6dec1933236700128627bed6dec191b00f794313df6b6f60c8d8e28ee8001285f6b6f36c31c45032700128627bed6dec19572367
  | 7, 8, 10 => 0x132250c4f7dadbd7ea36700128627b6f5c48d8db047700113df6b6f60c8d8dd811700128627bed6decb1832367000fb5b7a3636c2281901a700128627bed6dec193da36700128627bed6decd4db0c7700113df6b6160c8d8db01a700128627bed6de938db080700113df6bbc6dec18ff1b6794313df6b6f60c8d8978f9800128627bed5c48d8db069700113df6b6f60c7f8b181a700113df6b6f656c191b01a700134a27bed6dec19131b67001285f6b6f60c824db0327
  | 7, 8, 11 => 0x128627c166de7f8db08a700132227bed6dec191b100700128627bed6deb891b136700128627bed7c6dbd83236700113e1abed6dec191b1b670012864bbcd60c8d8db069700128627bed6dec190918579dd28627bed6debf11b1b6800113df6b6f60c8d8db019700128627bed6dec191b04a700128627bed6dec191b0a2794313df6bcd6dec193323680011ca27bed6dec18db01a700127e27bed6dec191b1b6700113dd8b6f60c8d8db01a700128627bed77cdbd1b0f97
  | 7, 8, 12 => 0x128627bed6c28d8db08a700128627bed6dec1951a36700128627bed6dec191b0f2700128627bed782dbd79236700138650c4f7c6dbd83236700132227c047dadbd83236700128627bed782dbc9b0c77001285f6b5760c8d8db032700128627bed6dec18ff18e79e92fe50c4f7dadbd83236800128627bed6de7f8b188a700113df6b6f66a8d8db01a700128627bed6decad1b08a700128627bed6dec18db056700132250c4f7dadbd1b08a794313df6b6f60c9f91b0c78
  | 7, 8, 13 => 0x128627bb16de8d8db08a700128627bed766dbd1b136794313debb6f66cc191b1b6894313df6b6f60c8d89b024800128627bed6dec18ff185794313df6b6f60c8d8db0ec800128627bed6dec18cc8c7700125627bd76dec191b1b6700128627bed6dec191b1bd70012862bbed6de8d8db084700128627bed6dec191b0ea700128627bed6dec195b236700134a50c4f7dadbd711b6700128627bed6dec191b0a679431c227bed6dec18ff1b680012862a3ed6dec191b1b67
  | 7, 8, 14 => 0x128627bed6dec191b16c700113df6bc16de8d89b01a700128627bed6deb891b190700128627bed6dec19168f970013be6444f7aedbd83236794313df6be86dec191b136894313df6b6f60c8d8c291f800124a27bed6dec191b0f9700128627bed6dec1918985794313df6b6f60c8d8db0ef800130650c4f7dadbd83236700128627bed782cbd1b1b670012863944f7dadbcdb08a70013d21bbed6dec196123670012864bb6f60c8d8db04e70012864bbcd6dec191b1367
  | 7, 8, 15 => 0x128627bed6dec191b128700128627bed6dec18ff0a8700128627bed6dec18db0bd79dd286253ed6dec191b1b6894315a27bed6dec191b1b6800113df6b6f60c8f0db01270012863b3ed6dec1961216700128627bed6de8d88c8e0700113df6b6f60c8d8cc81a794313e253d76dec191b1b6800128627bed6dec18db0c2700128627bed6dec1961a36700113df6b0636c31c3481a700128627bed6dec194b927700128627bed6dec19790c7700128627bed6dec191b14f7
  | 7, 9, 0 => 0x12863144f7dadbd83236700132250c4f7dadbd80a36794313df6b6f60cb091b0f9800128627bed60c8d83480a700128627bed7b8dbd83236700113db7b0636c31c2381a700000250c4f7c6dbd83236600128627bed6deba51b1b6700128627c0860c8d8b18697001285f6b0646c58c34832700128627bed6dec1956a36700128627bed6dec191b1a7700128627bed6dec191b0e270012861bbed6dec1952a36700128627bed6dec18db0c7796128627bed6dec191b1858
  | 7, 9, 1 => 0x94313df6b6f60c8d8d40f9800132250c9589edbd83236700128627bed6dec19031b6700128627bed6dec191b0b7700113df6b6f60cbc91b01a700113df6b6f60c4d86381a700128627bed6ded0d611e97001285b7b0646c58c23832700128627bed60c9691b069700128627be860c8d8db069700134a50c4f7c6dbd83236700128627bed6dec187c8bc700128627bed6d4c1961236700128627c0a6dec18ff1b6700128627bed6decf0f49b670012ea27bed6dec191b1337
  | 7, 9, 2 => 0x128627bed6dec190f9b6700128627bed6dec187c8d5700113df6b6f60c8d8db01a700128627bc76dec191b1b6700128627bed36c31c45069700128627bed6dec191b15b70013866944f7dadbd8322670012fe50c4f7dadbd831fe794313df6b6f60c8d87c811800128627bed6dec19379fe700128627b6f60c8d82380a700139a50c4f7dadbd7923670012e250c4f7dadbd83236700134a27bed6dec18db0cc700128627bed6dec0d1b1b670012c250c4f7dac191b0697
  | 7, 9, 3 => 0x128627bed6dec1960236700128627bed6dec751b136700128627bed60c824db069700128627bed774c191b0f9700128627be86dec191b136700128627b6f36c31c45047700128627b6f60c8d8db046700128627b6f60c7f8db0bc70012c250c4f6dec191b047700128627bed744dbd831b6700128627bed756dbd8327e700128627be86dec191b162700128627b6f60c9691b047794313df6b6f60ca1d1b0f9800128627bed6de8d8cc88a700129a27bed60c8d8db0657
  | 7, 9, 4 => 0x1286403ed6deb691b195700113df6a3636c2283481a700128627c127dadbd832367001285f6b6f60c8d877032794313df6b6f60c8d8d68fb800128627bed6debc91b08a700128627bed6de4d86388a700128627bed6deb891b185700128627bed6de7a4db076700128627bed6dec195ca36700128627bed6dec18ff1ad700128627bed6deca51b12f700128627bed6dec191b176700128627bed6debf51b1b6700128627bed6de8d8db08b70012864ac7289edbd831b67
  | 7, 9, 5 => 0x128627bed72cc18ff14e700128627bed6b6c18fc1b6700128627bed6dec1904936700128627bed6dec196122a700128627bed6dec191b192700113db7a3636c2282381a700128627bed6ded1183236700128627bed6de8d8db08a700139227bed6debb51b1b6700128627bed6acc191b1b6799b28627bed6dec18ff1b6894313df6b936dec191b0f9800128627bed6dec18638b0700128627bed6dec18db05f700128627b6f60c824db047700128627b6f60c9247c8477
  | 7, 9, 6 => 0x128627bed6dec19538c7700128627bed6dec19221b670012863abed6dec190b1b6700128627bed6dec191b1837001285f6b6f60c31c59032700128627bed6de8d8f0136700113df6b6f46c4d84501a70012864bbcd6dec191b185794313df6b6f60c95d1b1b68001286343ed6dec191b185700128627c3c7dadbd83236700128629b6f60c8d8db044700128627bed6dec18c50c7794313df6b6f60c8d8c2824800128627bed6f6dbd831b6700128627bed6de8d89b0e07
  | 7, 9, 7 => 0x128627bed6dec1948236700138650c4f7dadbd830c7798728627bed6dec191b0f98001286283ed6dec191b1b6794313df6b6f60c8d8ad0f9800131650c4f7dadbd83236700128627bdc79adbd8323670012861fbed6dec191b185794313df6b6f60c8d8db120800128627bed6dec191b1d3700128627b5760c8d8db04770013be27bd76dec191b1b6700128627bed6decb8ff136700128627b6f60c924e8047700128627bed6dec4d1b1b6700128627c166dec18ff1727
  | 7, 9, 8 => 0x128627bed6dec191b0ec700134227bed6dec18fe1b6794313df6b6f60c838db0f9800128627b6f60c8d8e5047794313df6b6f60c7e0db0f9800128627b6f60c8d8860e9700128627bed6dec191b1c6700113df6b6f60ca9d1b01a7001249f6bcd6dec191b1b67001285f6b6f6867a4db032794313e253ed6dec1961236894313df6b6f60c8d8db07d800128627bed6aec191b136700128627bed6dec19559277001285f6b6a60c8d8db032794313df6b6f60c8d8e28f98
  | 7, 9, 9 => 0x13aa27bed6b6c18ff1b6700128627bed6dec191b1b3700128627bed6dec194aa367001285f6bb66b6c191b1b6700138627bed6dec191b01a70012ea27bed6dec191b1a2700128627bed6dec1958a36700128627bed6dec191b0ef70012864ac4f6dec191b1b6794313df6b6f60c8d8db0fd894316a27bed6dec191b1b6800128627bed6dec1933a36794313df6b6f60c8d8db0f8800139650c4f7dadbd79236700113df6b6f60c6146381a700128627bed6dec051b1b67
  | 7, 9, 10 => 0x128627bed782b251b0f9700113df6b6f60cb08ff01a700138e27bed6debb51b1b67001285f6b6f60c8d8db02d700132250c4f7dadbd7d236700128627bed6deb9d1b1b6700128627bed75edbd83236700128627bed6dea9d1b08a700128627be86dec191b185700113df6bc46dec191b1b6700128627bed6c8c191b1b6794313df6b6f60c810db0f9800128627b6f60c8d8e7047700128627b0646c58c3484779a52864ac4f6dec191b1b6800128627bed6decb9332367
  | 7, 9, 11 => 0x94313df6b6f60c8d8db111800128627bed6dec1904985794313df6b6f60c7f8db100800128627c086dec191b10c7001285f6b6f60c8d8860327001285f6b6f60c8d8e2032700128627bed782cc51b1b67000002493cd6dec191b1b6600138650c4f7dadbd1b08a700128627c246deb44db0c7700128627bed6dec191b1a0700113df6b6f60c7f80d011700128627bed60c8d8db06a700128627bed6de6146388a700128627bed6de8d8ed08a700128627bed6dec18ff15c7
  | 7, 9, 12 => 0x13d21bbed60c8d8db06970012864744f7dadbd831b6794313df6b6f60c8d8db05b894313df6b7e6dec191b1b6800128627c3d7dadbd831fe700128627b6f60c8d8c3847700128627bed6deb08ff08a700128627bed6dec18fe9b6700113df6b6f46c6144501a700128627c30692c191b0f9794f28627bed6dec191b1638942fb5db36f60c8d8db0f9800128627bed714dbd83236794313df6b6f60c8d8e80e9800128627bed60c8d877069700128627bed6dec8d1b12c7
  | 7, 9, 13 => 0x128627bed776b891b1b6794313df6b6f60c9f91b0f9800128627b876dec18ff1b6700128627bed60c31c59069700128627bed6dec18ff1e070013d21bb6f60c8d8db047700128627bed6dec191b172794313df6b6660c8d8db0f9800128627bed6dec18ca8c7700128627bed6dec18ff0e07001286253ed6dec18db0c7700113e1236f5a28d8db01a700128627b6f60c8d8e803e700128627bed6dec711b1b6700128627bed6dec191b1d9700128627b6f60c8d8770477
  | 7, 9, 14 => 0x12f650c4f7dadbd83236700128627bed77cdbd1b163700128627b6f60c31c59047700128627bed6dec191b149794313df6b6f60c8d8c810480013d21bbed6dec191b136700128627bed6dec191b09f700128627bed60c8d8db0da70012863b3ed60c858db069700128627b6f60c8d8e6847700128627bed6aec191b185700128627bed6decc1831b670012861bbe86dec191b1b6794313df6b6f60c950ff1b6800128627bed6dec191b1507001286453ed6a0c191b0f97
  | 7, 9, 15 => 0x128627bed6867a4db0697001285f6b065848d834832700128627bed6d8c191b1b6700128627bed6dec192ba36700128627bed6dec191b18f700132250c4f7dadad83236700128627bed6dec19099b6700129627bed6dec191b1b670012863b36f60c858db047700128622bed6dec1961236794313e1bbed6c2c191b1b6800113df6ba96dec18db01a70013ba1bbed6dec191b1b6700128627bed6c4c1961236700113df6b6f60c8d8ca81a7001129f6b6f60c8d8db01a7
  | 7, 10, 0 => 0x128627bed6deba5111b6700128627bed6dec191b137700128627b6a60c8d8db0477000fb5b7b063fc6d81901a700132250c4f7dadbd83212700113df6bab60c7c4db01a700139627bed6debb4ff1b6700128627bed6dec191b0b27001286253ed6debf51b1b670012863b3ed6dec190b136700128627bed6dec194b924700128627bed782d251b136700128627bed6dec7983236700128627bed6dec194b8d5700128627bed6dec1903985794313df6b6f60c7f8db09e8
  | 7, 10, 1 => 0x128627bed7a2dbd831b67001285f6b6f60c8d8bc832700128627bed6dec191b12c700128627bed6ded0cf4936700128627bed752dbcdb08a700128627bed6debe91b1b6700128627bed6de8d8ca88a700128627bed6d4c191b1367001286253ed6de8d8db08a7001285f6b6f60c8d87c832700128627bed6dec195e236794313df6b6f60c8d89b0f98942fb5b7b0646c6147c8ee8001286453ed60c8d8db073700128627b6f6867a4db0477001285b7b065848d8238327
  | 7, 10, 2 => 0x128627bed6dec18fc0f9794313df6b6f60c8d8db107800132227bed6deca983236700128627bed6dec1916963700128627bed6dec191b198700113df6b6f60c888db01a700128627bed6decad831fe700128627bed6dec18ff0b5700128627bed6dec193d236700128627bed6de8d8db092700124a27bed6dec191b163700132250c4f7dadbd831fe700128627bed6dec19302367001286303ed6dec191b12f700128627bed6dec19229b670012864bbcd6dec191b15c7
  | 7, 10, 3 => 0x128627bed6dec191b0fd700128627c236deb451b1b6799128627bed6dec191b11f800128627bed6dec1902936700128627bed6dec194e236700128627bed6dec191b0f87001285f6b6f3fc6d845032700132250c4f7dadbd83231700128627bed7567c4db08a70012863b3ed6dec190b190794313df6b6f60c8d8d88fa800128627bed6dec1907179700128627bed6dec191b059794313df6b6f60ca451b0f9800128627bed6c2c18ff1b6700128627bed6dec19070f97
  | 7, 10, 4 => 0x12863443d7dadbd83236700128627bed6dec18db0c1700128627bed6dece0f49b6794313de6b6f60c8d8db02e800128627bed6dec191b1b0794313df6b6f60c8d8c80f98001285f6b6f60c8d8e8032700128627bed6dec191b1c1700128627bed6decd11b1b670013be253d76dec191b1b670012aa50c4f7dadbd830c7700128627bed6dec191b1b9700134a27bed750dbd831b6700128627bb16dec18ff1b6700128627bed6decf1832c2700128632c4f7dadbd830c77
  | 7, 10, 5 => 0x131e50c4f7dadbd83236700128627bed706c191b12f700128627c166dec18db0d5700128627bed60c8d8c40697001286373ed6dec191b1b6700128627bed6de888db08a70012fe27bed6dec191b160700128627bed6decd4ff1b6700128627bed6dec18b18bc7001285f6b6f60c8d8db053700128627bed6dec1961127700128627bed6dec1930a36700128627bed6e0c191b1b6700128627bfb6dec191b12c700128627bed60c8d886069700128627bed6dec19020f97
  | 7, 10, 6 => 0x97f28627bed6dec191b10c8001285f6b0646c71434832794313dfbbed6dec191b1b6800128627bed774c191b16370012864ac4a6dec191b1b6794313df6b6f60c8d8db09b80013d21bbed6dec191b185700128627bed6dece4f49b67001285f6b6f60c8d8a5032794313df6bd76dec1955a36889efb5de36f60c8d8db0f9800128627bed7828d8db09e700128627bed6dec18b18d5700132650c4f7dadbd83236700119627bed6dec191b01a700128627b6f60c8d8860477
  | 7, 10, 7 => 0x128627bed75eea5b7b06700128627bed6dec191b17170012863b3ed6dec190b185700128632c4f7dadbd1b08a700128627bed6dec192d0a27001285b7b0646c71423832700128627bed6dec18ff199700128627bed6dec1952a36700128627b6f60c924b1847700132250c4f7d2dbd83236700128627bed6d6c191b1b6700128627bed736c18db0c77001285f6bb66dec191b0f9700128627bed782dbcff1367001285f6bb86deb691b1b6700128627bed6dec19312367
  | 7, 10, 8 => 0x128627bed6ded0cf4985700138650c4f7dadbd7d236700128627bed6dec195da36700128627c036dec191b163700128627bed6d4c191b1857001286403ed6deb68db0c7700128627bed6dec19389b6700124a27bed6dec191b19e794313df6b6f60c8d8c28f9800128627bed6dec191b11b700128627bed6dec19091b6700128627bea6dec191b1b670012863bc4f7dadbd832367001285f6b6f60c858db020700132250c4f7dadbd71236700128627bed6ccc191b0f97
  | 7, 10, 9 => 0x128627bed6dec191b1cc700128627bed6dec18ff1b6700132250c9779adbd8323679a128627bed6dec191b185800128627bed774b451b1b6700128627b065848d834847799128627bed6dec191b024800129227b6f60c8d8db0457001321f6b6f60c8d8d1032700130a50c4f7dadbd83236700113df6b063fc6d83481a794313debbcd6dec191b163800128627bed6dec19791fe794313df6b9b60c8d8db0db800128627bed6dec192a1fe700113df6b9b60c8d8db01a7
  | 7, 10, 10 => 0x1201f6b6f5b48d8db01a794313df6b6f60c8d8db11f800128627bed6dec19189b6700135250c4f7dadbd83236700128627bed6dece0f31b6700128627c057dadbd83236700128627bed78cdbd1b136700128627bed60c8d8bc869700134a27bed6dec195b226794313df6bd7774c191b1b6800128627bed6ded0cfc1b6700113db7b063fc6d82381a700128627bed60c8d87c869700128627bed782dbd33236700128627bed6deca51b136794313df6b6f60c8d8db0fb8
  | 7, 10, 11 => 0x128627bed6dec19330c770012ea27bed6dec1976a36700128627bed6de934db08a794313df6b6f60cb092d0f9894313df6b6f60c870db0f9800128627bed6dec191b1b1794313df6b6160c8d8db0c7800128627bed3fc6d845069700128627bed7368d8db08a700128627b6f60c8d8bc847700128627bed6de7806388a700128627b6f60c8d87c847700113df6b6f60c7f89b01a794313df6b6f60c8d8db0f58001285f6b7660c8d8db02c700128627bfc6dec191b1637
  | 7, 10, 12 => 0x113df6b6f46c7804501a700128627bed6dec191b107700134a50c4f7dadbd7d236700128627bed6ded0d379e9700132227bed6dec186381a700128627bed6dec191b00c794313df6b6f60c8d89b026889efb5b7b0646c6d8d10f3897f28627bed6dec191b0f9800128627bed60c8d8e8069700128627b6f3fc6d845047794313df6b6f60c9bd1b0f980012864ac6589edbd8323670013be27b6f60c8d8db04c700000250c4f7dadbd7d236600128a27bed6dec191b1b67
  | 7, 10, 13 => 0x128627bed782b251b163700113df6b6f60c8d80d00f700128627bed6dec191b184700128627bed6dec18f51b6794313df6b6f60c8d8b1912800128627bed6dec191b00b700128627bed6debf51b134700128627bed6dec191b15d700130e27c377dadbd83236700128627b6f60c8d8e8047794313df6b6f60c8d8b18e9800113df6b6f60c898db006700128627bed6de7f89b08a794313df6b6f60c924db0f9800128627c246deb451b12c70012864b3cd6dec191b1b67
  | 7, 10, 14 => 0x128627bed77cdbd61236700128627be96dec191b1b6700128627bed6dec18638a2794313df6b6f60c8d8db0f6800128627bed6dec191b0a3796113df6b6f60c8d8db0f3800128627bed722c191b14e700132250c4f7d0dbd832367001285f6b6f60c8d8e0032794313df6b6f60c8d8d68f9800128627b6f60c8d89e847700128627bed60c8d8a506970012863b43f7dadbd831b6797528627bed6dec191b119800113df6b6f60c9991b01a700113df6bbe6debb51b1b67
  | 7, 10, 15 => 0x128627bed6dec191b138700128627bed774c191b12f700113df6bbc6dec191b0f9794313df6b6f60c8d8db07b8001285f6b6f60ca5d1b032700128627bed6dec195b0c7700128627bed6bec18ff1b6700128627bed6deb68fc1b6794313df6b6f60c8d8b191980012858323636c1a423832700128627bed6dec19539fe700128627bed6deb891b1b670012863dbed6deb691b1b6700132250c4f7dadbc6388a700128627b6f60c8d8a5047799128627bed6dec191b0ee8
  | 7, 11, 0 => 0x94313df6b6f60c8d8b18f3800130e27bed6dec191b1a2700128627bed6dec191b0c4700113df6b6f60c8d85101a7001285f6b0646c4d834832700128627bed6dec48db0b8700128627bed6debfd1b1b6700128627bed6de9991b08a700128627bde6dec191b163700128627bed6dec19161b6700128627bed716c191b14e700128627bed6dec191b0af700132250c4f7dadbd83209797f28627bed6ded4183236800128627c30692c191b163700128627b9e6dec191b1637
  | 7, 11, 1 => 0x134627bed6dec19131b6700128627bed73adbd831b67001285b7b0646c4d823832700128627bed6dec8983236700128627bed6dec1943236700128627bed756d85831b6700128627b6f60c8d8b18e97001285f6b6f60c8d88303270012864bbcd6dec191b1b6794313df6b6f65c8d89b0f9800134a27bed6de898db08a700132227bed6de8d84501a794313df6b6f60c8d8db024800128627bf77dadbd83236700138650c4f7dadbd831fe700136e50c4f7dadbd832367
  | 7, 11, 2 => 0x128627bed77ce4db7a36700128627bed6dec196122d700113df6b6f60c7f8c281a700128627bed6dec193f127794313df6bd76dec19109b6800128627bed6dec18db0d3700124a27bed6dec19612367001286453ed6a0c191b163700128627bed6dec18fd9b6700128627bed6dec191b157794313df6b6f60c8d8db09a800132227bed60c8d8d1069700113df6b6f60cad91b01a700128627bfd7dadbd83236700128627bed6dec19089b6794313df6b6f66a8d8db0d88
  | 7, 11, 3 => 0x128627bed6dec191b18d794313df6b6f60c8d89b11680012ea50bed6dec191b032794313df6b6f60c8d89b118800136650c4f7dadbd83236700128627c317dadbd83236700128627bed6dec191b1d270012863c47289efb5b7b06700128627bed7b8dbd830c7700128627bed6de8d85108a700132250c4f7dad5d83236700128627bed6deba4db0c770012864ac4f6aac191b1b6700132227b6f60c8d8d1047794313df6b6f60c8d89b11a89e9286253ed6dec191b1b68
  | 7, 11, 4 => 0x113df6bdc6dec191b01a700128627bed782b351b1b6700128627bed6dec1955a16700113df6b6f5d28d8db01a700113df6bc5778dbd83236700128627bed6de7f8c288a797f28627bed6dec191b1fe8943259f6b6f60cb691b1b6800128627bed6dec191b0fb700113df6b6f60c6d86381a700128627bed6dec19610bc700113df6b6f60c8d89401a700128627bed6dec19059b6700128627bed6dead91b08a700128627bed6dec18db0d1700113df6b6f60c8d8a781a7
  | 7, 11, 5 => 0x128627bed6dec191b16e700128627bed6dec19459f8700128627bed6debf4db0c7700128627b6f60c918db047700128627bed6dec191b00a700128627bed6dec191b0f5700128627bed708dbd83236700128627bed6dec1961124794313df6b6f60c8d8ae0f98001285f6bbe6de8d8db032700128627bed6dec19610d5700128627c086dec191b1637001285f6b6f60c8d8b1832795128627bed6dec191b1b6800128627c246deb44ff1b6700128627bed6dec19452367
  | 7, 11, 6 => 0x128627bed6de6d86388a70012863ec4f7dadbd83236700128627bed6deb7d1b1b6700128627bed6dec1948927700128627bed6dec193a23670012c250c4f7dadbd83236700128627bed6dec190e0f9700128627bed774c1961236700128627bed6dec1907163700128627bed6dec18fc163700128627bed6dec192d236700128627be86dec191b1b6700128627bed6dec191b1ac79432563944f6dec191b1b6800126e27bed6dec191b1b6700128627bed6dec19402367
  | 7, 11, 7 => 0x128627bed6dec191b1b27001285f6b6f60caad1b032700128627bed6dec19248f97001286343ed6dec18c28c7794324a27bcd6dec191b1b6894313e1ebed6dec191b0f989dd34a27bed6dec191b1b6800113df6b6f5fa8d8db01a794313df6b6f60c7f8b190c800128627bed6dec191b19c700128627bed7b8dbd1b08a79432563b44f6dec191b1b6800128627bed6dec18ff195700128627b6f60cb09248477001286253ed6dec18ff1b6700128627bed60c8d8f59b67
  | 7, 11, 8 => 0x12863c44f7dadbd8323670013be27bd76dec18db0c7794313debbcd6dec1961236894313df6b6f60c8d8f00f98001285b7b0646c61423832700113df6b6f46c6d84501a7001285f6b6f60c8b4db032700128627bed60ca5d1b069700128627bed6dec19512367001249f6b6f60c8d8db032700128627bed6dec19349fe700128627bed6dec1977a36794313df6b6f60ca5cff0f9800128627bed6dec19049b67001285f6b0646c61434832794313df6b6f60c8d8db0238
  | 7, 11, 9 => 0x128627c217dadbd83236700128627bed6dec19249d0700128627b0646c4d834847700128627bed60c8d883069700128627b6f60cb112484770011a1f6b6f60c8d8c281a700128627bed6dec191b1d1700128627c30692c191b17f700128627bed6dec191b1d8700128627c257dadbd83236794313df6b6f60c8d897919800128627b6f60c924ff1b6700128627b6f60ca5d1b047700128627bed716c191b14b79a128627bed6dec194b9fe80012c227bed6dec191b0f37
  | 7, 11, 10 => 0x12861ebed6dec191b216700113df6bc06b6c191b1b6700138650c4f7dadbd83228700128627bb16b6c191b1b6700132e50c4f7dadbd83236700128627bed6dec04db0c7700128627b6f60c8d883047700128627bed6dec190d1b67001285f6b6f60c6d85e032700128627bed6dec191b00d700128627bed6aec191b1b67001285f6bb66dec191b163700128627bed6dec18f20b270013d2644377dadbd8323679a113df6bd76dec191b1b689a128627bed6dec18f31b68
  | 7, 11, 11 => 0x128627bed6decc5832c270013be27bd76debf51b1b670013d2394377dadbd831b6700132250c767dadbd8321670012ea50c4f7dac191b0697001286343ed6de8d8c288a700128627bed6dec1958236700128627bed706c191b136794313df6b6f60ca951b0a28001285f6b6f60c8d8cf0327001285f6b6f60c6d86a832700128627bed6dec191b10d700128627bed6ccc191b16370012864ac4f6dec18db0c7700128627c2a6dec191b1b67001286253ed6dec191b1847
  | 7, 11, 12 => 0x94313df6b6f656c191b0f9800128632c4f7dadbd831fe799128627bed6dec191b0f9800128627bed736c18f89b670012ea50c4f6dec191b047794313df6b6f60ca951b0a6800128627bed6dec191b140700113df6b6f6028d8db01a700128627bed6dec195fa367001285f6bba60c8d8db032794313df6b6f60c8d8db0ed800128627bed6dec191f1b6700128627bed6b6cd51b1b6700128627bed6dec191b1ca700128627bed6dec191b00e700128627bed6dec19039b67
  | 7, 11, 13 => 0x1285f6bb66deb451b1b6700128627bed60c8d8b1869794313e1bbed736c191b1b6894313df6b6160c8d8db0f98001285b7b064926d823832794313df6b6f60cb091b112800128627bed6dec1946236700132250c4f7dadbda19e9700125627b6f60c8d8db01a700113df6bbc6deb691b1b6794313df6b6f60c7f8b18f9800132250c4f7dada983236700128627bec6dec191b1b670013be27bd76de8d8db08a794313df6b6f60cb091b0e9800128627bed6dec19041b67
  | 7, 11, 14 => 0x128627bbe6de8d8db04779431ca27bed6dec18db0f9800128627bd46dec18ff1b67001285f6b6f60c8d8bf832700128627b6f60c8d8b1847700128627bed6dec011b1b6700128627bed782d6d1b13679a128627bed6dec18ff163894313dd8b6f60c8d8db0f9800128627bed6dec191b1be794317227bed6dec191b136800128627bed77c8d8db069700128627bed746c18f71b6700128627bed6dec211b1b6700128627bed782b2561236700128627bed6dec191b1ce7
  | 7, 11, 15 => 0x12864ac4f6de8d8db08a700128627bed6dec1928236794313df6b6f60cb091b119800128627bed77cdbd1b136794313df6b6f66a8d8db0f9894313df6b6f60c8d8db104800128627bed6dec1942236700128627bed6dec191b0e7700128627bed6dec196a236700128627bed6ccc19169b67001285f6b6f60c8d89783270013aa27bed6b6c191b0f9700132250c4f7b8dbd831fe79dd28627bed6dec18ff1b68
  | 8, 0, 0 => 0x128627bed6dec191b2161f3000250c4f7dadbd8cb0646c6da0004a189efb5b7b063fc798db400094313de0b6f60c8d8db047800139e50c4f7dadbd8323636d0002644a189efb5b7b0646c7c600000094313df6b6f60c8d8773800942fb5b7b0646c714db032800128627c087dadbd832c246d0002644a189efb5b7b5060c8da0004a189efb5b7b065a27f8db40009df28627bed6dec18db0c7800128627bed782c191b1b60d300025fca189efb5b7b0646c58e0004a189efb5c8b6f60c8d8c2c00094313df6b6f66ac191b1b68
  | 8, 0, 1 => 0x250c4f7dadbd830c7164e00272ca17dadbd8323636c0ca0004a189efb5832c246c6d834c0009431a627bed6dec191b1b68001285f6b6f60c8d8db032053000250c4f7aedbd8323636c11e0004a189efb5b7b5b60c6d863c0009912864544f7dadbd83236800128627c167dadbd8323630b000250c4f7dae59b7b063fc6da0004ef89efb5b7b0646c6d80d400094313df6bc16dec191b13680000027a4377dadbd8323636ce00250c4f7dadbd8323636c3920004a189efb5b7b065849fd1b400094313df6bd760c8d8db0698
  | 8, 0, 2 => 0x128627bed6dec196123626d12863b44f86efb5b7b0646c6da4004a189efb5b7b0646c6d87cc0009df28627bed6de8d8db08a800128627b786dec191b1b608f000227bed6ded6d8323636c06a0004a189efb5d836f60cb091b44a189efb5b7b0646c7a4db0c7900128627b6f60cb091b1b608f000250c4f7dadbd8323630a1a60004a189efb5b7b3546c7c4db40000012863b3ed6dec190b1b6700128627bf57dadbd831b618f000277ca189efb5b7afd46c6da250c7289f0ddf6b6f60c8d8db480094313df6bd76dec191b1368
  | 8, 0, 3 => 0x128647c4f7dadbd8323636d000250c4f7dadbdada3636c22a0004a189efb5b7b06584a451b400089efb5e0bbc6dec191b1b6800128627bed6dec191b18525f128627bed6dec191b1b626c4664004a193913df6b6f60c8d8db40009a128627bed6dec191b1b6800132250c4f7dadbd8323629d134a50c4f7dadbd8323636c3e64004c894313df6b6f60c8d8ff400000128627bed6ded0cf49b6700000250bed6dec1961236064e00250c4f7dadbd8323636c5e60004a189efb58323636c1a42e400000128627bed6d4c191b1b67
  | 8, 0, 4 => 0x129250c4f6dec191b1b608f000250c4f7dadbd8323626c22a0004a189efb5b7b0646c58c92400094313df6b6f6a0c191b1b680012863b44f7dadbd831fe36d000227bed6dec191b1b60340520004a192f13df6b6f60cb091b400094313db7b0646c6d84504780012864544f7dadbd8323633300027a4a189efb5b7b0636c31e0004a189efb5b7b065848d893c000943021f6b6f60c8d8db0328001285f6b6f60c8d8db03204f000250c4f7dadbd832363a06da250c4f7daf35b7b0646c6d87cc80094313df6b0646c6d8450698
  | 8, 0, 5 => 0x13aa50c4f7dadbd831fe36d000250c4f6dec191b1b608e0fa0004a191513df6b6f60c8d8db400094326a27bed6dec191b1b6800128627bed6decd98323636d000250c8089efb5b7b0646c3e60004f489efb5b7b0646c6d80d400000128627bed6dec191b10c700128627bed782dbd8323630b000250c4f86efb5b7b0636c31e0004a189efb5b7b0646c58cae4000942fc1f6b6f60c8d8db032800128627bed6dec191b1b6295000250c4f7dadbd832363e26da0004a189efb5b7b0646c6d861c00094313df6bba6dec191b1b68
  | 8, 0, 6 => 0x132227bed6dec191b1b6345000250c4f7dadbd9eb0646c6da0004a189efb5b7b065848d8c2c00094313df6b6f60cb095aa3680013d250c4f7dadbd1b1b6115000272ca189efb58323636c1a6000000942fb5b7b0646c71419380094313e253ed6dec191b1b6800128627bed6dec191b1b629b000250c4f7dadbd832364246da0004a17dadbd8323636c4d819400089f0ddf6b6f60c8d8db01a800128627bed6dec191b1e536d000250c4f7daf5db7b0646c6160004a189efb5b7b065848d823c00094313df6b6f60c8d89b12a8
  | 8, 0, 7 => 0x128627bed6dec196ba3636d000250bed6dec191b1b624e0ca0004a17dadbd8324046c6d819400000128627bed60cb091b069700128627bed6dec191b23136d000272ca189efb5b7b0646c4da0004a189f0ddf6b6f46c6d845400099128627bed6decb983236800128627bed6dec191b1b629d000250c4f7dadbd831e436c31e0004a189efb5b7b063fc6d819400094313df6b6f60c8d8ff1b6800139650c4f6dec191b1b608f000250c4f806fb5b7b0646c616250c4f7dadbda1b0646c6d87cc80094313df6b6f60c6d8d10c78
  | 8, 0, 8 => 0x134a50c4f7dadbd832361f3000250c4f7dadbd8323630a22a0004a18d513df6b6f60c8d8db44a189efb5b7b0646c898db0f9900128629c4f6dec191b1b608f0000004a189efb5b7b0646c5e5c004c894313df6b6f60c8d914400000128627bed6dec191b0f97001285f6b766dec191b1b60650000004a189edbd832c246c11dc0044f7dadbd8323636c6880d400000113df6b6f60c7f8db01a70012862cc4f7dadbd831b618f000250c977dadbd8323636c0ca0004a18d113df6b6f60cb091b40009431da27bed6deb891b1b68
  | 8, 0, 9 => 0x128627c087dadbd8323626d0000004a189efb5b7b0646c741c004a189efb5b7b0646c6d827c00094313df6bcd6dec191b0f989431da27bed6dec191b1b618f200250c4f7dadbd8db0646c6da0004a189f021b7b0646c6d823c000942fb5b7b0646c6d823832800128627bed6de8d8db1a21150002644a189efb5b7b0646c58e00000094313df6b6f3fc6d845380094313df6b6f60c8d89b119800128627c246dec1968a3636d000250c4f7daf05b7ac946c6da0004f494313df6b6f6028d8db400094313e043ed60c8d8db0698
  | 8, 0, 10 => 0x128627bed6dec191b1b6129000250c4f7dac191b1b626c1a60004a189efb5b7b0646c6d80fc00000128627bed6dec191b14a700128627bed6dec194ba3636d000250c4f7daef1b7b0646c6da0004a189efb5b7b0646c58c0d400094322227bed6dec191b1b6800128627bed6dec193f23626d000250c4f7dadbd832c936c31e0004c394313df6b6f60c8d8c2c00094313e1836f692c191b1b68001285f6b6f60c8d8db185065128627bed6dec196d23636c3e64004a192b13e1bb6f60c8d8db400094313df6b6f60c8d8c29828
  | 8, 0, 11 => 0x128627bed6b6d258323636d13d277ca189efb5b7b0646c6da4004a189efb5b7b0646c858b1c00094313df6b6f60c8d8db030800000250b6f60c8d8db047064e00250c4f7dadbd9730646c6da0004e594313df6b6f60c8d8c2c00094313db7b0646c6d89b047800128627c0b7dadbd8323636d000250c4f6dec191b1b608e10a0004a189efb5b7b0646c6d883400089efb5b7b065928d8db01a8001286343ed6dec191b1b6065000250c8a7dadbda830646c6da000000942fb58323636c1a419380099128627bed756dbd832368
  | 8, 0, 12 => 0x128627b6f60c8d8db12708f000250c4f7dadbda1b0646c3e60004a190113df6b6f5b48d8db400000132227bed6dec191b1a2700128627bed6dec191b22836d0002644a189f059f6b6f60c8da0004a189efb5b7ac946c6d845400094325e27bed60c8d8db06980012ea50c4f7dadbd8323636d000250bed6dec191b1b60640b20004a189efb58323636c49c34c00094313df6b6f60c8d8c294c800128627bed6dec191b1b6297128627bed6dec191b1e936c3e64004a17dadbd86b0646c6d8194000001285f6b6f60c8d89b0327
  | 8, 0, 13 => 0x128627bed6de8d8db0c7115000250c4f7dac191b1b60d211e0004a18c913df6b6f60c8d8db44a189efb5b7b4960c8d8db0f9994313df6bd76dec191b21636d200250c4f810fb5b7b0646c6160004a192f13df6b6f60c8d89b400099128627bed6dec191b069800128627bed6dec191b1b62c700027c4a189efb5b7b0646c6da0004a189efb5b7b0646c4d893c00094313e123ed6dec18db0c7800128633c4f7dadbd8323636d000250c9789edbd8323636c11e00044f7dadbd8323636c06809400089efb5b7b0646c6d86381a8
  | 8, 0, 14 => 0x128627bed722dbd8323636d000250c4f6dec191b1b630a11e0004a189efb5b7b0646c6d80ac4a189efb5b7b065a28d8db0f9900128627bed756dbd8323636d000250c4f7dadbda1b0646c52a0004a189efb5b7b0646c4d823c00094313df6b0646c6d8c2869800128627bed6dec1955a3636d000250c4f7dadbd832364126da0004a17dadbd8323636c0c815c0009df28627bed6dec18ff1b6800128627bed6dec191b2261f300027acc894313df6b6f60c8da0004a189efb5c2b6f60c8d89b400089f091f6b6f60c8d8db01a8
  | 8, 0, 15 => 0x12864f44f7dadbd8323636d0000004a189efb5b7b0652e8d9c0000094313d8323636c1a423b80094320227bed6dec191b163894313df6b966dec191b1b61f3200250c4f7dadbd8323636c17a000000942fb5b7b0646c6141938009431a227bed60c8d8db069800128627bed6dec196d2361f3000250c4f7dadbd8323630a4da0004a18f313df6b6f60c8d8db400094313e183ed6dec18db0c7800128627bed6dec197da3636d000250c4f7dadbdadb063fc6da0004a189efb5b7b0646c6d81c400094313e123ed6de8d8db08a8
  | 8, 1, 0 => 0x128627bed6dec1979a3636d000250c4f782ec5b7b0646c6da0004c894313df6bd76dec191b400000128627bed6dec191b106700128627bed6dec191b1b633d000250c6889efb5b7b0646c4da00044f860fb5b7b0646c6d80d400094313e0b3ed6dec191b1b6800000250c4f7dac191b1360d2f3d250c4f86efb5b7b0646c6da4004a189efb5c5b6f60c8d8db4000943201f6b6f60cb691b1b6800128627bed6ded998323636d000250c5789efb5b7a3636c22a0004a18d113db7b0646c6d823c00099128627bed782dbd832368
  | 8, 1, 1 => 0x13d250c4f7dadbd831fe36d000250c5c89efb5b7b0646c6da00000097528627bed6dec191b380094313e183ed6de8d8db08a800132250c4f7dadbd832c246d000250c4f7dadbd832363d23e60004a794313df6b6f60c8d8db400094313df6b6f60c8d8f008a800128627bed6dec191b1b60d3000250c4f846fb5b7b0646c6da0004a189efb5b7b065da6d863c00094325e27bed6dec191b185800128627bed6dec191b1b602f000250c4f7dadbd8323630a49e0004a189efb5b7a3636c2283f400000128627b6f60c8d89b0477
  | 8, 1, 2 => 0x9431da27bed6dec191b1b61f3200250c4f86efb5b7b063fc6da00000094313df6bbe6de8d8db380000128627bed6dec191b163700128627bed6dec1961236035000250c4f7dadbd8323630a11e0004f494313df6b6f60c8c4db44a189efb5e6b6f60c8d8db069900139a644a189efb5b7b0646d000250c4f7dae99b7b0646c6da0004a189efb5b7b0646c6d897c0009d528627bed6b6c191b1b6800128627bed6dec191b1b62ff000227bed6dec1976a3636c06a0004a18ff13df6b6f60c8d8db40009eb28627bed6dec191b1b68
  | 8, 1, 3 => 0x24944f7dadbd8323636ce00250c6889efb5b7b0646c6160004f394313df6b6f60c8d8db400000128627bed60c8d8c2869700000250c4f7dadbd832ab46ce00250c4f7daf05b7b0646c6da0004a189efb58323636c1a432c4ea94313df6b6f60c8d8db0f9900128627bed79adbd832362c7000250c4f7dadbd832c246c85a0004c894313df6b6f60c8d845400094313df6b6f5da8d8db08a80013d250c4f7dadbd83236363000250c4f7dadbda4b0646c3e60004a189efb5b7b0646c06808c0009a528627bed6dec191b1638
  | 8, 1, 4 => 0x128627bed6ded0d1b1e936d000250c4f7dadbd832e946c6da250c4f7dadbd8323636c3e419480094313df6b966dec191b0f9800128627bed6dec191b1fc36d134a50c4f7daf5db7b0646c6da4004a189efb5b7b0636c3e463c00094313df6b6f60c924db047800132250bed6dec191b1b6065000250c4f7daf5db7b0646c6da0004a18ecfb5b7b0646c858db400000128627b6f60c8d8c2847700128627bed6dec18ff1b63450000004a189efb5b7b0645a6d9c004a189efb5b7b065a28d87cc00094313df6b6f60c8d8638b28
  | 8, 1, 5 => 0x250c4f7dadbd8323633ce000004a189efb5b7b0636c355c004e599128627bed6dec191b400089efb5b7b0646c6d87c81a8001285f6b6f60c8d8db032035000272ca189efb5b7aed46c6da0004a189efb5b7b0646c6d808c4a189efb5ebbcd6dec191b1b6900128627bed6dec191b1b6351000250c4f7dadbd90b0646c6da0004a189f00df6b6f60c8d8db400094313df6b786dec191b1b6800128627bed6dec191b1b610f0000004a189efb5b7b0636c2f1c004a189efb5b7b065848d8db40009d928627bed6dec191b1b68
  | 8, 1, 6 => 0x128627bed6de8d8db0f9115000250c4f7dae4db7b0646c6da0004a189efb5b7b063e26d863c00094313df6b6f60c6d8638c38001285f6b6f60c8d90b1b60650000004a189edbd8324936c11dc004a189efb5b7b5060c6d863c00094313df6b6f686c191b163800128627bed6dec197ea3636d000250c4f7f8fb5b7b0646c6da27a4a189efb5b7b0646c6d863c80094313df6ba36dec18ff1b6800000250c4f7daee98323636ce00250c4f7dadbd8323636c1720004e694313df6b6f60c8d8db400094313df6b6f60ca1d1b1b68
  | 8, 1, 7 => 0x113df6b6f60c8d8f89b6035000250c8089efb5b7b065848da0004a189ef5de6b6f60c8d8db400089efb5b7b5060c8d8db01a800128627bed6f4dbd8323636d0002524a189efb5b7b0646c6da0004a191513df6b6f60c6d863c00000128627bed6dec191b12f700128627bed6dec19649fe36d0002534a189efb58323636c1a600000094313df6b6f60c8d8bfb80094313e0abed6dec191b1b6800128627bed6dec191b1b6109000250c4f7daf01b7b0646c6da0004a189efb5b7b0646c6d845400094313df6b6f60c8d9151b68
  | 8, 1, 8 => 0x128627bed6dec191b1c536d128627bed7aedbda1b0646c6da4004c394313df6b6f60c8d8db400091513df6b6f60c8d8db01a800128627bed6dec191b1b62b5000250c4f7dadbd8323636c0fa0004a18c313df6b6f60c8d8db400094313df6b6f60c8d8db18280013d250c4f7d0dbd8323636d000250c4f7dadd1b7b0646c6da0004a189efb5b7ada46c7a4db400094313df6b6f60c8d8db12a800128627bed6dec191b2262c7000250c7689efb5b7b0646c3e60004c894313e043ed6dec191b400094313df6b6f60c8d8db1aa8
  | 8, 1, 9 => 0x128627bed6dec191b1b6053000250c4f7dae59b7b0646c53a0004a189efb5b7b066028d8db400094313e183ed692c191b1b6800128627bed73cdbd8323636d000250c4f7dadbd831b629c31e0004a189efb5b7a363e26d84540009d528627bed6dec191b0f9800128627bed6dec618323636d0002644a189efb58323636c1a60004e194313df6b6f60cb091b400094313df6b6f60c7f8db0c7800128627bed6ded411b1b6115000250c4f890fb5b7b0646c6da0004a189efb5832363aa6d834c00094313df6b6f60cb191b1b68
  | 8, 1, 10 => 0x250c4f7daf0564a3636ce00227bed6dec191b1b629c06a250c4f7daf5db7b0646c898db480094313df6b6f60c8d8db112800128627bed60c8d8db0690350000004c8942fb5b7b0646c0c9c0044f7dadbd832363fc6d80d400099128627bed6dec191b136800128627bed6dec191b1b61d3000250c8a89efb5b7a3636c22a0004e594313df6b6f60c8d8db400094313df6b6f60c8d8c295c800128627b6f60c8d8db0470890002644a189edbd8323636c11e0004a189efb5b7b065b48d8b1c00094313df6bde6dec191b1b68
  | 8, 1, 11 => 0x250c4f7dadbd83236022e00250c807dadbd8323636c0ca0004a189efb5c936f60c8d8db400094313df6b6f60c8d89b01a800000250c4f7dadbd83236350e002694a189efb5b7b065848da0004a189efb5b7b0646c6d840400000128627bed6dec1961236700128627c267dadbd8323636d000250c4f6dec191b1b608e06a0004a189efb5b7b0646c6d8a6400094313df6b6f60c8d87c832800128627bed6dec195ba3636d0000004a189efb5b7b061f231dc004a189f091f6b6f60c7f8db400094313df6b6f60c8f11b1b68
  | 8, 1, 12 => 0x13aa27bed6ded6d8323636d000250c4f7dadbd8323636c3ce250c4f7daf5db7b065b48d8db48009912864bc4f7dadbd83236800128627bed6dec191b1e92c7000250c4f864fb5b7b0646c6da00000094313e1834960c8d8db380094313df6b6f46c6d8a708a800000250c4f7dadbd8328746ce00250c4f7dac191b21636c1a60004c894313df6b6f60c8d893c00000113df6b6f60c8d87c81a700128627bed6dec191b1b6233000250c5389efb5b7b0646c6da0004a189efb5b7a363fc6d845400094313df6b6f5b4b451b1b68
  | 8, 1, 13 => 0x132250c4f7dadbd8323608f000250c4f7e0fb5b7b0646c6da0004a189f0c1f6b6f60c7f8db400000128627bed6de8d87c88a700000250c4f7dae4db7b0646ce00250c4f7dadbd8327f46c6da000000943229f6b5060c8d8db380094313df6b6f60c9f91b1b6800128627bed6dec191b21626d13be50c4f7dadbd8323636c3e64004a189f0c1f6b6f60c848db400094313e043ed6dec191b1b6800128627bed79adbd832c246d000250c4f7dadbd96b0646c6da0004a189edbd8323642c6d823c00094313df6b6f60c8d8db0278
  | 8, 1, 14 => 0x250bed6dec191b1b6064e000004a189efb5b7b0646c569c004a189efb5b7b0646c6d89b400094313df6b6f60c8d8db042800132250c4f7dadbd8323630b000250c5589efb58323636c1a60004a189efb5be36f60c8d8db400094322627bed6dec191b1b6800128627bed760dbd8323636d128627bed7aedbd832363d26da4004a189efb5dd3065b48d8db400094325a27bed6dec191b1b6800128627bed6decb9831b618f128627bed6ded6d8323636c3e64004a189efb5b7b0646c6d83c400094313df6b6f692c191b1638
  | 8, 1, 15 => 0x128627bed700dbd8323636d0002644a18d113df6b6f60c8da0004a189efb5b7b3c60c8d8db400094313df6b6f60ca451b1b6800128627bed712dbd8323636d0000004a189efb5b7b0641c6d9c004a189efb5b7b065b48d897c00000132250c4f7dac191b069700000250c4f7dadbd831f836ce00250c4f7dadbd832d146c58e0004d2942fb5b7b0646c6d819400094313df6b6f60cbb4ff1b680013c650c4f7dadbd8323636d000227bed6decb98323636c06a00000094313df6b6f60c8d8e2b80000130e50c4f7dadbd832367
  | 8, 2, 0 => 0x128627bed6decb91b1b61150000004a189efb5b7b0646c3a5c004a192f13df6b6f60c8d8db400094313e233ed6dec191b1b6800128627bed6dec191b1b6321000250c4f7dadbd8323636c49e0004a189efb5b7b064808d8db400094313df6b966dec191b1638001285f6bcd6dec191b1b6065128627c137daf5db7b0646c6da4004a189efb5b7b0636c58c63c00000132250c4f6dec191b047700128627bed6ded19832c246d000250c4f7fcfb5b7b0646c6da0004a189efb5b7b4360cb091b400094313df6b6f60c8d8c281a8
  | 8, 2, 1 => 0x128627bed756dbd831b618f000250c4f7dadbdb0b0646c6da250c4f86efb5b7b0646c6d87cc80094313df6b6f60c8d8b196080012864044f7dadbd8323626d000250c4f7dadbd832c246c89a0004a189efb5c2b6f60c8d8db400094313df6b6f60c8d90b185800128627bed6dec191b1b60ed000250c8089edbd8323636c11e00044f7dadbd8323636c58c0d40009e928627bed6d4c191b1b6800128627bed6dec191b1b6099000250c4f7dadd9b7b0646c6da27a4a189efb5b7b0646c6d87cc80094320227bed60c8d8db0698
  | 8, 2, 2 => 0x113df6b6f60c8d8db01a02b0000004a189efb5b7b064fc8d9c004a189efb5b7b065b4b091b400094313df6b6f60c8d8db185800113df6bab6dec191b1b6035000250c4f7dadbd832b546c6da0004ef94313df6b6f60c8d87cc00094313df6b6f60c8d8db01e800133250c4f7dadbd8323636d0000004a189efb5b330646c6d9c004a189efb5b7a3636c58c45400094320a27bed6dec191b1b6800128627bed6dec191b1b608f0000004a17daed9b7b0646c6d9c004a189efb5a834960c8d8db400000128627bed6dec191b1197
  | 8, 2, 3 => 0x250c4f6dec191b1b608ee00250c4f7daeadb7a3636c22a0004d094313df6b6f60c7f8db40009a528627bed60c8d8db06980012864bc4f79adbd8323636d000250c6889efb5b7b0646c6da0004a189efb5b7b5b60c8d87cc00094313dfdbed6dec191b136800000250c4f7dac191b1b60d2f28627bed6dec191b1b63443e64004a18ed13df6b6f60c8d8b1c00094313df6b6f60c7f8db0f9800128627c167dadbd831b618f000250bed6ded0d8323636c0ca0004a189efb5b7b0644c858db400094313e113ed6dec191b1b68
  | 8, 2, 4 => 0x128627bed6dec1937a3636d000250bed6dec191b22636c0ca0004a189efb5b7b065848d8f4c00094313df6bcd60c8d8db069800128637c4f7dadbd8323636d000250c4f87efb5b7b0646c6da0004a189efb5b7b0d60c8d8db44b094313df6b6f60c8d8db0f9900000250c4f7dadbd8323626ce002754a189efb5b7b0646c58e0004d294313db7b0646c6d823c00094313e04bed6dec191b1b6894313df6b6f60c9691b1b61f3200227c167dadbd8323636c06a0004a189efb5b7b0636c31c34c0009e132250c4f7dadbd832368
  | 8, 2, 5 => 0x128627bed79adbd8323626d0000004a189efb5b7b062c631dc004a189f059f6b6f46c6d845400094313df6b6f60c7f8f89b689431da27bed7aedbd8323636d200250c8089efb5b7b0646c6160004a189efb5b7b5060c7f8db400000128627bed6dec1948a36700128627bcd6dec191b1b608f000227bed6dec191b1b60d206a0004a189efb5b7b065849991b400089efb5b7b0646c6d80d017800128627bed6dec191b1b6059000250c4f7dadbd8323636c2660004d294313df6b6f60c8d89b400097f28627bed6dec191b1b68
  | 8, 2, 6 => 0x129e50c4f7dadbd1b1b6115000250c4f7dadbd832163d26da0004a189f0bdf6b6f60c8d8db400094313df6b9660c8d8db14e800128627bed6dec1961236145000250c4f7dadbda4b065848da0004f494313df6b6f60c8d87cc00094313df6b6f46c6d8450698001285f6b6f60cb691b1b6065000250c8a89efb5b7b063fc6da00000094313df6b6f60c8d8c8380094313df6b6f60c8d8b1832894313e1bbed6dec191b1fe36d200250c4f7dadbd97b0646c6da0004a189efb5b7b0646c6d8d6c00094313df6b6f60c8d8db04e8
  | 8, 2, 7 => 0x128627bed6deca58323630b000250c4f7dadbd832363e06da0004a189efb5d9b6f60c8d8db400094313df6b6f65c8d8db136800128627bed6dec191b1b6057000250c4f86efb5b7b0646c3e60004a190113df6b6f60c870db400094313df6bc16dec18db0c7894313df6bcd6dec191b1b609d2002644a189f0f5f6b6f60c8da00000089efb5de36f60c8d8db380094313df6b0646c6d834863800000227bed6dec191b163034e00250c4f832fb5b7b065848da250c4f7dadbd832c946c6d87cc80094313df6b6f60cb891b1b68
  | 8, 2, 8 => 0x128627bed6dec191b1b60cb000250c4f6ded0d8323636c11e250c4f7dadbd8323636c3e463c800942fb5b7b0646c7a4db03280013c250c4f7dadbd8323636d000250c4f7e8fb5b7b0646c6da0004a18e113df6b6f60c8d8db400089efb5e0b6f60c8d8db01a800128627c0a7dadbd8323636d0000004a189efb5b7a362c6229c004a18c113df6b6f60c8d89b400094313df6b6f60cb4561236800128627bed6dec18ff1b629d000250c4f7dad0d8323636c1a60004a189efb5ebb6f60c6d863c00094313df6b6f60c8d9169b68
  | 8, 2, 9 => 0x128627bed6dec191b1b6249000250c9789efb5b7b064446da0004a189efb5e0b6f46c6d845400094313df6b6f60c8d8db0d5800128627bed6dec191b1a21f3000250c6389efb5b7b0646c58e00000094313df6b6f60c7f87cb80094313df6b6f60c8d8db0bc800128641c4f7dadbd8323636d000250c4f7dadbda1b0646c4da00044f7daf5db7b0646c6d80d40009a528627bed6dec191b185800128627bed72cdbd832c246d000250c4f7dadbd832c236c31e0004a189efb5b7b0646c6d85d400000128627bed6dec191b1857
  | 8, 2, 10 => 0x250c4f7dadbd8321c36ce00250c4f7f0fb5b7b0646c6da0004a189efb5ebb6f46c6d845400094313df6b6f670c191b1b6800128627bed6dec192d2361f3000227bed6dec191b1b6034046250c4f7dadbd8b30646c6d87cc800942fb5b7b4960c8d8db032800128627b6f60c8d9131b608f000250c4f7dadbd832363f46da0004a189efb5b7b0646c58c96400094313df6b6f60c8d8db15c800128627bed79adbd8323630b128627c247dadbd8323636c3e640044f7dadbd832c246c6d80d400094313df6b0646c898db0698
  | 8, 2, 11 => 0x128627bed60cb691b1b60d3000250c4f87afb5b7b0646c6da0004a189efb5b7ac246c6d845400099128627bed6dec191b01a800128627c167dadbd832362e5000250c4f7dadbd831b618e22a00000097f28627bed6dec191b380094313df6b6f60cb551b1b6800000250c4f7dadbd8326f46ce00250c4f7dadbd8323644c4da0004a189edbd8324946c6d823c00094313df6b6f60ca711b163800128627b6f60c8d8db047081128627bed6dec191b1b61f23ba4004b094313df6b6f60c8d87cc00094313df6b6f63ac191b1b68
  | 8, 2, 12 => 0x128627bed6decb9831fe36d000272ca189efb5e0b6f46c6da0004a18ed13df6b6f60cb091b400094313df6b6f60cb691b13680013a650c4f7dadbd8323636d000250c4f7dadbd832363c06da00044f7dadbd8323636c2280d400000128627bed6dec191b1ad700128627b6f60cb691b1b608f000250bed6dec1968a3636c0ca0004a189efb5b7b0646c6d870400094313df6b6f60ca5cff1b6800000250c4f7dadbd8324936ce00250c4f7dadbd1b1b611421e0004a189efb5b7b3960c8d8db40009a528627bed6dec19131b68
  | 8, 2, 13 => 0x128627bed6ded0d8323630b000250c4f7dadbd8323636c1c20004a189efb5b7b4060c8d8db400094313df6b6f60c8d8f79b6894313df6b6f60c8d8f89b61b1200227bed6e8dbd8323636c06a250c4f7dadbd832363fc6d863c80094313df6b6f6a4c191b1b6800128627bed6dec191b21536d000250c4f7dadbd832c946c3e600000094313df6b9660c8d8a73800942fb5cb36f60c8d8db032894313e183ed6dec191b1b61f32002644a189efb5b7b0646c85a0004a694313df6b6f60c8d8db40009430ddf6bcd6dec191b1b68
  | 8, 2, 14 => 0x132250c4f7dadbd8323636d000250c7689efb5b7b0642c6da0004a189f035f6b6f60c8d8db400094313df6b6f60c8d8ea9b6800128627bed756dbd831f136d0002644a189efb5b7b065e48da0004a189efb5bd36f46c6d845400094313db7b0646c7a4db047800139650c4f7dadbd831b618f0000004a189efb5b7b2e46c4d9c004ef94313df6b6f60c8d8b1c00094313df6b6f662c191b1b680013aa50c4f7dadbd832c246d000250c4f7dadbd1b1b61142120004f489f0ddf6b6f60c8d8db400094313df6b0646c7a4db0698
  | 8, 2, 15 => 0x128627bed6dec191b1b6181000250c4f7dadbd832c246c0ca0004a189efb5b7b065bc8d8db400094313df6bbe6ded6d1b1b6800134a50c4f7dadbd831e936d000250c4f7dadbd8323644c6160004a189efb5b7b5b60c8d8b1c0009cb13df6b6f60c8d8db01a800000250c4f7dadbd832c218ee00250c4f7dadbd832361f231e0004a189efb5b7b063fc6d8b1c00094313df6b6f60c8d8db044800128627bed6decad8323636d128627c377daeadb7b0646c6da650c4f7dadbd832ed46c6d87cc80094313df6b6f60c8d8f49368
  | 8, 3, 0 => 0x128627c247dadbd832361f300000044f7dadbd832c246c069c004a18eb13df6b6f60c8d8db400094313df6b876dec191b1b680012ae50c4f7dadbd8323636d000250c4f7dadbd8323636c1620004a189edbda4b0646c6d823c0009df28627bed6dec19169b6800128627bed6dec191b1b6035000250c4f7dadbd8323636c1d60004b694313df6b6f60c8d8db400089efb5b7b064788d8db01a80000027544f7dad6d8323636cf28627bed6dec191b1b61f23764004a189edbd8323636c11c20c00094313df6b4960c8d8db0698
  | 8, 3, 1 => 0x128627bed6dec191b1b61a1000250c4f7daf05b7a3636c4da0004a189efb5b7b0646c858db400094313df6b6f60c8d8db100800128627bed6dec191b0f91dd000250c4f7dac1968a3636c1a60004a189efb5b7b065b48d8c2c00000113df6b6f60c8d80d011700128627bed756dbd831fe36d000250c4f7dadbd8b30646c3e60004e594313df6b6f46c6d845400094313df6b6f692c191b136800128627c087dadbd831b618f000250c4f848fb5b7b0646c5e60004a18ecfb5b7b0646c6d819400000128627bed6dec191b15c7
  | 8, 3, 2 => 0x128627bed6dec1968a3626d000250c4f852fb5b7b0646c6da00000094313df6b6f60c8d870380094313df6b6f46c6d845080800128627bed72cc191b1b60d30000004a189efb5b7b0652e7f9c004a189efb5b7b0646c6d8ccc00000128627c3d7dadbd83236700128627bed79adbd832362b9000227c087dadbd8323636c06a00000094313df6b6f5848d845380094313db7b065a28d8db047894313df6b6f60c8d8db0f91c92002644a190113df6b6f60c8da0004ea942fb5b7b0646c6d819400094313e023ed6dec191b1b68
  | 8, 3, 3 => 0x128627c087dadbd1b1b6115000250c4f7dae59b7b0646c4da0004e199128627bed6dec191b400094313df6b6f60c8d8f4985800000250bed6dec18db0c7064e00250c4f7dadbd832f246c6da0004a189efb5b7b0636c4d863c00094313df6bc1692c191b1b680013be50c4f7aedbd8323636d000250c4f7dadf1b7b0636c31e0004a189ee59b7b0646c6d823c00094313e03bed6dec191b1b6800000250c4f7dadbd832363c0e00250c4f82cfb5b7b063fc6da0004a18a313df6b6f60c8d8db40009e928627bed6dec191b1638
  | 8, 3, 4 => 0x12862ac4f7dadbd8323636d000227bed6dec191b1b626c06a0004a189efb5b7b0646c838db400094313df6b6f60c8d8fc1b6800128627bed6dec191b1b613d000250c4f7dad6d832363e26da0004a189efb5b7b4360c7a4db400094313df6b6f612c191b1b6800128627bed6dec18ff1b60d3000250c4f7dad6da830646c6da0004a189efb5b7b0646c71419400094313df6bb16dec191b1b6800128627bed736dbd8323636d000250c4f7daea9b7b0646c6da0004a189f0ddf6b6f60c8d8b1c00094313e183ed6dec191b0f98
  | 8, 3, 5 => 0x250c4f7dad858323636ce00250c4f7dadbd8323634458e00000094313df6b6f60c7f8b1b80000128627bed6decad83236700128627bed6dec1976a361f30000004c894313df6b6f60c8d9c004a189efb5c7b6f60c8d8db400094313df6b6f692c191b185800000250c4f82cdbd831fe36ce00250c4f7dadbd832a746c85a0004a192f13df6b6f5d28d8db44f494313df6bd76dec191b1b690012864bc4f7dadbd831b618f000250c4f7dadbd831b624e31e0000007dadbd8323636c0c80d380000139627bed6debb51b1b67
  | 8, 3, 6 => 0x139250c4f7dadbd8323636d0000004a18e513df6b6f60c6d9c004a189efb58323636c1a431400094313df6b6f60c8d8db000800000250c4f762dbd8323636ce00250c4f7dadbd832d646c6da00049789efb5b7b0646c6d80d40009a528627bed6c2c191b1b6894313df6b6f60c8d8f89b61f3200227bed6dec191b1b624e06a0004a18ed13df6b0646c6d834c000001285f6b6f46c6d845032794313df6b6f6a0c191b1b61f3200250c4f7dadbd1b1b626c22a0004d299128627bed6dec191b400094313df6b6f60c9bd1b1e98
  | 8, 3, 7 => 0x128627bed6dec19612a546d000250c4f7dadbd1b1b624e22a0004a189efb5b7b0646c6d81bc00094313df6b6f60ca9d1b1b680013aa50c4f7dac191b1b60d3000250c4f7daf05b7b063fc6da0004a18ed13df6b6f60c8d89b400094313df6b6f60cb451b185800000250c4f7dadbd9aa3636cf2864544f7dadbd8323636c3e64004c894313df6bcd6dec191b400094313df6b6f60c6d863847894313df6bab6dec191b1b618f200250c8089efb5b7b0646c6da0004a18ed13db7b0646c6d823c00094313df6b6f60c8d87c8dd8
  | 8, 3, 8 => 0x250c4f7dac18db0c70d2f28627bed6dec191b1fe36c3e64004a189efb5b7b0646c3e472400094313e02bed7aedbd83236800128627bed6dec18ff1fc36d0002754a189efb5b7b0646c4da00000094313df6bc16de8d89b38009c328627bed6dec191b1b6800128627bed7aedbd831fe36d000277ca189efb5b7b065848da0004a189efb5cb36f60c8d8c2c00089efb5b7b0646c6d82381a80013aa50c4f6dec191b1b608f000250c4f7dadbd831b630a31e0004d29431da27bed6dec18db400094325e27bed6de8d8db08a8
  | 8, 3, 9 => 0x9a128627bed6dec191b1fe36d200250c4f7dadbdadb065848da00000094313db7b0636c31c23bca189f0ddf6b6f60c8d8db08a900128627bed7a6dbd8323636d000250c4f7f6fb5b7b0646c6da0004a189efb5b7b2960c8d8db40009ef28627bed6dec191b1b6800128627bed60c8d8db069065000250c4f7dadbd832c23fc6da00044f7dadbd8323636c6140d40009431a227bed6dec18db0c7894313df6b6f60c8d8db14e1f32000004a189efb5b7b0646c665c004a18ed13df6b6f60c8d8c8400089efb5b7b5b60cbb51b1b68
  | 8, 3, 10 => 0x227b6f60c8d8db047034e002644a189efb5b7b4360c8da0004e394313df6b6f60c8d8db400094313df6b6f46c6d8c288a800000250c4f7dadbd8323636ce00250c4f7dadbd8930646c6da00046889efb5b7b0646c6d80d400094313df6b6f60c8d89b032800000227bed60c8d8db069034e000004a189efb5b7b065e48d9c0000094313df6b6f60c4d863b80094313db7b0646c6d823832800128627b6f61ec191b1b608f000250c4f7dadbd832c946c58e0004a189efb5e336f60c8d8db400094313df6b6f46c6d8450478
  | 8, 3, 11 => 0x128627bed6dec191b1b632b000250bed6dec191b1b60640ba2694a189efb5e6b6f60c8d8db48009df285f6b6f60c8d8db032800128627bed6dec191b1b60410000004a189edbd1b1b611411dc004a189f081f6b6f60c8d8db40009431da27bed6dec191b185800128627bed79adbd8323636d000250c6889efb5b7a3636c22a0004a189efb5c9b6f6b6c191b400000128627bed46c6d845069700128627bed6dec191b16318f000250c4f7dadbd831fe36c22a00000089efb5b7b0646c4d80d38009a528627bed6dec191b1b68
  | 8, 3, 12 => 0x128627bed6debb56d23636d128627bed6decb98323636c3e64004a189efb5b7b0646c6d848400094313e1bbed6dec196123680012864544f7dadbd832361f3000250c4f7dadbd8323636c0620004a17dadbdadb0646c6d819400094313df6b6f60c8d8db0b880013aa50c4f7dadbd8323630b000250c4f848fb5b7b0646c58e0004a189efb5b7b0646c7c47cc0009e928627bed6dec1961236800128627bed6ded41832361f30000004a189efb5b7a3626c229c004c894313df6b6f60c8d913400094313e003ed6dec191b1b68
  | 8, 3, 13 => 0x128627bed6dec18db0c71790000004e194313df6b6f60c8d9c004a189efb5b7b0646c61419400094313df6b6f60cb611b1b6800128627bed6dec191b136259000250c4f7dadbda630646c6da0004e594313df6b6f60c7f8db400094313df6b6f60c6d8638ba800000250c4f7dadbd8318518ee00250c6089efb5b7b0646c6da0004a189efb5b7b0646c6d839c00099128627bed6dec196d236800128627bed6dec191b136245000250c4f7dadbd8323636c18e00000094313df6b6f60ca9d1b380094313df6b6f60cb351b1b68
  | 8, 3, 14 => 0x94313df6b6f60c8d8db1631f32002794a189efb5b7b0646c6da0004a189f0c1f6b6f60c8d8b1c00094313e143ed6dec191b1b6800128632c4f7dadbd8323636d000250c4f7dadbd832c246c68a00000094313df6b6f60cb08ff380000113df6b6f60c8d8c281a700128627bed6dec191b14e1f3000250c4f7dadbd9530646c6da0004a189efb5b7b4660c8d8db400094313df6b6f60c8d8ff0f9800128627bed6ded0d8323636d000270cd294313df6b6f60c8da0004a190113df6b6f60c8d8cac00094313e123ed6deb451b1b68
  | 8, 3, 15 => 0x250c4f848dbd68a3636ce00250c4f7defb5b7b0646c6da0004ef94313df6b0646c6d834c00094313e043ed6dec18ff1b6800128627bed6dec191b22636d0000004a189efb5b7a3630a229e50c4f7dadbd8323636c31c45480094313df6b064968d8db069800128627bf47dadbd1b1b6115000250c4f7dadbd832364386da0004a189efb5b7b0646c878db40009e9285f6b6f60c8d8db032800132250c4f7dadbd832363d3000277ca192f13db7b0646c6da0004a189efb5b7b0646c61492c0009df28627bed6ccc191b1b68
  | 8, 4, 0 => 0x250c4f7daea5b7b0636ce00250c4f7dadbd832da46c6da0004a189efb5adb0646c6d834c00000128627bed6dec191b195700000250c4a7dadbd8323636ce00250c5e89efb5b7b0646c6da0004ef94313df6b6f60c8d89b400094323227bed6dec191b1b6800132250c4f7dadbda4b0646d000277ca189edbd8323636c11e250c4f7daeadb7b0646c6d87cc80094313df9bed60c8d8db069800128627bed6dec1976a362c7000250c4f7dadbd8324946c6da0004a186efb5b7b0646c6d819400094313df6b6f60c8d8db0408
  | 8, 4, 1 => 0x128627bed6dec1944a3636d0002644a189efb5b7b065a28da0004a189efb5b7b5b60c8d89b400094313df6b6f60c8d8db152800128627bed6debb568a3636d128627c167dadbd8323636c3e64004a17dadbd8323636c688194000001285f6b6f60c7f8db032700000250c4f7daead831f136ce00250c4f7dadbd831fe36c4da0004a189efb5b7b06592b091b400094313db7b5b60c8d8db047800128627bed6dec7d8323636d000250c4f7dadbd91b0646c58e0004a189efb5b7b0646c6d840c00094313df6b6f60c8d8b190c8
  | 8, 4, 2 => 0x128627bed6dec196123618f000250c9789efb5b7b063fc6da0004a189efb5b7b0646c7b8db400094313df6b6f60c7f8db127800128627bed6dec191b136267000250c4f7dadbd832363d26da0004c894313df6bdc6dec191b400099128627bed72cdbd83236800128627bed7a8dbd8323636d128627bed6dec191b1b61f21a64004a189efb5b7b0646c6d800c00094313df6b6f46c780db08a800000250c4f7dadbd8322236ce002644a189efb5b7b0636c31e0004a189efb5b7b2e60c8d87cc00094313df6b6f60c8d8db0028
  | 8, 4, 3 => 0x128e50bed6dec191b1b606500027a4a189edbd8323636c11e0004a189efb5b7b0646c58c7cc00000128632c4f7dadbd8323670012ae50c4f7dadbd831b618f000250c4f7daf05adb0646c6da0004f494313df6b0646c6d834c00094313df6b6f60c6d86381a800132227bed6dec191b1b6035000250c4f860fb5b7b0646c5fe250c4f7dadbd8323636c49c8fc80094313df6b6f60c9391b1b6894317227bed6dec191b1b61f3200250c4f7dadbd8323636c3320004a189efb5b7b0636c31c60400094313df6b6f60c9991b1b68
  | 8, 4, 4 => 0x94313df6b6f60cbb51b1b6115200250c4f86edbd8323636c11e0004a17dadbd832c946c6d819400094313df6b6f60c858db0c7800132250c4f7dadbd1b1b6115000250c4f832fb5b7b0646c6da0004a189f04df6b6f60c8d8db40009e928627bed6dec191b13680013be50c4f7dadbd8323630b000250c4f7dadbd8323636c28a0004a189efb5b7b4960c8d8db400094313df6b6f60c7f8db047800128627c377dac191b1b60d3000250c4f848fb5b7b065848da0004a189efb5df36f60c8d8db400094313df6b6f60c8d8db0418
  | 8, 4, 5 => 0x128627bed6ded41832362c70000004a189efb5cdb0646c6d9c004a189efb5b7b065a28d8db400094324627bed6dec191b1b6800113df6b6f60c8d90b1b6035000250c4f7dadbd1b1b611406a0004c89431da27bed6dec191b400094313df6bab6dec191b0f9800128627bed6ded6d8323630b000250c4f7dadbd8329746c7fa250c4f7daf05b7b0646c6d87cc80094313e1bbed6dec191b136800128627bed6dec18ff1b630b000250c4f7dadbd832b646c6da0004a189efb5b7b0646c79cdb40009dd28627bed6dec191b1b68
  | 8, 4, 6 => 0x13aa644a189efb5b7b0646d000228c4f7dadbd8323636c06a0004a189efb5ee36f60c8d8db400094313df6b966dec191b1b6800128627b6f60c8d8db1a208f0000004a189edbd831fe36c11dc004a17dadbd8323636c31c194000942fb5b7b5060cb691b1b680012863444f7dadbd831fe36d000250c4f7dadbd832363e258e0004a18f513df6b6f60c8d8db400094313df6b0646c6d8d1069800128627bed6dec191b1e636d128627bed7aedbd8323636c3e640000094313df6b063fc6d834bcee94313df6bcd6dec191b1b69
  | 8, 4, 7 => 0x128627bed6dec1972a3636d000227bed6dec258323636c06a0004a1848fb5b7b0646c6d819400094313df6b956dec191b1b680013be50c4f7dadbd8323635b000250c4f82cfb5b7b0646c3e60004a18df13df6b6f60c7f8db400094313df6b6f60c8d8d1136800128627b6f60c8d8db04708b000250c4f7dadbd1b21636c22a00000094313df6b6f60c7f89b380094313e043ed6dec19049b6894313df6b6f60cb091b1b61f32000004a1900fb5b7ada46c6d9c004a191513df6b6f60c8d8b1c00094313e183ed6dec19612368
  | 8, 4, 8 => 0x128627bed6dec1976ac246d00027a4a189efb5b7b0646c6160004a189efb5b7b0646c7f8b1c4a189efb5ebb6f60c8d8f89b6900132250c4f7dadbd83236065000250c4f7dadbd832363d06da0004a189f091f6b6f60c838db400094313df6b6f60c8d87c869800128627c166dec191b1fe36d0000004a189efb5b7a363c0229e50c4f7daf5db7b5060c8d8db480094313df6bb56dec191b1b68000002644a189efb5b7b0618ee00250c4f7dadbd8323636c5820004a189efb5dc36f60c8d8db400094313df6b6f64ac191b1b68
  | 8, 4, 9 => 0x128627bed6dec191b1b60c5000250c4f6dec1964a3636c11e0004a18ed13df6b6f60c8d8db400094313df6b065928d8db0698001286343ed6dec191b1b630b000250c4f86efb5b7b0646c6160000009a513df6b6f60c898db380094320227bed6dec18db0c780012863944f7dadbd8323636d0000004c889efb5b7b0646c069e50c8a89efb5ebb6f60c8d8db480094313df6b6f60c8d8dd9b6894313df6b6f60c8d8db0f9115200250c5c89efb5b7b0646c3e600000094313df6b6f60c9991b380094313df6b6f60c8d8b194e8
  | 8, 4, 10 => 0x128627bed782dbd832361f3000250c4f7dadbd832363446160004a189efb58323636c31c34c00094313df6b6f690c191b1b6800000250c4f7dadbd831fe30ae002754a189efb5b7b0646c6da0004f49430ddf6b6f60c8d8db400000128627bed6dec195b23670012864544f7dad418323636d128627bed7aedbd832363fc6da40000099128627bed6de8d845380094313df6b6f60cb251b1368001286183ed6dec191b1b606512863444f7dadbd8323636c09240048089efb5b7b0646c6d80d400000128627bed6dec191b0a27
  | 8, 4, 11 => 0x128627c247dac191b1b60d3000250c4f7dadbd87b0646c6da0004a189efb5e0b065928d8db400000128627bed6dec18db0c7700128627bed6dec49831b618f000250c9789efb5abb0646c6da0004a189efb5b7b0646c4d863c000942fb5b7b065da8d8db032800128627bed6dec18ff1b6249000250c4f7dadbd831fe36c356250c4f7dadbd8323636c3e474c80094313df6bd76dec191b0f989cb28627bed6dec191b1b61f3200250c4f6dec191b1b618e11e0004a190113df6b6f46c6d845400094313df6b6f60cb311b1b68
  | 8, 4, 12 => 0x227bed6dec191b1b6034e00250c4f858fb5b7b0646c6da0004a189efb5b7b5460c8d8db400094313df6ba86dec191b1b6800128627c246dec191b1b608f000250c4f7dadbda7b0646c6da0004a189efb5b7b2e60c8d8b1c00094313df6b6f60c8d8db00680012863dc4f7dadbd8323636d000250c4f7dadbd832c246c3e60004a189efb5b7b3860c7f8db40009a528627bed6dec18db0c7800128627bed6dec18ff1fa36d0000004a189efb5ee36f60c8d9c004a189efb5b7b0646c6d819400000128627bed6deba51b1b67
  | 8, 4, 13 => 0x113df6bcd6dec191b1b6035000250c4f7dadbd8323636c06e0004a189efb5b7b065928d8c2c4a189f021f6b6f60c8d8db0f9900000250c4f7dadbd7ea3636ce00250c4f7dadbd8323636c5ca0004a189efb58323636c1a43044a189efb5b7b0646c6d87c8f3900128627bed6dec191b1b624b128627bed79adbd8323636c0ca4004d289efb5b7b0646c6d80d40009df13df6bd76dec191b1b6800128627bed6dec191b163297000250c4f7daf35b7b0636c31e0004a189f091f6b6f60c8d89b400094313df6b6f60c8d8db0db8
  | 8, 4, 14 => 0x128627bed782dbda1a3636d000250c4f7dadbda730646c6da0004d194313df6b6f60c8d8db4000001286343ed6dec191b185700133a50c4f7dadbd8323636d000250c4f860fb58323636c1a60004a189efb588b0646c6d834c00094325627bed6dec191b1b6800134a50c4f7dadbd1b1b6115000250c4f7dadbd832c246c7c60004a189f069f6b6f60c8d8db400094313df6b6f60c6d8638b8800128627bed6dec191b1b6107000250c4f7dadbd832361f222a0004a189efb5b7b5060cb091b400000128627bed6de8d8db08a7
  | 8, 4, 15 => 0x1285f6b6f60c8d8db0f9065000227bed6dec191b1b6034062250c4f7dadbd8323636c4d87cc80094313df6b6f60c8d8c28c7800128627c307dadbd8323626d000250c4f7dadbd8323636c48a0004a189efb5e6b6f46c6d84540000013be27bd76dec191b1b6700128631c4f7dadbd8323636d000277cc894313df6b6f60c8da0004a189efb5b7b0646c6d859400094313df6b6f60ca1d1b1f180012864544f7dadbd832c246d000250c4f860dbd8323636c11e0004a189efb5db36f60c8d8db400094313df6b9b60c8d8f49b68
  | 8, 5, 0 => 0x250c9589edbd8323636cf28627c377dadbd8323642c6da4004a189efb5b7b065848d8ff400094313df6b6f60ca711b1b6894313df6b806dec191b1b61f32000004a189efb5b7b0146c6d9c004a189efb5b7b2760c8d8db400099128627bed6ded6d83236800128627bed6dec195b23644d000250c4f7dac1976a3636c1a6250c4f7dadbd8323636c53889480094313df6b6f686c18db0c7800132250c4f7dadbd831fe36d000250c4f7daeadb7b0646c58e0004a189efb5b7b0646c6d896400094313df6ba06dec191b1b68
  | 8, 5, 1 => 0x128627c167dadbd832362c7000250c4f7dadbd8323636c0ea0004a189efb5c5b6f60c8d8b1c00094313df6b6f60cb08db127800128627bed6dec1976a3626d000250c4f7dadbd832361f23a6250c9789efb5b7b0646c6d87cc80089efb5b7b4360c8d8db01a800128627bed6dec18ff1b6035000250c4f7dadbd832ce46c6da250c4f7dadbd8323636c49c7cc8009cb28627bed6dec191b0f9800128627c247dadbd8323630b000250c4f7dadbdabb0646c6da0004a189efb5b7b065848d8a7400094313db7b065da8d8db0478
  | 8, 5, 2 => 0x128627bed6dec191b1b6247000250c4f6ded25832d146c6da00044f7dadbd8323644c6d80d44a189efb5b7b0646c6d87c847900132250c4f7dadbdaf30646d000250c8a7dadbd8323636c0ca0004a189efb5b7b0646c58c34c00094313df6b6f60c858ff1b6800128627bed6ded0d1b1b6115128627bed6dec191b1b6344402650c4f7daf5dd5b6f60c8d8db480094313df6bc16deb691b1b68001285f6b6f60c8d8f89b6065000227c377daf5db7b0646c6da0004a17dadbda830646c6d819400094313df6b6f60c898db0c78
  | 8, 5, 3 => 0x128627bf37dadbd8323636d13be694a189efb5b7b0646c6da4004a189efb5f336f60c8d8db44a189efb5b7b0646c6d8c28f9900128627c307dadbd8323630b000250c4f7daea5b7b0646c6da0004a189efb5b7b0646c6d81740009df28627bed6dec191b1b6800128627c087dadbd832361f3000250c4f7dadbd832da36c31e00000094313df6b6f60c8d8b938009e932250c4f7dadbd83236800128627bed6dec191b0f91e7000227bef7dadbd8323636c06a0004a189efb5b7b064968d8db400094313df6b6f60ca951b1b68
  | 8, 5, 4 => 0x250c4f7dadbd83236164e00250c4f6dec191b1b61f211e0004a18e513e1bbed6dec18db400094313e083ed6dec191b1b689431a227bed6dec191b1b61f3200250c4f80afb5b7b0646c6da0004a189efb5e936f60c8d8db400094313df6b6f6b6c191b1b6800128627bed60c8d8db0f90d3000250bed6dec191b1b629c0ca00044f7dadbd832da46c6d80d4000942fb5b7b0646c7f8db032800128627bed756c191b1f136d000250c4f7dadbd1b22636c22a0004c894313e1bbed6dec191b400094313df6ba76dec191b1b68
  | 8, 5, 5 => 0x250c4f7dadbd83236258e00250c4f84efb5b7b0646c6da0004a189efb5b7b0646c6d899c00094313df6b6f5b48d8db08a800128627bed6ded358323636d000250c4f7dae09b7b0646c6da000000942fb5b7b0646c3e419380094313df6bc16dec191b163800128627bed6dec191b1361f3000250c4f7dadbd8323636c6c60004a189efb5b7b063d26d863c00094313df6b6f60cbb51b185800128627bf57dadbd8323636d000250c4f7dadbd973065848da0004a189efb5b7b0646c888db40009ed28627bed6dec191b1b68
  | 8, 5, 6 => 0x132250c4f7dadbd83236015000250c4f7dadbdb530646c6da0004a189efb5a830646c6d834c00094313df6b6f60c8d8db014894313df6b6f60c8d8f49b61b72000004a189efb5b7b065388d9c004a189efb5c036f60c8d87cc00089efb5b7b0646c7a4db01a800128627b6f60c8d8e81b608f000250c4f7daf5db7b0646c58e0004a189f0cdf6b6f60c8d8db400094313df6b6f60c8d8db126800132250c4f7dadbd83236345000250c4f7dadbd1b1b611420600000099128627bed6dec18ff3ca189efb5e6b6f6b6c191b1b69
  | 8, 5, 7 => 0x94313df6b6f60c8d90b1b618f200250c4f7dadbda830646c4da0004f494313df6b6f60c8d8db400094322a27bed60c8d8db069800128627bed782dbd68a3636d000250c4f6dec191b1f136c11e00000094313df6b6f60cb0893b80094313df6b6f60cb091b16380012864bc4f7dadbd832361f3000250c4f7dadbda4b0636c31e0004a189edbda830646c6d823c00094320227bed6dec18ff1b6800128627bed6ded1d8323636d000250c4f7dadbdaf30646c6da0004a189efb5b7b0646c49c7cc00094313df6b0646c7c4db0698
  | 8, 5, 8 => 0x128627bed6decdd8323636d000250c4f7dadbd832361f211e0004a189efb5b7b065a26d863c00094313df6be46dec191b1b680012864544f7dadbd8323626d000250c4f86efb5b7b0646c6da0004a189efb5b7a4e46c6d845400094313e08bed6dec191b1b6800113df6b6f692c191b1b6035128627bed6dec1964a3636c27a4004a191513db7b0646c6d823c00094313df6b6f60cb1d1b1b6894f28627bed6dec191b1b6115200250c4f7dadbd832363e24da0004a189efb5b7a363d26d84544a189efb5b7b0646c6d8450699
  | 8, 5, 9 => 0x128627b6f60c8d8ff1b608f000250c4f7dadbda4a3636c22a0004a189efb5cb36f60c6d863c00000128627bed6dec19091b6700132250c4f7dadbd832c946d000250c4f7dadbd832362c622a0004a189efb58323636c53834c00094313df6b0646c7f8db069800128627bed756dbd832c246d128627bed7aedbd832363f86da40000094313df6b6f60ca951b3800942fb5b7b0646c6d819030800128627bed748dbd8323636d000250bed6decb98323636c0ca0004a189efb5b7b6360c8d8db44d294313e1bbed6dec191b1b69
  | 8, 5, 10 => 0x12864544f7daf058323636d0000004a189efb5832361f21a5c004a189efb5b7b0646c6d8d1400094313df6b6f60c8d8a7136800000250c4f7dadbd831fe36ce00250c4f7dadbd832363fc4da0004a189efb5b7b0646c74023c00094313e15bed6dec191b1b6800128627c1b7dadbd8323636d0002744a189efb5b7b0646c6da0004a189edbd8323636c53823c0009db28627bed6dec191b1b6800113df6b6f60cb451b1b6035000275cc894313df6b6f60c8da0004a18f313df6b6f60cb091b400094313df6b6f60c8d8c28f98
  | 8, 5, 11 => 0x128627bed6dec191b1b60150000004a189edbd832361f211dc004a189efb5e536f60c8d8db400094313df6bab6dec190b1b6800128642c4f7dadbd8323636d000250c4f810dbd8323636c58e0004a17dadbd8323636c58c19400094313df6b6f60c8d8db11f800128627bed6dec191b1b608b0000004a189efb5b7b064626d9c004a18d113df6b6f60c8d87cc00000128627c057dadbd83236700128627c167dadbd832c246d0002694a189efb5b7b063fc6da00044f7dae59b7b0646c6d80d400094313df6b6f60c8d8f21b68
  | 8, 5, 12 => 0x12863f44f7dadbd8323636d000250c4f7dae59b7a3636c22a0004a189efb5b7b5060c8d8c2c00094328227bed6dec191b1b6800128627bed6dec19612360d3000250c4f7daf35b7b063fc6da0004a189efb5b7b0646c6d8d2c00096128627bed6dec191b1b6894313df6bd76dec191b1b61152000004a189efb5b7b0646c6c5e50c4f7f0fb5b7b0646c6d87cc80094313df6b6f60c9691b1b680012862cc4f7dadbd8323636d0002644a189efb5b7b0646c31e0004a189efb5b7ad146c6d84540009df286253ed6dec191b1b68
  | 8, 5, 13 => 0x12864544f7dadbd8323630b000250c4f7dae8db7b0646c6da0004a17daeadb7b0646c6d819400097928627bed6dec191b1b6894313df6b6f60c8d8db0f91c12002644a189f091f6b6f60c8da0004a189efb5b7b0646c6d81dc00094313df6b6f60c8d90c9b6800000250c4f6dec191b1d008ee00250c4f7daea5b7b5b60c6da0004a18f913df6b6f60c8d8db40009a513df6b6f60c8d9131b680012864bbed79adbd8323636d000272ca189efb5b7b0646c58e0004a189efb5b7b065908d8db400094313df6b6f60c8d8f89858
  | 8, 5, 14 => 0x128627b6f65cc191b1b608f000250c4f7dadbd832363fc6160004a189efb5e5b6f60c8d8db400094313df6b6f60c8d8db05580013ae50c4f7dadbd8323636d0002754a189efb5b7b0636c31e00047689efb5b7b0646c6d80d400094313df6b6f60c8d8f69b6800128627bed6dec1964a3636d000250c4f7dacb98323636c1a600000094313df6b6f5c48d8db380094321a27bed6dec191b1b6800128e50c4f7dadbd8323636d000227bed6dec191b1bb36c06a0004a189f075f6b6f60c8d8db40009431da27bed6dec18db0c78
  | 8, 5, 15 => 0x99128627bed6dec191b1b61f3200250c7689efb5b7a3636c22a0004c894313e183ed6dec191b4000942fb5b7b0646c6d83483280013aa27bed6dec191b1b6035000250c4f7dafa1b7b0646c6da0004a189efb5b7b4360c7f8db400094313df6b6f65cc191b13680012864944f7dadbd8323636d000250c4f7daf05b7b065848da250c4f86efb5b7b0646c898db48000012864bbcd6dec191b1b6700128627c087dadbd832362c7000250c4f7dadbd8323636c0920004a189efb5b7b0646c614a74000943059f6b6f60c8d8db0328
  | 8, 6, 0 => 0x128627bed6dec19131fe36d0002754a189efb5b7a3636c22a0004a189efb5b7b4260c8d8db400000113df6b6f60c6d86381a700128627c367dadbd8323636d000250c4f7dadbda9b0646c6da0004a189edbd8323636c58c23c00094313df6b6f60cb3d1b1b689a528627bed6dec191b1b618f20025d4a189efb5b7b0646c4da0004a189efb58323636c58c34c00094313df6b6f60c6d863832800128627bed6dec191b1b60250002714a189efb5b7b0646c6da0004a189efb5b7b0646c6d863c00094313df6bd76dec19612368
  | 8, 6, 1 => 0x128627bf87dadbd832361f30000004a189efb5b7b064b48d9c0000094313df436f60c8d8db380094313df6b6f62cc191b1b6800128627bed6decad832ed46d000250c4f7f2fb5b7b0646c6da00000094313df6b6f60c8d805380099128627bed6dec1976a36800128627c247dadbd8323636d0000004a189f021b7b0646c58dc00000942fb5b7b0646c58c19380094313df6b6f60c8d8f99b6800128627bed6dec191b16326d000227bed6dec191b1b606406a0004a189efb5b7b0646c6d81cc4a189efb5b7b0646c6d87c81a9
  | 8, 6, 2 => 0x94325a27bed7aedbd8323636d200250bed782dbd8323636c0ca250c4f86efb5b7b0646c7a4db480094313df6bc16dec191b15a800128627bed6dec191b16324f000250c4f7dadbd832da3fc6da0004a189eeadb7b0646c6d823c00094313df6b6f46c6d845032894313df6b6f60c8d90b1b61f3200250c4f7dadbd831f13d26da0004a18af13df6b6f60c8d8db400094313df6b6f60c8d8db0d8800000250c4f7dadbcdb0c7114e00250c4f7dadbd8323636c3ba00000096128627bed6dec191b380094313df6bab60c8d8db0698
  | 8, 6, 3 => 0x128627bed6dec1968a36259000250c4f7dadbd9730646c61600000089efb5b7a3636c2280d380094313df6b6f60c6d8638b2800128627bed782dbd831f836d000250c4f7dadbd8323636c1fa0004a189efb5b7b0646c61483400094313df6b6f60c8d87c8e0800128627bed756dbd8323626d000250c4f7dadbd832364526da0004a189efb58323636c1a42f400000128627bed6dec19049b6700128627bed6dec191b1b60c1000250c9789efb5b7b0646c58e0004a189efb5b7b0646c6d801c00094313df6b6f60cb091b08a8
  | 8, 6, 4 => 0x128627bed6dec18ff1ee36d00024bc9289efb5b7b0646c6da0004a189f059f6b6f60c8d89b400094313df6b6f67cc191b1b6800128627bed6dec18ff1e936d000250c4f7daf41b7b0646c6da0004a189efb5b7b0646c58c23c00000128627bed6aec191b1b67001285f6b6f60cb091b1b6065000250c4f82cdbd8323636c11e0004a189f0c1f6b6f60c8d8db400094313df6b6f622c191b1b6800128632c4f86efb5b7b0646d000250c4f82cfb58323636c1a60004d294313df6bab6dec18db4000942fb5ebb6f60c8d8db0328
  | 8, 6, 5 => 0x128627bed71adbd8323636d000272ca189efb5b7b0646c6a20004a17daf05db36f60c8d8db400094313df6b6f60cbb51b1b6800132250c4f7dadbd832361f3000272ca189efb5b7b065848da0004a189f07df6b6f60c8d8db400094313df6b6f60c8d89b069800128627c2e7dadbd8323636d128627bed7aedbd8323636c1324004f994313df6b6f60c8d8db400094313df6b6f60c8d8c2963800128627b6f60c8d8db06908f000272c4f7dadbd832ed46c6da0004a189efb5e0bab60c8d8db400094313df6b6f46c6d8450838
  | 8, 6, 6 => 0x128627bed756dbd8323630b128627bed79adbd832ed46c6da4004a189efb5b7b2360c8d8db400094313df6b6f60c8d87c81a894320227bed6dec191b1b61f3200250c4f7dadbd832ab46c6160004a189efb5b7b0646c6d86ec00094313df6b6f60c8d8db10c800128627bed6dec191b13625f0000004a189edbd832362c611dc004a192f13df6b6f60c8d8cf4000942fb5b7b0646c6d84503280012863444f7dadbd832362c7000250c4f7dadbda4b063fc6da00000094313df6b0646c58c34bca189efb5b7b0646c898db0c79
  | 9, 0, 0 => 0x94313df6b6f60cb091b1b6894313df6bd76dec191b1b6894313df6bc16dec191b1b6800128627bed6dec191b163794313df6b6f60c8d8db069894313e0b3ed6dec191b1b6894313df6bab6dec191b1b6894313df6b6f60c8d8db163894313df6b6f65cc191b1b6800128627bed6dec191b0f9794313df6b6f60c8d8db14e894313df6b6f60c8d8ff1b6894322a27bed6dec191b1b6894313df6b6f60c8d8f89b6894313df6b6f6a0c191b1b6894313df6b6f60c8d8db0f98
  | 9, 0, 1 => 0x99128627bed6dec191b1b6800128627bed6dec191b185700128627bed6dec191b136700128627b6f60c8d8db04779431a227bed6dec191b1b6800128627bed60c8d8db069794313df6b6f60c8d8db185894313df6b6f60c8d8db047894325e27bed6dec191b1b6894313df6b6f60c8d8db1278001285f6b6f60c8d8db032794313df6b6f60c8d8db136894313e043ed6dec191b1b6800128627bed6dec196123679cb28627bed6dec191b1b6894313df6b6f60c8d8db08a8
  | 9, 0, 2 => 0x9d528627bed6dec191b1b689431da27bed6dec191b1b6894313df6b966dec191b1b6894313df6b6f60cb451b1b6894313df6b6f692c191b1b6894313df6b6f60c8d8f49b6894313df6b6f60cb691b1b6894313df6b6f60c8d9131b6894313df6b6f686c191b1b6894313df6bcd6dec191b1b689a528627bed6dec191b1b6800128627bed6dec191b1b6794320227bed6dec191b1b6800132250c4f7dadbd83236794313df6b6f60c8d90b1b6894313df6b6f60c8d8db01a8
  | 9, 0, 3 => 0x94313df6b6f60cbb51b1b6894313e183ed6dec191b1b6894313e123ed6dec191b1b6894313df6b6f60c8d8db0c7894313df6b6f60cb251b1b6894313df6b6f60c8d8db1a2800128627bed6dec18ff1b6794313e1bbed6dec191b1b689e928627bed6dec191b1b6894313df6b6f6b6c191b1b689df28627bed6dec191b1b6800128627bed6de8d8db08a700113df6b6f60c8d8db01a794313df6b6f60c8d8db032800128627bed6dec18db0c77
  | 10, 0, 0 => 0x128627bed6dec191b1b67
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x38380c8064c8060000000000003ff843861c38610000000000000700430418304100000000000038f8008204082000000000000007c7c07e0007e0000000000000003fc001fc001f00000000000000003ffffc00000000000000000000000003ffff
  | 0, 1 => 0x7064000033659000000000000000033019b30190000000000003fffccfe64cfe600000000000038f9bffffcc9a600000000000038f98c9a67ffff00000000000038f98c9a64c9a600000000000038f98c9a64000000000000000038f9800000c9a6
  | 0, 2 => 0x3fffc00003ffff0000000000003ff83fffffffff0000000000003fc03ffe03ffe000000000000038383f81fff81f0000000000000707ff7dfbf7df0000000000000007bc79e3c79e000000000000070673659b365900000000000007067365980000
  | 0, 3 => 0x3f00ff0000000000007e00000fff0000fc000000000001f0000000fffffffffffffffffff0000000fffffc0003ffffc00000000000fffffc00000000000000000000000003fffffffffffff0000000000003fffffffffffff0000000000003ffffffffc0000
  | 0, 4 => 0xe32ccccc8000000003365900001ff33ff34000000000cfe600001cd3333378f98c9a64c9a600001cd333334000000000c9a600001cd333334000000000000000001cd000000000000000c9a60000fc30f0f0fff843861c38610000fc30f0f0c0000000003861
  | 0, 5 => 0xfff000003fffc00003ffff0000fff000000000000003ffff0000fc0fffffc000000003ffff0000000ffff00000000003ffe00000fc0ff00fc000000003f81f000003cf0f0f0007bc79e3c79e000003cf0f0f0000000003c79e0000e32ccccc870673659b3659
  | 0, 6 => 0xffffffffffffffffffffff0000fffffffffffffffffc00000000fffffffff8f98c9a67ffff0000fffffffff8f8008207ffff0000ffffffffc0003fffffffff0000ffffffffc000000003ffff0000ffffffffc000000003ffff0000ffffffffc0000000000000
  | 0, 7 => 0xcc000ccccc870673659b365900cc000ccccc8000336598000000331cd3333340000c9a64c9a600330003333378f98c9a64c9a600330003333340000c9a640000000f0000f0f0c00003861c000000ff00000ff00000007e00000000ff0000000fc0000001fc0000
  | 0, 8 => 0xff000fffffc0003ffffc000000ff000fffffc0003ffffc000000ff000fffffc000000000000000ff0000000000003ffffc00000000000fffffc0003ffffc00000000000ffff000003ffe0000000000000ff00fc0003f81fc000000f0000f0f0f00003c79e00000
  | 0, 9 => 0xffff03f000000007c00000000000ffffffffffc0003fffffffff00fffff0000000003fffffffff00ff000fffffffffffffffffff00ff000fffffffffc00003ffff00ff000ffffff8f9bffffcc9a600ff000ffffff8f83ffffc082000ff000fffffc0003fffffffff
  | 0, 10 => 0xfffffff00000c03fc0001c00010f0ffc300000fff843861c38610f0ffc300000c03840001c0001ffff03ffffffc007fffffc0000ffffffffffffc007c00003fffffffffff0000fc007c00000001fffff03f000003fffffffffffffffff03f0000007c7c07e0007e0
  | 0, 11 => 0xf0f003c0000f0007bc79e3c79ef0f003c0000f00078001e0001ecccce320000c870673659b3659cccce320000c8006400198001933331cd3333340398c9a64000633331cd333334039800064c9a633331cd0000378f98c9a64c9a633331cd0000340398000640006
  | 0, 12 => 0xfffffff0000fc03fc00000001ffffffff0000fc0078001e0001efffffff0000fc0000000000000fffffff00000003fc001fc001fffff00000000003fc001fc0000ff00fff00000003fc00000001f0000fc00000ff8383f81fff81f0000fc00000fc0380001fc001f
  | 0, 13 => 0xfffffff0000fffc03ffe03ffe0fffffff0000ff8ffcc9bfcc9bffffffff0000fffffc387fc387ffffffff0000fc7ffc07ffc07fffffffff0000fc03ffffffc001ffffffff0000fc03fc001fffffffffffff0000fc03fc001fc001ffffffff0000fc03fc001fc0000
  | 0, 14 => 0xffff03f000f007c7c0060000600f0f003000f007c04006000060ffffffffffffc03ffffffc001fff00fffffff0003ffffe00001fffffffffffffc03fc001ffffffffff000ffff0003fc001ffffe0ffffffffffffc03fc001fc001ffffffff0000fffffffffffffff
  | 0, 15 => 0xcccc03200cc0070673659b3659cccc03200cc007064064000640fffffff0033fc0ffc01bfc01bf33331cd0033340f9801a6401a6333300d3333340c18c9a6401a033331cd3333340c1801a00c9a6333300d0033038f98c9a64c9a6333300d0033000c1801a0001a0
  | 1, 0 => 0xffff03f00ff000000000000000ffff03f0000007c7c07e0007e0ffff03c00f0007c7c07e000780ffff0000000007c7c07e000000ff0003f0000007c7c0000007e00000000ffff007c0007e03ffe0000000000ff007c0007e0007e0f0f003c00f0000078078000780
  | 1, 1 => 0xffff03f00ff038383f81fff81fffff03f00ff03fffccfe64cfe6ffff03f00ff03fffc0fe040fe0ffff03f00ff007c7fffffc07e0ffff03f00ff007c7c07e03ffffffff03f00ff007c7c07e0007e0ffff03f00ff007c7c07e000000ffff03f00ff007c7c0000007e0
  | 1, 2 => 0xffff03f33ff347c7ccfe6407e0ffff03f0fff0c7c7c3fe1c07e0ffff03f00fffc7c7c07ffc07e0ffffffffffffc7c7c07e03fffffffffc0ff00fc7c7c07e03f81ffffffff0fff0c7c7c07e003fe1ffff03ffffffc7c7c07e0007e0ffff03f00ff03fffffffffffff
  | 1, 3 => 0x1c00300078380080040800fffffff00fffc7ffc07ffc07ffffff0000000007ffc07ffc00000000fc000fffc7f8007ffc07ffffff1ff00ff347ffc07e6407e6fffffff00ff0c7ffc07e1c07e1ffff03ffffffc7c7fffffc07e0ff0003fff00fc7c7ff81fc07e0
  | 1, 4 => 0x30f1c10f0f0f8f803861c08200303fffffffff8f8008207ffff03031cd3333378f8008204c9a60303fc30f0f0f8f8008204386103031c10303078f98c9a64c9a603031c10303078f8008204082003030000000038f8008204000003001c10000038f80000000820
  | 1, 5 => 0xe000c00080000300183001ffff1ff03ff07fffc0fe040fe033331cd0333078f9809a0409a00f0ffc30f0f0fff840860438610f0f1c3030f07ff8408604086033331cd0303378f9808264082603ff1c1ffffff8f83ffffc082003331c13333378f80c9a640820
  | 1, 6 => 0xcccce320ccc087064364183641cccce320c0cc870643059830590ccce02ccccc870073659830410c0ce32ccccc870043041b36590c0ce020c0c0870673659b36590c0ce020c0c0870043041830410c0c00000000070043041800000c00e020000007004000003041
  | 1, 7 => 0xf00fc30f0f03ff843860038610f00fc30f000fff843801c38610f0cfc30c0c0bff843041838610f00fc3000003ff840000038610000fc00f0f0fff803861c386100000000f0f03fc003860038600000fc00f00ff8380381fc381f0000fc00f000f83803801c3801
  | 1, 8 => 0xf0ffc30f0f0fff843861c38610f0ffc30f0f0fff843861c00000f0ffc30f0f0fff840000038610f0ffc30f0f0c70043041830410f0ffc30f0f0c00000000000000f0ffc3000003ff843861c38610f0ffc00f000fff843861c38010f0f000000003ff843861c0000
  | 1, 9 => 0xf0f03cf0f0f3ff843861fc79e0f0ffff0fff0fff843861c3fe10f0ffc3ffffffff843861c38610f0ffc30f0f0ffffffffffffff0f0ffc30f0f0c007bc79e3c79e0f0ffc30f0f0fff9cf9e7cf9e70f0ffc30f0f0fff87ffffc38610f0ffc30f0f0fff843861fffff
  | 1, 10 => 0xf0f003c0f0ff3fc78387e0387efffffff0f0f0ffffc3861c38610ffffc3ffffffff87ffffc38610ff0fc3f0f0f3ff87c79e038610f3ffc33f3f3fff84f9e7c38610ffffc30fff0fff843fe1c38610ffffc30f0fffff84387fc38610f0ffffffffffff843861fffff
  | 1, 11 => 0x38380c8064000000001c0000003838000000c806303000c3030300018c1860c186fffffff0ffffffffc3fffc3ffffffffff0fff0ffffc3fe1c3fe100000000fff03fc003fe003fe0f0f0ffc0ff00f83f83f81c3f81fffffff0f0ffffffc387fc387f
  | 1, 12 => 0x33000000000038f9800000000000001c03333378f80c9a64c9a6303000c3333338c18c9a60c9a600000003333038c00c9a00c9a030301cc3330378398c9864c98600001c0ff00ff8383f81fcc8060000fc0ff00ff8380c8067f81f00001c03300378380c8064c806
  | 1, 13 => 0x333300c3030338f98c9a64c18633330000000038f98c9a64000033001cd3333038f98c9a00c9a633001cd3300378f98c8064c9a633301cd3030338f98c1860c9a63300fff0000038f9800003ffff33001cd0000038f9800000c9a633001cd0000000000000000000
  | 1, 14 => 0x33331cd3333378f9800000c9a633331cd3333378c00c9a00c9a033331cd3333378380c8064c80633331cd3333340018c1860c18633331cd333334000000000000033331cd0000038f98c9a64c9a633330003333038f98c9a64c9a033331c03300378f98c9a64c806
  | 1, 15 => 0x33331cd33333470673659b365933331cd333337ff9cf9e7cf9e733331cd333337fffccfe64cfe633331cd3333378ffcc9bfcc9bf33331cd3333378f9bffffcc9a633331cd3333378f98c9a67ffff33331cd3333378f98c9a64c9a633331cd3333378f98c9a640000
  | 2, 0 => 0x33ff1cd3333ff8f98c9bfcc9a63333fffffffff8f98c9a67ffff3333e32cccccb8f98c9a6736593333fcf3f3f3f8f98c9a64f9e733331ff33ff378f98c9a64cfe63333fff3333ff8f98c9a64c9bf33331cdffffff8f98c9a64c9a633331cd333337fffffffffffff
  | 2, 1 => 0x3f3ffcf33333f8f9cc9a7cc9a7ffff1ff3333378ffcc9a64c9a633fffffffffff8f9bfffffffff33ff1cdffffff8f9bffffcc9a633ff0000000038f9bffffc000033cc1cdcccccb8f9b36598c9a6333f1cd3f3f3f8f98f9e7cc9a633ff1cd33ff378f98cfe64c9a6
  | 2, 2 => 0xffff000000003fffccfe640000ff001ff000003fffc00000cfe600001c033ff37ff80cfe64cfe6cccc1f233cc37f3e4ce464ce463f3f1cf333f37ff9cc9e64c9e6fffffff3333ff8ffcc9bfcc9bfff00fff0000038ffc00000c9bfcccce323333cb8c64c9b98c9b9
  | 2, 3 => 0x3f3ffcf3f3f3fff9cf9e7cf9e73c3ce0e3c3c38701cf1c78f1c7fffffff33fffffffccfffccfffffff1ffffffffffffffffccfe6ffffffffffffffffccfe67ffffffff1ff33ff37fffffffffffffffff1ff33ff37fffccfe64cfe6ffff1ff33ff340000000000000
  | 2, 4 => 0xc0c0030c0c0c00063061830618c0c0030c0c0c00000000000000c0c00000000000063061800000c00003000000000600000306180000000c0c00000030600306000000000c000c00003001830018fffffff3fff3ffffcffe7cffe7fffffff3f3ffffffcf9ffcf9ff
  | 2, 5 => 0x33019800000000e00cc000000033000330190000e00c000c000030018330190000e000000000000000033019000000000000000000000000000000000cc00000003300033000c3c31f1c3c3c78fe30e3870e38c0c0030c0c0c070673659b3659
  | 2, 6 => 0xe00cc00c870673659b36590000e00cc00c800033019b30190000e00cc00c800033019800000000e00cc00c800000000330190000e00cc00c800000000000000000e0000000000033019b30190000000cc000000033019b30000000000c000c000033019b0018
  | 2, 7 => 0xfc0cc00fc0383301ff301fcccce32cc00c800673019b301900ffe00fffffc0003fffff30190000e00ff00fc0003f81ff301900cce00ccccc800033659b30190000ffffffffc00033019bffff0000fc0ff00fc00033019bf81f0000e32ccccc800033019b3659
  | 2, 8 => 0xc0c0030c0c0c000633619b0618c0c00000000000063361980000c000e30cc00c800633019b3619c0c0e30c0c0c00063061833619c000e3000000000600000336190000e00ccc0c800033619b36193333e0dcc33c80c1b31b9b31b90c0ce02cc0cc870073059b3059
  | 2, 9 => 0xcccc0070673659b36590000000cccc0070033640336400000000cccc0000000000000000000000000000700336400000000000000000007000000033640c0c0e30ccc0c800633619b3619c0c0e30ccc0c800033019b3019c0c0e00cc00c800633619b3019
  | 2, 10 => 0xe00cc00c870033659b3019000000000000070033659800000000e00cccc0070033640336590000e00cc00c870033019b36590000e000000007000000033659c0c0030ccccc0706336583365833331cdcccc34739b3646736460c0ce02cccc0870073641b3641
  | 2, 11 => 0xcc000000000007064000033640cc00e000000007064000033019cc000300000007064000030618cc000000000007064000000000c0c0e30ccccc870633659b36590000e00ccccc870033659b36590000e00ccccc800033019b30190000000cccc0070033659b3640
  | 2, 12 => 0xcc00ffffffffc706400003ffffcc00fff000000706400003ffffcc00e32ccccc87064000033659cc00e3200000070673659b3659cc00e320000007064000033659cc00e320000007064000000000cc00e320000000000000033019cc00e320000000000000000000
  | 2, 13 => 0xccc0030c0c0c07067061830618ccc00000000007067061800000cc00e32c0c0007067060033659cc00e32c000c07067001833659cc33e323333347064c9a673659cc0ce320c0c0870643041b3659cccce3200cc007064064033659cccce320000c870640019b3659
  | 2, 14 => 0xcc00e32cc00c800033019b3019cc00e3200000070673019b3659cc00e00cc00c870673019b3019cc000000000007067301980000cc00e32cc00007067300033659ccc0e32c0c0c07067061833659ccc0e32c0c0c07064000033659ccc0e320000007067061833659
  | 2, 15 => 0xcc00e32cccc007067364033659cc00e32cccc007064000033659cc00e320000007067364033659cc00000cccc007067364033640cc000000000007067364000000ccc0e32ccc0c870673619b3659cc00e32cc00c870673019b3659cc00e32cc00c87064000033659
  | 3, 0 => 0xcccc000ccccc87067365980000cccc00000000070673659b3659cccc0000000007067365980000cccc0000000007064000000000cccc0000000000003301980000cccc0000000000000000000000cc00e32ccccc870673659b3659ccc0e32ccccc07067365833659
  | 3, 1 => 0xcccc030c0c0c07067365980000cccc03000000070673659b0618cccc000c0c00070673659b0600cccc000c000c070673659b0018cccc1cd333334706736598c9a6cccce020c0c087067365983041cccc03200cc007067365980640cccce320000c87067365980019
  | 3, 2 => 0xcccc00000000070673659b3640cccce30ccc0c870673659b3619cccce00cc00c870673659b3019cccce00cc00c87067365980000cccce00cc00c800033019b3019cccce0000000070673659b3019cccc000cc000070673659b3000cccc030c0c0c070673659b0618
  | 3, 3 => 0xcccce32c0c0c070673659b3659cccce3200000070673659b3659cccce320000007067365980000cccce320000007064000033659cccce00ccccc870673659b3659cccc030ccccc070673659b3658cccc000cccc0070673659b3640cccc000cccc007067365980000
  | 3, 4 => 0xcccce32ccccc80003301980000cccce32ccccc80000000033019cccce32ccccc80063061830618cccce32cccccb8f98c9a64c9a6cccce32ccccc87004304183041cccce32ccccc80000000000000cccce32cccc0070673659b3659cccce32cc00c870673659b3659
  | 3, 5 => 0xcccce32ccccc870673019b3659cccce32ccccc87067061833659cccce32ccccc87064000033659cccce32ccccc87064000000000cccce32ccccc870033659b3659cccce32ccccc87003364033640cccce32ccccc800633619b3619cccce32ccccc800033019b3019
  | 3, 6 => 0xcccce32ccccc870673659bffffcccce32ccccc870673659b3659cccce32ccccc870673659b3659cccce32ccccc870673659b3640cccce32ccccc870673659b3019cccce32ccccc870673659b0618cccce32ccccc87067365980000cccce32ccccc87067364033659
  | 3, 7 => 0xccccff3cfcfcc70673659b3e79cccce3fccffc870673659b37f9ccccfffccccfc70673659b365fcccce32fffffc70673659b3659cccce32cccccbfffffffffffffcccce32ccccc8707ff7dfbf7dfcccce32ccccc87c7f37f9b37f9cccce32ccccc87067fffff3659
  | 3, 8 => 0xccffe32ccffc8706737f9b3659ccffe32ccccfc7067365ff3659ccccffffffffc70673659bffffccccffffffffc70673659b3659ccccfffccccc870673659bffffcccce32ffffc870673659bfff9ccccff2ffccfc70673659bfe5fcccce3efcfcf870673659bf7df
  | 3, 9 => 0xccffe32fffffc70673659b3659ccffe32ccccc87067fffff3659ccff000fffffc7067ffffc0000ccff0000000007067ffffc0000cccce32ffffc87067fff9b3659cccce32ffccfc7067fe5ff3659ccfce32fcfcf87067f7dfb3659cccfe32cfcfcc70673e79f3659
  | 3, 10 => 0xfcfce3eccfcc8707f37d9b37d9cfcfe33cccfc87c673679b3679fffffffccccfc73ff365ff365ffffffffccccfc70673659b3659fcfce3eccccf8707f365fb365fffffe3fccccc8707f3659b3659ccffffffffffc7067fffffffffccffe32fffffc7067fffff3659
  | 3, 11 => 0xffffe3fccffc870673659b3659ffffe32ccccc87c7f37f9b3659ffff03f00ff007c7f37f9807e0ffff0000000007c7f37f980000ffcce3fccccc87c7f3659b37f9ffffe3f00ff007c7c07e0337f9ff00e3f0000007c7c0000337f9cccce32ccffc87c6737f9b37f9
  | 3, 12 => 0x3c01e000000000000000000000000003c01e0000000f000000003c0003c000cfcfff3cfcfcfffe73e79f3e79cfcfff3cfcfcc70673659b3659ffffe3ffffffc7c7ffffff37f9ffffffffffffc7c7f37f9bffffffffe3fccffc87c7f37f9b37f9
  | 3, 13 => 0x3c780000000000000000000000000003c780c0c0030f0c0f00063c61e3c61e0f0f003f00ff07c07c07e3c07effffffff000fc03ffc01ffc01f0000000f000f0007bc79e3c79e0000000f000f00003c01e3c01e0000000f000f00000000000000
  | 3, 14 => 0xf000f00003c79e3c01e0000000f0f0000003c7803c79e0000000f000f00003c01e3c79e0000000000000000000003c79ec0c0030f0f0c00063c7983c7980f0ffc3f0f00c0387c781fc7810000000f0f0000003c7803c7800000000f0f0000000000000000
  | 3, 15 => 0xf00003c000000007bc79e3c79ef00003c000000007800003c79ef00003c0000000078000000000f00003c0000000000000000000f000000000000007800003c01ef0000000000000078000000000c0c0030f0f0f00063c79e3c79e0000000f0f0f00003c79e3c79e
  | 4, 0 => 0xf0c003c000000007b06183c79ef00003cc0c000007b06003c79ef00003cc000c0007b00183c79ef03003c3030300078c1863c79ef00f03c0f0f0c00783861fc79ef0f003c00f000007807803c79ef0f003c0000f00078001e3c79ef00003cf0f0f0007800003c79e
  | 4, 1 => 0xf0c003cf0c0f0007bc61e3c79ef00003cf000f0007bc01e3c79ef00003cf000f0007800003c79ef00003c000000007bc01e3c79ef000000f000f0007bc01e3c01ef00003cf00000007bc0003c79ef0c003cc0c0c0007b06183c79ef0c003cc0c0c0007800003c79e
  | 4, 2 => 0xf0f003c0000f0007bc79e0001ef0f0000000000007bc79e00000f0f00000000000000000000000f00003cf0f0f0007bc79e3c79ef0c003cf0f0c0007bc7983c79ef00003cf0f000007bc7803c79ef00003cf0f000007800003c79ef00003c000000007bc7803c79e
  | 4, 3 => 0xf0f0000f0f0f0007bc79e3c79ef0f0000f0f000007bc79e3c780f0f0030f0c0f0007bc79e3c61ef0f0000f000f0007bc79e3c01ef0f0000f000f0007bc79e00000f0f0000000000007bc79e3c01ef0f0030c0c0c0007bc79e30618f0f0fc30f0f0c007bc79e03861
  | 4, 4 => 0xf0f003cf0f0f3ff843861c3861f0f003cf0f0f00000000000000f0f003cf0f000007bc79e3c79ef0f003cf000f0007bc79e3c79ef0f003cc0c0c0007bc79e3c79ef0f003c000000007bc79e3c79ef0f003c000000007bc79e00000f0f003c000000007800003c79e
  | 4, 5 => 0xf0f003cf0f0f0007bc01e3c79ef0f003cf0f0f0007b06183c79ef0f003cf0f0f0007800003c79ef0f003cf0f0f00078000000000f0f003cf0f0f00003c79e3c79ef0f003cf0f0f00003c7803c780f0f003cf0f0f00003c01e3c01ef0f003cf0f0f00063061830618
  | 4, 6 => 0xf0f003cf0f0f0007bc79e3fffff0f003cf0f0f0007bc79e3c79ef0f003cf0f0f0007bc79e3c79ef0f003cf0f0f0007bc79e3c780f0f003cf0f0f0007bc79e3c01ef0f003cf0f0f0007bc79e30618f0f003cf0f0f0007bc79e00000f0f003cf0f0f0007bc7803c79e
  | 4, 7 => 0xf0f003cfffff0007bc79e3fffef0f003ff0fff0007bc79e3c7fef0f003cfffffc007bc79e3c79ef0f003cf0f0f3ffffffffffffff0f003cf0f0f0707ff7dfbf7dff0f003cf0f0f0007bf79fbf79ff0f003cf0f0f38ffbcfbe7cfbef0f003cf0f0f0007bfffffc79e
  | 4, 8 => 0xf0ff03cf0f0f0007bfffffc79ef0f003cfffff0007bfffe3c79ef0f003cfff0fc007bff9ffc79ef0fc03cfcfcf8007bf7dfbc79ef0f303cf3f3f4007bcfbe7c79ef0ff03cf0fff0007bc7fe3c79ef0ff03cf0f0fc007bc79ffc79ef0f0ffffffffc007bc79e3ffff
  | 4, 9 => 0x1c0f300f78383c81e7c81effff03ff0fff07c7fc7fe3c7feffff03ff0fff0007bc79e3c79effff03ff0ff007c7fc7e03c7e0ffffffff0f0fc03ffc79ffc79fffff03ff0f0f0007fc79e3c79ef0ff03cfffffc007bfffffc79ef0ff03cfffffc007bc79e3c79e
  | 4, 10 => 0xf3f31cd3333378ffbcfbe4c9a6f3f30000000038ffbcfbe40000f3f01fdf0f0f38ffbc79e3cfbef3331fd3333378ff8c9a67cfbef3001fd0000038ff800003cfbe33331cdf3f3378f9bcfa67cfa6f0f01fcf3f0f783fbcf9e7cf9e33331cdf333f78f9bc9be7c9be
  | 4, 11 => 0xe00000000000000003f01f0000e00fc00c80003f019bf019ffff1fff3fff7ffffcffe7cffef3ff1fdffffff8ffbfffffcfbef3f3fffffffff8ffbcfbe7fffff3f31fdf3f3f78ffbcfbe7cfbef3f31fdf3f3f78f98c9a64c9a6f3f303cf0f0f38ffbcfbe7c79e
  | 4, 12 => 0xcccce32fcccc87067f659bf6590000e00fc00f80003f01fbf01f0000e00fc00f800033019b30190000000f000f00003f01fbc01e0000e00cc00c80003f01fb301900000000000000003f01f800000000e00f000f00003c01e3f01f0000e00cc00c800033019bf01f
  | 4, 13 => 0xcccce32fcccf87067f65fbf65fcccce32fcccf870673659b3659cccc000f000f07067f65fbc01ecccce32ccccc87067f65fb3659cccc0000000007067f65f80000cc00e32f000f07067c01e3f65fcccce32ccccc870673659bf65fcc00e32000000706400003f65f
  | 4, 14 => 0xf0f003cf0f0f0007bc79e3c79ef000e3ccc00c8007b3019bf79ff00003c000000007b3019bc79ef000e3c000000007800003f79ff00003c000000007800003c79ef0000000000000078000000000f0f003cfcf0f0007bf79e3f79e0000e00fcf0c80003f799bf799
  | 4, 15 => 0xfcfc007003f7c03f7c0f0f0e3cfcf0f8007bf79fbf79ff0f0e3cfcf0f800033019b3019f0f003cfcf0f0007bf79fbf79ef0f003cf0f0f0007bf79fbc79ef0f0e00cc00c8007bf79fb3019f0f0000000000007bf79f80000f0f0e3cf0f0f0007bc79e3f79f
  | 5, 0 => 0xcccce32fcfcc87067f7d9bf7d9cccce32fcfcc870673659b3659cccc000f0f0007067f7d9bc780cccce32ccccc87067f7d9b3659cccc0000000007067f7d980000cc00e32f0f0007067c7803f7d9cccce32ccccc870673659bf7d9cc00e32000000706400003f7d9
  | 5, 1 => 0xfc0003c000000707c00003c79efc00e32000000707c000033659fc00000000000707c000000000f0f0e3cfcfcf8707bf7dfbf7dfcccce32fcfcf87067f7dfbf7df0000e00fcfcf87003f7dfbf7dff0f003cfcfcf0707bf7de3f7def0f003cfcfcf0007bc79e3c79e
  | 5, 2 => 0xfccce3eccccc8707f3659bf7dffccce3eccccc870673659b3659fccc03c000000707f3659bc79efccce32ccccc8707f3659b3659fccc000000000707f365980000fc00fff000000707c00003fffffc00e3e000000707c00003f7dffc00e3e0000007064000033659
  | 5, 3 => 0xfcf0e3efcf0f8707ff79fbf7dffccce3efcccf8707ff65fbf7dffc00e3efc00f8707ff01fbf7dffcf0e3ef0f0f0707fc79e3f7dffcf0e3ef0f0f07064000033659fcf003cf0f0f0707fc79e3c79efcf0e32000000707fc79e33659fcf0000000000707fc79e00000
  | 5, 4 => 0xfcfce32ccccc8707ff7dfb3659fcfce32ccccc870673659b3659fcfc000000000707ff7df80000fcfc000000000707c000000000fcfc0000000007067365980000fcf0e3efcfcf0707ff7de3f7dffccce3efcfcc8707ff7d9bf7dffc00e3efcfc00707ff7c03f7df
  | 5, 5 => 0xfcfc000fcfc00707ff7dfbf7c0fcfce3cfcf0f8707ff7dfbf79ffcfce32fcccf8707ff7dfbf65ffcfce00fc00f8707ff7dfbf01ffcfc03cf0f0f0707ff7dfbc79efcfc03cf0f0f0007bf79fbc79efcfc03cf0f0f0007bc79e3c79efcfc03cf0f0f07067365980000
  | 5, 6 => 0xfcfce3efcfcf8007bc79e3c79efcfce3efcfcf870673659b3659fcfce3efcfcf80000000000000fcfce3ef0f0f0707ff7dfbf7dffcfce3eccccc8707ff7dfbf7dffcfce3e000000707ff7dfbf7dffcfc03cfcfcf0707ff7dfbf7defcfce32fcfcc8707ff7dfbf7d9
  | 5, 7 => 0xfcfce3efcfcf8707ff7df80000fcfce3efcfcf8707fc79e3f7dffcfce3efcfcf8707f3659bf7dffcfce3efcfcf8707c00003f7dffcfce3efcfcf87067f7d9bf7d9fcfce3efcfcf8007bf79fbf79ffcfce3efcfcf87067f65fbf65ffcfce3efcfcf80003f01fbf01f
  | 5, 8 => 0x38003f800000000000000000003800000003f800ffffe3ffcfff87c7ff7ffbf7fffcffe3efffffc707fffffff7dffcfcffffffffc707ff7dfbfffffcfce3efcfcf8707ff7dfbf7dffcfce3efcfcf8707ff7dfbc79efcfce3efcfcf8707ff7dfb3659
  | 5, 9 => 0xfc00000000000000000000000000000000383800000000000000000ff00f38003f81e3f81e0000e00ff00cb8003f819bf8190000e00ff00c800033019b3019ffff03fff0003807ff8003f8000000000ff00038003f8003f8000000000ff00000000000000000
  | 5, 10 => 0xfc0ff00038383f8003f81f0000fc0f000f38383c01e3f81f0000fc0cc00cb83833019bf81f0000fc0cc00c800033019b301900fffc000ff03838007e03f81f0000fc00000ff8380001fff81f0000fc0000003838000003f81f0000fc00000000000000033019
  | 5, 11 => 0x38383f81ffc01e0000e00cc00cb8383f81ff30190000e00cc00c800033019b3019000003f00ff038383f81fc07e00000fc00000ff8383f81fc001f00000000000038383f81fc00000000000000000000330198000000000000000000000000000000
  | 5, 12 => 0xfc0000003838000003f81f0000000ff00f38383f81fff81e0000000ff00038383f81fff8000000e00fc00fb8383f81fff01f0000e00fc00f80003f01fbf01f0000000f000f38383f81ffc01e0000000f000f38383f81fc00000000000f000f00003f01fbc01e
  | 5, 13 => 0xfc0ff00ff8380c8064c8060000fc0ff00fc7c7c07e0007e00000fc0ff00fc00000000000000000fc0ff00038383f81fff81f0000fc0f000f38383f81fff81f0000fc0cc00cb8383f81fff81f0000fc00000038383f81fff81f0000fc00000038383f81fc0000
  | 5, 14 => 0xfc0ff00fc0003f01f800000000fc0ff00fc0003c01e3f01f0000fc0ff00fc00033019bf01f0000fc0ff00fc000000003f01f0000fc0ff00fc0003c01e3c01e0000fc0ff00fc00033019b30190000fc0ff00fc00033019800000000fc0ff00fc0000000033019
  | 5, 15 => 0xfc0ff00ff8383c01e3f81f0000fc0ff00ff83833019bf81f0000fc0ff00ff838000003f81f0000fc0ff00ff83800000000000000fc0ff00ff8003f8003f8000000fc0ff00fc0003f01fbf01f0000fc0ff00fc0003f01fbc01e0000fc0ff00fc0003f01fb3019
  | 6, 0 => 0xfc0ff00ff8383f81ffffff0000fc0ff00ff8383f81fff81f0000fc0ff00ff8383f81fff81f0000fc0ff00ff8383f81fff8000000fc0ff00ff8383f81ffc01e0000fc0ff00ff8383f81ff30190000fc0ff00ff8383f81fc00000000fc0ff00ff8383f8003f81f
  | 6, 1 => 0xfffc0ffffff8383ffffff81f0000fc0ffffff8383ffffff81f0000fffffffff8383f81ffffff0000fc0ffffff8383f81ffffff0000fc3ff0fff8383f81fff87f0000fc0ffffff8383f81fff81f0000fc0ff00fffffffffffffff0000fc0ff00ff8383ffffff81f
  | 6, 2 => 0xfc0ffc0ff8383fe1fffe1f3333fcdff33ff8f9bf9bfff9bf3333fcdff33ff8f98c9a64c9a633331cd3333378f9bf9bfcc9a60000fc0ff33ff8f83f9bfff9bf0f0ffc3ff0fffff87f87fff87ffffffffff00ff83fff81fff81ffffffff0000ff83fff81fc001f
  | 6, 3 => 0xcc00ff2000003f3e400003fe5fcc00ff200000070640000336590000fc0ffccfff383fe5fffe5f0000fc0ffccff8383f81fff81fcccce32ffcccbf067fe59bfe59cccce32ffccc870673659b36590000000ffcc03f003fe403fe40c0c0ff0ffc0ff83e3fe1fffe1f
  | 6, 4 => 0xcccce32cccccbf3e7fe5ff3659cccce32ccccc870673659b3659cccc000000003f3e7fe5fc0000cccc0000000007067365980000cc00ff2ff00fff3e7f81fffe5fcc00ff2ff00fc7064000033659ccccff2cccccbf3e73659bfe5fccccff2ccccc870673659b3659
  | 6, 5 => 0xfff0038003ff803ff80ccccff2ffccfff3e7fe5fffe5fccccff2ffccff8383f81fff81fccccff2ffccfc7067f65fbf65fccccff2ffccfc70673659b3659ccccff2ffccfc0000000000000ccccfc0ff00fff3e7fe5fff81fccccfc0ff00fc7067365980000
  | 6, 6 => 0xf0f0ffcf0f0f383fbc79e3ff9ff000ffc00000383f800003ff9f0000fc0fff0ff8383ff9ffff9f0000fc0fff0ff8383f81fff81f0000fc0ff00ff8383ff9fff81f0000fc0ff00ff8383f81ffff9ff0f003cfff0f3807bff9e3ff9ef0f003cfff0f0007bc79e3c79e
  | 6, 7 => 0xf0f0ffcfff0fc00633619b3619f0f0ffcfff0fc0000000000000f0f0fc0ff00ff83fbff9fff81ff0f003cf0f0f383fbff9ffc79ef0f003cf0f0f0007bf79fbc79ef0f003cf0f0f0007bc79e3c79ef0f000000000383fbff9fc0000f000ffcff00ff83fbf81ffff9f
  | 6, 8 => 0x3fc00000000000fcfcffefffcfff3ffffdffffdffcfcffefffcfc707ff7dfbf7dffcfcffefffcfc70673659b3659f0f0ffcfff0ff83fbff9ffff9ff0f0ffcfff0ff8383f81fff81ff0f0ffcfff0fc007bf79fbf79ff0f0ffcfff0fc007bc79e3c79e
  | 6, 9 => 0xff0003fc03f8003ffe00000000f0f003fc03c7803ffe00000000cccc03fc0336403ffe0000000000ff03fc0007e03ffe000ff0000000fffc00001ffffe00000000000003fc0000003ffe000000000000000000000000000
  | 6, 10 => 0x3fc03ffe03ffe00000000000003fc03ffe0000000000000000003fc0000003ffe00000000ff0003fc03ffe03f8000000000f0f003fc03ffe03c7800000000cccc03fc03ffe0336400000fff0000fffc03ffe00001f0000000000003fc03ffe000000
  | 6, 11 => 0xffff00000000003c7800000000ffff0070033640336400000000ffff007c0007e0007e00000000ffff0003fc001fc001f0000000ffff0000000000000000000000ff0003fc03ffe03ffe00000000f0f003fc03ffe03ffe00000000cccc03fc03ffe03ffe0
  | 6, 12 => 0xffff03fc0336403ffe00000000ffff03fc0000003ffe00000000ffff03fc000000000000000000ffff038003ff803ff800000000ffff038003f8003f8000000000ffff007003f7c03f7c00000000ffff000003c7803c7800000000ffff000003c78000000
  | 6, 13 => 0xffff03fc03ffe03ffe00000000ffff03fc03ffe03ffe00000000ffff03fc03ffe03f8000000000ffff03fc03ffe03c7800000000ffff03fc03ffe0336400000000ffff03fc03ffe0000000000000ffff03fc03f8003ffe00000000ffff03fc03c7803ffe0
  | 6, 14 => 0xfffffffc03fffffffe00000ffffffffffc03ffe03ffff0000000fffffffc03ffe03ffe00000000ffff03fffffffffffff0000000ffff03ff83fffffffff0000000ffff03ff87ffe1fffe10000000ffff03fc03fffffffe00000000ffff03fc03ffe03ffff
  | 6, 15 => 0x33331cdffff378f98c9a64c9a633331cd333337ff9bffe64c9a633331cd333337ff98c9a67ffe60f0ffc3ffff0fff87ffe1fffe10f0ffc3ffff0fff843861c3861ffff03fffff03fc7fffe03ffe0ffff03fffff007c7c07e0007e000ff000fffffffc03fffffffe0
  | 7, 0 => 0xcc00e32000003fc6400003fff9cc00e3200000070640000336590000e00ffffcbfc03fff9bfff90000e00ffffc800033019b30190000000ffff03fc03fff9bffe0c0c0030ffffc3fc63fff83fff80000000ffffc3fc03fff83fff833331cdffff37ff9bffe67ffe6
  | 7, 1 => 0xcccce32cccccbfc67fff9b3659cccce32ccccc870673659b3659cccc000000003fc67fff980000cccc0000000007067365980000cc00e32ffff03fc67ffe03fff9cc00e32ffff007064000033659cccce32cccccbfc673659bfff9cccce32ccccc870673659b3659
  | 7, 2 => 0xffff03fc03ffe03fffecccce32ffffcbfc67fff9bfff9cccce32ffffcbfc03ffe03ffe0cccce32ffffc87067f7d9bf7d9cccce32ffffc870673659b3659cccce32ffffc80000000000000cccc000ffff03fc67fff9bffe0cccc000ffff007067365980000
  | 7, 3 => 0xf0f003cf0f0f0007bc79e3c79ef00003c000003fc7800003fffef00003c000000007800003c79ef00003c00000000000000000000000000fffff3fc03fffe3fffe0000000fffff3fc03ffe03ffe00000000fffff00003c79e3c79e0000000ffff03fc03fffe3ffe0
  | 7, 4 => 0xf0f0000ffff03fc7bfffe3ffe0f0f003cf0f0f3fc7bfffe3c79ef0f003cf0f0f0007bc79e3c79ef0f0000000003fc7bfffe00000f00003cffff03fc7bffe03fffef00003cffff00007800003c79ef00003cffff000000000000000f0f003cf0f0f3fc7bc79e3fffe
  | 7, 5 => 0xfcfce3efffff8707ff7dfbf7dffcfce3efffff870673659b3659fc00e3e000003fc7c00003fffffc00e3e000000707c00003f7dff0f003cfffff3fc7bfffe3fffef0f003cfffff3fc03ffe03ffe0f0f003cfffff0007bc79e3c79ef0f003cfffff00000000000000
  | 7, 6 => 0xfc0ff00ff8383f81fff81f0000000000003ff83ffffc00000000fc0ffff03ff83ffe03ffff0000000ffff03ff83ffe03ffe00000fc0ff00ffff83f81ffffff0000fc0ff00ff8383f81fff81f0000fc0000003ff8000003fffffcfce3efffffbfc7fffffbffff
  | 7, 7 => 0xfc0ffffff8383ff9ffff9f0000fc0ffffff8383f81fff81f0000fc0fffffc70033659b36590000fc0fffffc00000000000000000000fffff3ff83ffffffffe0000000ffff03ff83fffffffe00000000ffff03fc03ffe03ffe00000fc0ff00ffff83ffffff81f
  | 7, 8 => 0xf000ffc000003fff800003ffffccccff2ffffffffe7fffffffffccccff2fffffc70673659b3659ccccff2fffffc0000000000000cccc000000003ffe7ffffc0000cc00ff2000003ffe400003ffff0000fc0ffffffff83fffffffff0000fc0fffffffc03ffe03ffe0
  | 7, 9 => 0xff00e320000007064000033659ff00000fffffffffc000000000ff00000000003fffc000000000ff000000000007064000000000ff000000000000000000000000f0f0ffcfffffffffbffffffffff0f0ffcfffffc0000000000000f0f0000000003fffbffffc0000
  | 7, 10 => 0xff00fff0000000000000000000ff00fc0000003fffc00003ffffff0003c000003fffc00003fffeff00000000003fffc00003ffe0ff00fc0000003fffc00003f81fff0003c000003fffc00003c79eff0003c000000007800003c79eff00e32000003fffc000033659
  | 7, 11 => 0xff00fff000000007800003f79fff00fff000000007800003c79eff00fff0000000078000000000ff00fff0000007064000033659ff00fff0000007064000000000ff00fff0000000000000033019ff00fff0000038f9800000c9a6ff00fff0000000003ffffc0000
  | 7, 12 => 0xff00fff000003ff8000003ffffff00fff000003fc0000003ffe0ff00fff00000383f800003ff9fff00fff000003838000003f81fff00fff000000707c00003f7dfff00fff000000707c00003c79eff00fff000000707c000033659ff00fff000000707c000000000
  | 7, 13 => 0xff00fff000003fffffffffffffff00fff000003fffc00003ffffff00fff000003fffc00003ffffff00fff000003fffc00003ffe0ff00fff000003fffc00003f81fff00fff000003fffc00003c79eff00fff000003fffc000033659ff00fff000003fffc000000000
  | 7, 14 => 0xff33fff3333378f98c9a64c9a6ff331cd333337fffcc9a64c9a6ff0ffff0f0f0ffffc3861ffffffffffff00ff03fffc07e03fffffffffff0000fffffc001fffffffffffff0000fffffc001fc001ffffffff000003fffc00003ffffff00ffffffffffffc00003ffff
  | 7, 15 => 0xffcce32ccccc870673659b3659ffcc000000003ffff365980000ffcc0000000007067365980000ff00fffcccc03ffff36403ffffff00fffcc00cbffff3019bffffff00fffcc00c800033019b3019ffc0fffc0c0c3ffff06183ffffff33fff333337fffcc9a67ffff
  | 8, 0 => 0xffccfffcccccbfffc00003ffffffccfffccccc8707f3659bf7dfffccfffccccc870673659b3659ffccfffccccc80000000000000ffccfff000003ffff3659bffffffccfff000003fffc00003ffffffccfff0000007067365980000ffcce32cccccbffff3659b3659
  | 8, 1 => 0xfff0fff000003fffc00003fffffff0fff000000007bc79e00000fff003cf0f0f3ffffc79e3c79efff003cf0f0f0007bc79e3c79efff0000000003ffffc79e00000ff00ffff0f003ffffc7803ffffff00ffff000f3ffffc01e3ffffffccfffcccccbffff3659bffff
  | 8, 2 => 0xfffcffffcfcf870673659b3659fff0ffff0f0f3ffffc79e3fffffff0ffff0f0f3fffc00003fffffff0ffff0f0f0707fc79e3f7dffff0ffff0f0f0007bc79e3c79efff0ffff0f0f07067061833659fff0ffff0f0f00000000000000fff0fff000003ffffc79e3ffff
  | 8, 3 => 0xff00fff000003fffff81ffffffff00fff000003fffc00003ffffff00fc0ff00fffffff81fff81fff00fc0ff00fffffc000000000ff00000000003fffff81fc0000ff00fffff0003fffff8003fffffffcffffcfcfbfffff7dfbfffffffcffffcfcf8707ff7dfbf7df
  | 8, 4 => 0xfff0ffffff0ffffffff9ffffffffccfffffccfffffffe5ffffffffccfffffccfc70673659b3659ff00fffff00fffffff81ffffffff00fffff00fffffc00003ffffff00fffff00ff8383f81fff81fff00fffff00fc70673019b3659ff00fffff00fc0000000000000
  | 8, 5 => 0xff00fffffff03fffc00003ffffff00fffffff03fc03ffe03ffe0ff00fffffff007067364033659ff00fffffff000000000000000ff00fff000003ffffffe03ffffff00fff000003fffc00003ffffff00000ffff03ffffffe03ffe0ff00000000003ffffffe000000
  | 8, 6 => 0xffff0000000000000000000000ff00ffffffffffffffffffffffff00ffffffffc0000000000000ff00000000003ffffffffc0000fff0ffffffff3fffffffe3ffffffccfffffffcbfffffff9bffffffccfffffffc870673659b3659ff00fffffff03ffffffe03ffff
  | 8, 7 => 0xffff000000000007bc79e00000ffff0000000000078000000000ffff0000000007067365980000ffff0000000007064000000000ffff0000000000003301980000ffff0000000038f98c9a640000ffff00000000003fc001fc0000ffff000000000000000003ffff
  | 8, 8 => 0xffff00000000383fbff9fc0000ffff0000000038383f81fc0000ffff000000000707ff7df80000ffff000000000707fc79e00000ffff000000000707f365980000ffff000000000707c000000000ffff000000000007bf79f80000ffff0000000000078000000000
  | 8, 9 => 0xffff000000003ffffffffc0000ffff000000003ffffffe000000ffff000000003fffff81fc0000ffff000000003ffffc79e00000ffff000000003ffff365980000ffff000000003fffc000000000ffff000000003ff83ffffc0000ffff000000003fc03ffe000000
  | 8, 10 => 0xffff03f00ff03ffffffffc07e0ffff03f00ff007c7c07e0007e0fffffff0000ffffffffffc001fffff03f000003ffffffffc0000ffff000ffffffffffffffc0000ffff000fffffc0003ffffc0000ffff000000003fffffffffffffffff000000003ffffffffc0000
  | 8, 11 => 0xffffe00cc00c800033019b3019ffff030c0c0c3fffffffff0618ffff1ff33ff37ffffffffccfe6ffff1cd333337ffffffffcc9a6ffff1cd3333378f98c9a64c9a6ffff1cd3333340000000000000fffffc30f0f0fffffffffc3861fffffc30f0f0fff843861c3861
  | 8, 12 => 0xffffe32cccccbffffffffc0000ffffe32ccccc8707ff7dfb3659ffffe32ccccc870673659b3659ffffe32ccccc80000000000000ffffe32000003fffffffff3659ffffe320000007064000033659ffff000cccc03fffffffff3640ffffe00cc00cbfffffffff3019
  | 8, 13 => 0xffff03c000003fffffffffc79effff03c000003ffffffffc0000ffff03c000000007800003c79effff03c0000000078000000000ffff03c0000000000000000000ffff000f0f003fffffffffc780ffff000f000f3fffffffffc01effffe32cccccbfffffffff3659
  | 8, 14 => 0xffffe3efcfcf870673659b3659ffff03cf0f0f3fffffffffc79effff03cf0f0f3ffffffffc0000ffff03cf0f0f0707ff7dfbc79effff03cf0f0f0007bf79fbc79effff03cf0f0f0007bc79e3c79effff03cf0f0f070673659b0618ffff03cf0f0f00000000000000
  | 8, 15 => 0xfffffc0ff00ffffffffffc0000fffffc0ff00ff8383f81fff81ffffffc0ff00fc70673659b3019fffffc0ff00fc0000000000000fffffc0000003ffffffffff81fffff000ff0003ffffffffff800ffffe3efcfcfbffffffffff7dfffffe3efcfcf8707ff7dfbf7df
  | 9, 0 => 0xffff000ffff0070673659b3640ffff000ffff000000000000000ffff000000003fffffffffffe0ffff000000003ffffffffc0000ffffffcfff0fffffffffffff9fffffff2ffccffffffffffffe5fffffff2ffccfc70673659b3659fffffc0ff00ffffffffffff81f
  | 9, 1 => 0xffff03cfffff3ffffffffffffeffff03cfffff0007bc79e3c79effff03cfffff00000000000000ffffe32ffffcbffffffffffff9ffffe32ffffc870673659b3659ffff000ffff03fffffffffffe0ffff000ffff03ffffffffc0000ffff000ffff03fc03ffe03ffe0
  | 9, 2 => 0xfffffff000003ffffffffffffffffffff000003ffffffffc0000fffffff000003fffc00003fffffffffff000003fffc000000000fffffff00000070673659b3659fffffff0000000000000000000fffffc0ffffffffffffffffffffffffc0fffffc0000000000000
  | 9, 3 => 0xfffffffffff000000000000000fffffffff00ffffffffffffffffffffffff00fc0000000000000ffffffff0f0f3fffffffffffffffffffff0f0f00000000000000fffffffcccccbffffffffffffffffffffccccc870673659b3659fffffffccccc80000000000000
  | 9, 4 => 0xffffffffffffc7c7c07e0007e0ffffffffffffc03fc001fc001fffffffffffffc007c000000000ffffffffffffc0003ffffc0000ffffffffffffc000000003ffffffffffffffffc0000000000000ffffffffffffc0000000000000fffffffffff03fffffffffffff
  | 9, 5 => 0xfffffffffffff8f98c9a640000fffffffffffff8f9800000c9a6fffffffffffff8380c8064c806ffffffffffffffffc3fe1c3fe1fffffffffffffff843861c3861ffffffffffffc7004304183041fffffffffffff8f80082040820ffffffffffffc7ffc07ffc07ff
  | 9, 6 => 0xffffffffffffc0000000000000ffffffffffffc0063061830618fffffffffffffff9cf9e7cf9e7ffffffffffffffffccfe64cfe6fffffffffffff8ffcc9bfcc9bffffffffffffff8f9bffffcc9a6fffffffffffff8f98c9a67fffffffffffffffff8f98c9a64c9a6
  | 9, 7 => 0xffffffffffffc7064000033659ffffffffffffc7064000000000ffffffffffffc70033659b3659ffffffffffffc7003364033640ffffffffffffc00633619b3619ffffffffffffc00033019b3019ffffffffffffc0003301980000ffffffffffffc0000000033019
  | 9, 8 => 0xffffffffffffc70673659b3659ffffffffffffc70673659b3640ffffffffffffc70673659b3019ffffffffffffc70673659b0618ffffffffffffc7067365980000ffffffffffffc7067364033659ffffffffffffc70673019b3659ffffffffffffc7067061833659
  | 9, 9 => 0xffffffffffffc0078000000000ffffffffffffc0003c7803c780ffffffffffffc000000003c780ffffffffffffc0003c01e3c01effffffffffffc7c7f37f9b37f9ffffffffffffc7067fffff3659ffffffffffffc70673659bffffffffffffffffc70673659b3659
  | 9, 10 => 0xffffffffffffc007800003f79fffffffffffffc0078000000000ffffffffffffc7067f65fbf65fffffffffffffc0003f01fbf01ffffffffffffff8ffbcfbe7cfbeffffffffffffc007bc79e3c79effffffffffffc007bc79e00000ffffffffffffc007800003c79e
  | 9, 11 => 0xffffffffffffc707ff7dfb3659ffffffffffffc707ff7df80000ffffffffffffc707fc79e3f7dfffffffffffffc707f3659bf7dfffffffffffffc707c00003f7dfffffffffffffc707c000000000ffffffffffffc7067f7d9bf7d9ffffffffffffc007bf79fbf79f
  | 9, 12 => 0xfffffffffffff83fbff9ffff9fffffffffffffff3e7fe5fffe5ffffffffffffff8383f81fff81ffffffffffffff8383f81fc0000fffffffffffff838000003f81ffffffffffffff8003f8003f800ffffffffffffc707ff7dfbf7dfffffffffffffc707ff7dfbc79e
  | 9, 13 => 0xffffffffffffffffc00003ffffffffffffffffffffc000000000fffffffffffffff83fffffffffffffffffffffffc7bfffe3fffeffffffffffffffc67fff9bfff9ffffffffffffffc03ffe03ffe0ffffffffffffffc03ffe000000ffffffffffffffc0000003ffe0
  | 9, 14 => 0xfffffffffffffffffffffff81fffffffffffffffffffffffc79effffffffffffffffffffff3659fffffffffffffffffffffc0000fffffffffffffffffffe03ffffffffffffffffffffff81fffffffffffffffffffffffc79e3fffffffffffffffffffff3659bffff
  | 9, 15 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x101084002040020000000000000a0841000810010000000000000a0841000810010000000000000000000000000000000000000001450028000280000000000000001ac000a8000b0000000000000000000000000000000000000000000000000000
  | 0, 1 => 0xb0e51208912090000000000000a0a5100891009000000000000115584282042820000000000001051840820408200000000000010518408204082000000000000105184082040820000000000001051840820408200000000000010518408204082
  | 0, 2 => 0x1b5fd528a9528b0000000000001b5fd528a9528b0000000000001b4515280152800000000000001a1ad500a9500b0000000000001b5fd528a9528b00000000000011579428a1428a0000000000000b0e51208912090000000000000b0e5120891209
  | 0, 3 => 0x2b0055000000000000560000025400005000000000000140000000000001b5fd528a9528b00000000000000000000000000000000000000000000000000000000000000001b5fd528a9528b0000000000001b5fd528a9528b0000000000001b5fd528a9528b
  | 0, 4 => 0x632444440000000002245000000ef1155100000000008d6400000cd111111051840820c9a600000cd111110000000000892400000cd111110000000000892400000cd11111000000000089240000483050500a08410008386100004830505000000000002860
  | 0, 5 => 0x6ff555551b5fd528abffff00006ff555550000000002ad7400006ff555550000000002ad7400004ab555500000000002ad6000006d4550050000000002a814000027c5050511579428a3c79e000027c50505000000000285140000632444440b0e51208b3659
  | 0, 6 => 0x6ff555551b5fd528abffff00006ff555551b5fd528abffff00006ff555551051840822edf600006ff555550000000002ad7400006ff555550000000002ad7400006ff555550000000002ad7400006ff555550000000002ad7400006ff555550000000002ad74
  | 0, 7 => 0xcc000888888b0e736599120900cc000888888000224510000000330cd333334000089244892400330002222250518c9a64408200330002222240000892440000000f0000a0a0c000028614000000aa00000aa00000005600000000550000000ac0000001540000
  | 0, 8 => 0xff000aaaaac0002ad754000000ff000aaaaac0002ad754000000ff000aaaaac0002ad754000000ff000aaaaac0002ad754000000ff000aaaaac0002ad754000000aa000aaaa000002ad60000000055000aa00ac0002a8154000000f0000a0a0a00002851400000
  | 0, 9 => 0xff6fffffffc0002ad756ad7400ff6fffffffc0002ad756ad7400ff000aaaaadb5ffffffd528b00ff000aaaaadb5ffffffd528b00ff000aaaaad051aedf74408200ff000aaaaac0002ad754000000ff000aaaaac0002ad7540000
  | 0, 10 => 0x50590000000c02840001c0001050590000000ca2841001c1001050590000000c02840001c000100ff000aaaaac0002ad754000000006ff555550000000002ad74000025400005000000000000140000000000001b5fd528a9528b00000000000001450028000280
  | 0, 11 => 0x50502540000f11579429e1429e50502540000f00128001e0001e4444a100000c8b0e51219912194444a100000c800a40019800191133144222234030889264000611111cd11113403080006489261111144000035071840864408611111440000340308000640006
  | 0, 12 => 0x5555b540000fc03ac001fc001f5555b540000fc0328001f4001e5555b540000fc02000015400145555b540000fc03ac001fc001f55559000000ac03ac001fc000b5500b5400005003ac000a8001f5555b540000fda3ad501fd501f5555b540000fc03ac001fc001f
  | 0, 13 => 0x5555b540000fdb6515295552945555b540000fd07bc409fc409f5555b540000fca3ac101fc101f5555b540000fc17fc029fc029f5555b540000fc03ac001fc001f5555b540000fc03ac001fc001f5555b540000fc03ac001fc001f5555b540000fc03ac001fc001f
  | 0, 14 => 0xa0a003000f0048000060000600a0a003000f00480000600006055ffb54aaaafc03aead7fc001f55aab54aaaa5003aead6a8001f5555fff5555fc03ac001fead7f5555dab5555ac03ac001fead6b5555b540000fc03ac001fc001f5555b540000fdb7fd529fd529f
  | 0, 15 => 0x888802200cc00f0e5164891649888802200cc0050400640006407777b5d0033fc0fbc01bfc01bf333314d0033340f1801a6401a622330092233240c1089a4401a022220cd1133100c1001a0089a422220090033010d1841a2041a222220090033000c1001a0001a0
  | 1, 0 => 0xaaaa02b00ff004800056000560aaaa02b00ff005c5007e0007e0aaaa02800fa005c5007e000780aaaa00000aa005c5007e000280aa0002b0055005c500280007e0aaaa4ab55ff005c5007e02afe0aaaa02b00ff005c5007e0007e0a0a002800f0001450078000780
  | 1, 1 => 0xaaaa02b00ff01e9ad556a9556baaaa02b00ff015d5847e2047e2aaaa02b00ff005c5007e0007e0aaaa02b00ff005c5007e0007e0aaaa02b00ff005c5007e0007e0aaaa02b00ff005c5007e0007e0aaaa02b00ff005c5007e0007e0aaaa02b00ff005c5007e0007e0
  | 1, 2 => 0xaabb02b22ff245c508fe4407e0aaaf02b0aff0c5c502fe1407e0aaff02b00ffac5c5007f5407e0aaaa6ff55ff505c5007e02aff4aaaa6d455aa505c5007e02aa94aaaa4ab05ff005c5007e002fe0aaaa02b00ff005c5007e0007e0aaaa02b00ff01fdfd57ea957eb
  | 1, 3 => 0x1011800300060200080040800ffffb7f00fffc5ffc07ffc07ffffff90000aaac5ffc07ffc028bffffb7f00fffc5ffc07ffc07ffbbbb16f00ff345f5807e6407e6afaf92b00ff0c5ed407e1c07e1aaff02baaffac5c52aff5407e0aa5502baa55ac5c52aa95407e0
  | 1, 4 => 0x30f1810b0b0e0a0028614082003037ff5757560a0008206ad7403031cd1313160a0008204892403035830707060a0008204286003031810303070f1848a2448a203031810303060a0008204082003031000202060a0008204000003001810101020a00000000820
  | 1, 5 => 0x404c000c0008a084300183001abab1ab03ff065e500fe040fe023231890333060e1009a0409a00b0b583070f064a000860428600b0b183030f064a0008604086013131c50303360b0808264082603ff181ababae0a02ad754082003331812323260a00892440820
  | 1, 6 => 0x8c8cc220ccc08f0c43641836414c4ce120c0cc8e0a43059830590cccc028c8c88e0863451830410c0ce324c4c48e0843041a34510c0cc020c0c08f0e53249932490c0cc020c0c08e0843041830410c0c800080808e0843041810010c00c02040400e084100083041
  | 1, 7 => 0xf0ad830f0f02ea843860838610f05d830f050eea843801c38610f0cd830d0d0aea843041838610f00d83050502ea841000838610f0fd830f0f0eea843861c38610a0a4830f0f02e8003860038605555fd40f00fea3ac381fc381f0505d800f000ea2843801c3801
  | 1, 8 => 0xf0fd830f0f0eea843861c38610f0fd830f0f0eea843861c38610f0fd830f0f0eea843861c38610f0fd830f0f0eea843861c38610f0fd830f0f0e4a002861428600f0fd830f0f0eea843861c38610f0fd800f0a0eea843861c38010f0f9000a0a0eea843861c1001
  | 1, 9 => 0xf0fb7c5a5a5eea843861e95150f0fdab0f5f0eea843861c3d610f0fd830f0f0eea843861c38610f0fd830f0f0ffffd7aebd7aeb0f0fd830f0f0f5f796aeb56aea0f0fd830f0f0fef9c78e3c78e30f0fd830f0f0eea843861c38610f0fd830f0f0eea843861c3861
  | 1, 10 => 0x5a5a6d70f0ff2e928387e0387e0f0fd830f0f0eea843861c38610fffd83afafaeea86bd75c38610ff0d83a5a5a2ea869514838610f3fd832f2f2eea84b965c38610fafd830faf0eea843d61c38610f5fd830f0faeea843875c38610f0ffff5f5f5eea843861ebd75
  | 1, 11 => 0x11111002200270308c8064400211001c4110013030840020c806303004c3030310518c1860c186fffffff0ffffefffc3fffc3fffafafdab0fff0efed43fe1c3fe1aaaa4ab0fff02fc503fe003fe0a5a5da80ff00eb6d43f81c3f815f5ffd70f0ffeebac387fc387f
  | 1, 12 => 0x33001000000030f1840820408233331cd3333370f18c9a64c9a632320cd3333330d18c9a60c9a622220893333030c10c9a00c9a031311cc3330370718c9864c98611551c4bb00bf030ae8174c80611117d47700770308c8066e81611111c43300370308c8064c806
  | 1, 13 => 0x333314c3232370f18c9a64c18633331002222270f18c9a64408233221cd3333130f18c9a20c9a633111cd3311370f18c8864c9a633301cd3131330f18c1860c9a633007ff5555530f1840822edf633001cd1111130f1840820c9a633001cd1111120a00000008924
  | 1, 14 => 0x33331cd3333370f18c9a64c9a633331cd3333370e10c9a44c9a433331cd3333370b08c9264c92633331cd3333370f18c9a64c9a633331cd3333360a0089244892433331cd3333370f18c9a64c9a633331893333270f18c9a64c9a233331c43322370f18c9a64c886
  | 1, 15 => 0x33331cd333336bae59b2cd9b2d33331cd333337af9cd9a6cd9a733331cd3333371f58cba64cba633331cd3333370fbcc9aecc9af33331cd3333370f18c9a64c9a633331cd3333370f18c9a64c9a633331cd3333370f18c9a64c9a633331cd3333370f18c9a64c9a6
  | 2, 0 => 0x33771cd3333bf0f18c9b74c9a633337ff7777770f18c9a66edf633337326666670f18c9a6664d233335cf3737370f18c9a64e9e633331ef3377370f18c9a64cde633333dd3333770f18c9a64c9b633331cd3333370f18c9a64c9a633331cd333337bffddbaeddbaf
  | 2, 1 => 0x37379cd33333f0f9cc9a7cc9a733331cd3333370f18c9a64c9a633ff7ffffffff0f1aedf76edf633ff1cdbbbbbf0f1aedf74c9a633ff100aaaaaf0f1aedf74408233cc1cd99999b0f1a64d30c9a6333f1cd3b3b3f0f18e9e74c9a633bb1cd33bb370f18cde64c9a6
  | 2, 2 => 0xbbbb10022aa275f58cfe644282bb001ef1155135f5842820cfe6bbbb1ef33ff375f58cfe64cfe699991e633cc375348ce464ce463b3b1cf333f374f18c9e64c9e67777bdd3333ff0fbcc9bfcc9bf7700bdd1111530fbc408a8c9bf6666a993333cb0cb4c9b98c9b9
  | 2, 3 => 0x3f3fdcf3f3f3fef9cf9e7cf9e73c3cc4e3c3c39e59cf1c78f1c7ffffbff33ffff5ffccfffccfffbbff1efbbffbf5f5aeff74cfe6bbbb7ff77ff775f58cfe66eff6bbbb1ef33ff37fffddfeeddfefbbbb1ef33ff375f58cfe64cfe6bbbb1ef33ff364a008d6448d64
  | 2, 4 => 0xc0c0230c0c0c01063061830618c0c0230c0c0c00002041020410c0c00008080801063061810208c00023040404010610208306188080020c0c00010430600306004040210c000c00023001830018bfbfdef3fff3fffdcffe7cffe77f7ffdf3f3fffefbcf9ffcf9ff
  | 2, 5 => 0x4444800880088a0a73019910094400e10cc0040a0a73008b30194440e10c400c0a0a71018b30194400e10440040a0a51008b30194400800000000a0a51008910090000400cc0000a003300033000c3c33b1c3c3c61a630e3870e38c0c0230c0c0c0b0e71618b1619
  | 2, 6 => 0x4444e10cc00c8b0e73219b32194444e10cc00c8a0a73019b30194444e10cc00c8a0a73019b30194444e10cc00c8a0a73019b30194444e10cc00c800022011220104444e10cc00c8a0a73019b30194444c00cc0088a0a73019b30094444a10c800c8a0a73019b1019
  | 2, 7 => 0x5555f54cc00fca3af301ff301f4444e10cc00c8a0a73019b301944ffe10eeaaeca0a7bd7df30194455e10ee00eca0a7b81df301944cce10cc88c8a0a73459b30194444effdd55d8a0a73019bbd7d4444ed4dd00d8a0a73019bb81d4444e32cc44c8a0a73019b3459
  | 2, 8 => 0xc4c4a30c8c0c8b0e73619b1619c4c4800888088b0e7361991209c444e30cc40c8b0e73219b3619c4c0e30c4c0c0b0e71618b3619c400e30444040b0e51208b3619c4c4e30ccc0c8b0e73619b36196666e19cc33c8acb731b9b31b94c4ce12cc0cc8e0a73059b3059
  | 2, 9 => 0x8888422cccc00f0e73648b36498888422cccc00f0433640336408888422cccc0040022440224408888000888800f0433640112008800422444400f041120033640c4c4e30ccc0c8b0e73619b3619c4c4e30ccc0c8a0a73419b3419c4c4e10cc80c8b0e73619b3219
  | 2, 10 => 0xcccce10cc88c8f0e73659b3219cccc800888888f0e7365991209cc88e32cccc40f0e73648b3659cc44e32cc44c8f0e73219b3659cc00e32444440f0e51208b3659c8c8632ccccc0f0633658336589999566cccc34f34b3646736468c8cc22cccc08f0c73641b3641
  | 2, 11 => 0xcc00c22444400f0e51208b3649cc00e10440040f0e51208b3219cc00a30404040f0e51208b1619cc00800000000f0e5120891209cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8e0a73459b3459ccccc22cccc88f0e73659b3649
  | 2, 12 => 0xcc00eff555550f0e51208bbf7dcc00eff555550f0e51208bbf7dcc00e32444440f0e51208b3659cc00e32444440f0e51208b3659cc00e32444440f0e51208b3659cc00e32444440f0e51208b3659cc00e32444440e0a51008b3459cc00e324444404000000022450
  | 2, 13 => 0xccc0a30c0c0c0f0e71618b1619ccc0800808080f0e7161891209cc80e32c4c440f0e71608b3659cc40e32c444c0f0e71218b3659cc33e32666664f0e59b2cf3659cc0ce324c4c48f0e53249b3659cc88e3244cc40f0e51648b3659cc44e324444c8f0e51219b3659
  | 2, 14 => 0xcc44e32cc44c8e0a73019b3459cc44e32cc44c8f0e73219b3659cc44e10cc00c8f0e73219b3219cc44800880088f0e7321991209cc00e32cc4440f0e73208b3659ccc0e32c4c4c0f0e71618b3659ccc0e32c4c4c0f0e71618b3659ccc0e32c4c4c0f0e71618b3659
  | 2, 15 => 0xcc88e32cccc40f0e73648b3659cc88e32cccc40f0e73648b3659cc88e32cccc40f0e73648b3659cc88c22cccc00f0e73648b3649cc88800888800f0e7364891209ccc4e32ccc4c8f0e73619b3659cc44e32cc44c8f0e73219b3659cc44e32cc44c8f0e73219b3659
  | 3, 0 => 0xcccc800888888f0e7365991209cccc800888888f0e7365991209cccc800888888f0e7365991209cccc800888888f0e7365991209cccc800888888e0a7345991009cccc8008888884002245100000cccce32ccccc8f0e73659b3659ccc8e32ccccc0f0e73658b3659
  | 3, 1 => 0xcccca30c8c8c8f0e73659b1619cccca30c8c8c8f0e73659b1619cccc820c8c888f0e73659b1609cccca10c888c8f0e73659b1219cccc8cd999998f0e7365999b2dccccc028c8c88f0e7365993249cccc82288cc88f0e7365991649cccca108888c8f0e7365991219
  | 3, 2 => 0xccccc22cccc88f0e73659b3649cccce30ccc8c8f0e73659b3619cccce10cc88c8f0e73659b3219cccce10cc88c8f0e73659b3219cccce10cc88c8e0a73459b3019cccce10cc88c8f0e73659b3219ccccc00cc8888f0e73659b3209cccca30c8c8c8f0e73659b1619
  | 3, 3 => 0xcccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659ccccc22cccc88f0e73659b3649ccccc22cccc88f0e73659b3649
  | 3, 4 => 0xcccce32ccccc8e0a73459b3459cccce32ccccc8e0a73459b3459cccce32ccccc85063265932658cccce32ccccc9451a64d3264d2cccce32ccccc8e0863451a3451cccce32ccccc84002245122450cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659
  | 3, 5 => 0xcccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8f043365133650cccce32ccccc8f0e73659b3659cccce32ccccc8e0a73459b3459
  | 3, 6 => 0xcccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659cccce32ccccc8f0e73659b3659
  | 3, 7 => 0xcccceb3cdcdc8f0e73659b3e79cccce3bccddc8f0e73659b3779cccce76ccccd8f0e73659b365dcccce32ccccc8f0e73659b3659cccce32ccccc9f5ff76dbb76dbcccce32ccccc9f5ff76dbb76dbcccce32ccccc8f4f736d9b36d9cccce32ccccc8f0e73659b3659
  | 3, 8 => 0xcceee32cceec8f0e73779b3659ccdde32ccccecf0e7365df3659cccceffddddd8f0e73659bbf7dcccceffddddd8f0e73659bbf7dcccceffddddd8f0e73659bbf7dccccebbddddc8f0e73659bbf79ccccef6ddccd8f0e73659bbe5dcccce7edcdcd8f0e73659bb75d
  | 3, 9 => 0xccffe32eeeeecf0e7bf7df3659ccffe32eeeeecf0e7bf7df3659ccff800aaaaacf0e7bf7dd1209ccff800aaaaacf0e7bf7dd1209cceee32eeeec8f0e7bf79b3659ccdde32eeccecf0e7be5df3659ccfce32ecece8f0e7b75db3659cccfe32cececcf0e73e79f3659
  | 3, 10 => 0xecece3accfcc8f4f737d9b37d9cecee33cccfc8f8e73679b3679ddddf76ccccfcf3ef365ff365fddddf76ccccfcf2e7365df365ddcdce76ccccf8f1ef365fb365fcccce32ccccc8f0e73659b3659ccffefffffffcf0e7bf7dfbf7dccffe32eeeeecf0e7bf7df3659
  | 3, 11 => 0xeeeee3bccffc8f8e73779b3779eeeee32cceec8fcf737f9b36d9eeee82b88ff88fcf737f9917e9eeee80088aa88fcf737f991289eecce3bccddc8fcf736d9b37f9eeaae3b44ff40fcf517e8b37f9ee00e3b445540fcf51288b37f9eeeee3bccffc8fcf737f9b37f9
  | 3, 12 => 0x5050000a000a1012bc01e1400a50002545000510129400a3c01e0000000f000010003c0003c000cfcffb3cfcfcefae73e79f3e79cfcffb3cfcfcefae73e79f3e79eeffe3beeffecfcf7bffdf37f9eeeeeffddffd8fcf737f9bbffdeeeee3bccffc8fcf737f9b37f9
  | 3, 13 => 0xa0a0000a0a0011453c78014280a000028505001145142803c780d0d0274f0c0f1116bc61e3c61e5a5a257f00ff1492bc07e3c07e5555b54f000fd03afc01ffc01f5050254f000f1157bc29e3c29e5050254f000f1012bc01e3c01e5050254f000f00002801428014
  | 3, 14 => 0xf0f0254f0a0f1157bc79e3c29ef0a027cf0f051157bc78a3c79ef05027cf050f1157bc29e3c79ef00027c5050511579428a3c79ee0e0238f0f0c11473c7983c798a5a5928f0f00d16d7c781fc781a0a0028f0f0011453c7803c780a0a0028f0f0000002850028500
  | 3, 15 => 0xf00027c5050511579428a3c79ef00027c5050511579428a3c79ef00027c5050511579428a3c79ef00027c5050500000000028514f0002545000511579428a3c29ef0000000000011579428a1428af0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79e
  | 4, 0 => 0xf0c027cd0d0d1157b469a3c79ef08027cd0d051157b468a3c79ef04027cd050d1157b429a3c79ef03027c7070711579c38e3c79ef00f27c5a5a5d15796aeb7c79ef0a027c50f0511579478a3c79ef05027c5050f11579429e3c79ef00027c5050511579428a3c79e
  | 4, 1 => 0xf0d027cf0d0f1157bc69e3c79ef05027cf050f1157bc29e3c79ef05027cf050f1157bc29e3c79ef05027cf050f1157bc29e3c79ef050254f000f1157bc29e3c29ef00027cf05051157bc28a3c79ef0c027cd0d0d1157b469a3c79ef0c027cd0d0d1157b469a3c79e
  | 4, 2 => 0xf0f0254a0a0f1157bc79e1429ef0f0000a0a0a1157bc79e1428af0f0000a0a0a00002851400000f0f027cf0f0f1157bc79e3c79ef0e027cf0f0d1157bc79a3c79ef0a027cf0f051157bc78a3c79ef0a027cf0f051157bc78a3c79ef0a027cf0f051157bc78a3c79e
  | 4, 3 => 0xf0f027cf0f0f1157bc79e3c79ef0f0028f0f0a1157bc79e3c78af0f0274f0e0f1157bc79e3c69ef0f0254f0a0f1157bc79e3c29ef0f0254f0a0f1157bc79e3c29ef0f0254f0a0f1157bc79e3c29ef0f0230e0e0e1157bc79e3469af0f0483a5a5a1157bc79e16aea
  | 4, 4 => 0xf0f027cf0f0f0a0869514a9515f0f027cf0f0f00002851428514f0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79e
  | 4, 5 => 0xf0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f11453c7943c794f0f027cf0f0f1012bc51e3c51ef0f027cf0f0f01063871c3871c
  | 4, 6 => 0xf0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79e
  | 4, 7 => 0xf0f06fff5f5f1157bc79e3effef0f027ff0f5f1157bc79e3c7fef0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1b5ffd79ebd79ff0f027cf0f0f1b5ffd79ebd79ff0f027cf0f0f1b5ffd79ebd79ff0f027cf0f0f1157bc79e3c79ef0f027cf0f0f1157bc79e3c79e
  | 4, 8 => 0xf0ff27cfafafd157befff7c79ef0fa27cfafaf1157beffe3c79ef0f527cfaf0fd157bef9f7c79ef0fc27cf8f8f9157be7df3c79ef0f327cf2f2f5157bcfbe7c79ef0fa27cf0faf1157bc7fe3c79ef0f527cf0f0fd157bc79f7c79ef0f06fff5f5f1157bc79e3effe
  | 4, 9 => 0x51513d4f300f7032bc81e7c81efafa27ff0fff15d7bc7fe3c7fefafa27ff0fff15d7bc7fe3c7feaaaa02bf0ff015c53c7e03c7e0f5f5b7cf0f0fd17ffc79ffc79ff0f027cf0f0f1157bc79e3c79ef0ff27cfafafd157befff7c79ef0ff27cfafafd157befff7c79e
  | 4, 10 => 0xf3f31cdb3b3b71f7bcfbe5cbaef3f3100a2a2a71f7bcfbe5428af3f03fdf1f1f31f7bc79e3cfbef3333fd7373771f79cbae7cfbef3003fd5151531f79428a3cfbeb3b31edf3f3371f5bcfa67cfa6f1f13fcf3f0f7177bcf9e7cf9e73733ddf333f70f3bc9be7c9be
  | 4, 11 => 0x5400e54540051a1ad500abf01f4444e10fc00c9a0a7f019bf019fbfb3fff3fff75f7bcffe7cffef3ff3fdfbfbff1f7befff7cfbef3f37fff7f7f71f7bcfbe7effef3f33fdf3f3f71f7bcfbe7cfbef3f33fdf3f3f70f1acdb66cdb6f3f337cf2f2f71f7bcfbe7c79e
  | 4, 12 => 0xcccce32fcccc9f0e7f659bf6595454e54fc00f9a1aff01fbf01f5454e54fc00f8a0a7b01dbb01d5454a54f800f9a1aff01fbd01f5454e10ec00e9a1aff01fb701b5454800a800a9a1aff01f9500b5450e54f400f1a1afd01ebf01f5444e54dc00d9a1af701bbf01f
  | 4, 13 => 0xdcdce76fcccf9f1eff65fbf65fdcdce76fcccf8f0e7b65dbb65ddcdca54f888f9f1eff65fbd21fdcdce32eccce9f1eff65fb765bdcdc800a888a9f1eff65f9520bdc50e76f444f1f1efd21ebf65fdccce76dcccd9f1ef765bbf65fdc00e76544451f1ed520abf65f
  | 4, 14 => 0xf4f0a7cf0f0f1b5ffd79ebd79ff444e7cdc50d9b5ff729bbf79ff444a7cd850d9b5ff729bbd79ff400e7c545051b5fd528abf79ff400a7c505051b5fd528abd79ff400800000001b5fd528a9528bf0f067cfcf0f1b57bf79e3f79ee4e4e38fcf0c9b4f7f799bf799
  | 4, 15 => 0xa8a842afcfc01f453f7c03f7c0f4f4e7cfcf0f9b5fff79fbf79ff4f4e7cfcf0f8a0a7b51dbb51df4f4e7cfcf0f9b5fff79fbf79ff4f4a7cf8f0f9b5fff79fbd79ff4f4e10eca0e9b5fff79fb729bf4f4800a8a0a9b5fff79f9528bf4f0e7cf4f0f1b5ffd79ebf79f
  | 5, 0 => 0xecece3afcfcc9f4f7f7d9bf7d9ecece3afcfcc8f0e7b759bb759ecec828f8f889f4f7f7d9bd789ecece32ececc9f4f7f7d9b76d9ecec800a8a889f4f7f7d995289eca0e3af4f441f4f7d788bf7d9eccce3adcdcc9f4f776d9bf7d9ec00e3a545441f4f55288bf7d9
  | 5, 1 => 0xfc00a7c505051f5fd528abd79ffc00e32444441f5fd528ab76dbfc00800000001f5fd528a9528bfcfce7efcfcf9f5fff7dfbf7dffcfce7efcfcf9f5fff7dfbf7dffcfce7efcfcf9f5fff7dfbf7dff8f867efcfcf1f57bf7de3f7def8f867efcfcf1557be7de3e7de
  | 5, 2 => 0xfccce7edcdcd9f5ff76dbbf7dffccce7edcdcd8f0e73659bb75dfccca7cd8d8d9f5ff76dbbd79ffccce32ccccc9f5ff76dbb76dbfccc800888889f5ff76db9528bfc00eff555551f5fd528abfffffc00e7e545451f5fd528abf7dffc00e7e545450f0e51208bb75d
  | 5, 3 => 0xfcf4e7efcf4f9f5fff79fbf7dffcdce7efcdcf9f5fff6dfbf7dffc54e7efc54f9f5fff29fbf7dffcf0e7ef4f4f1f5ffd79ebf7dffcf0e7ef4f4f0f0e7971cbb75dfcf0a7cf0f0f1f5ffd79ebd79ffcf0e32e4e4e1f5ffd79eb76dbfcf0800a0a0a1f5ffd79e9528b
  | 5, 4 => 0xfcfce32ecece9f5fff7dfb76dbfcfce32ecece8f0e7b75db3659fcfc800a8a8a9f5fff7df9528bfcfc800a8a8a9f5fff7df9528bfcfc800a8a8a8f0e7b75d91209fcf8e7efcfcf1f5fff7debf7dffcece7efcfcd9f5fff7dbbf7dffca8e7efcfc51f5fff7cabf7df
  | 5, 5 => 0xfcfcc2afcfca9f5fff7dfbf7cbfcfce7cfcf8f9f5fff7dfbf79ffcfce76fcecf9f5fff7dfbf6dffcfce54fca8f9f5fff7dfbf29ffcfca7cf8f8f9f5fff7dfbd79ffcfca7cf8f8f9f5fff7dfbd79ffcfca7cf8f8f9557be7df3c79efcfca7cf8f8f8f0e7b75db971d
  | 5, 6 => 0xfcfce7efcfcf9557be7df3e7defcfce7efcfcf8f0e7b75dbb75dfcfce7efcfcf84002a5552a554fcfce7efcfcf9f5fff7dfbf7dffcfce7efcfcf9f5fff7dfbf7dffcfce7efcfcf9f5fff7dfbf7dffcfce7efcfcf9f5fff7dfbf7dffcfce3afcfce9f5fff7dfbf7db
  | 5, 7 => 0xfcfce7efcfcf9f5fff7dfbf7dffcfce7efcfcf9f5fff7dfbf7dffcfce7efcfcf9f5fff7dfbf7dffcfce7efcfcf9f5fff7dfbf7dffcfce7efcfcf9f4f7f7ddbf7ddfcfce7efcfcf9f5fff7dfbf7dffcfce7efcfcf9f1eff75fbf75ffcfce7efcfcf9e1aff55fbf55f
  | 5, 8 => 0xaa0003a003f800150000000480550003a00150003f800fefee7ffcfff9fdfff7ffbf7fffcffe7efefefdf5ffffffff7dffcfcefffdfdf9f5fff7dfbfffffcfce7efcfcf9f5fff7dfbf7dffcfce7efcfcf9f5fff7dfbf7dffcfce7efcfcf9f5fff7dfbf7df
  | 5, 9 => 0x5500fd4550052020000002a8145500900000003a3ad500a9500b50506d4ff00f3a12bf81e3f81e4444e90ff00cba0a7f819bf8194444e90ff00caa0a7b819bb8190000480ff0003a003f8003f8000000480ff0003a003f8003f8000000480ff00020002a8002a800
  | 5, 10 => 0x5500fd4ff0053a3aff80abf81f5550fd4f500f3a3afd01ebf81f5544fd4dd00dba3af701bbf81f5544fd4dd00daa2a73019bb81d55aafd455aa53a3ad556abf81f5555fd45500ffa3ad501fff81f5500fd4550053a3ad500abf81f5500fd4550052a2a51008bb81d
  | 5, 11 => 0x5555b54fa00ffa3aff81ffd01f5555f10ee00efa3aff81ff701b5555f10ee00eea2a7b81df3019555592baa55afa3aff81fd556b5555b54aa00ffa3aff81fd501f5555900aa00afa3aff81fd500b5555900aa00aea2a7b81dd10095555900aa00ae0202a81540000
  | 5, 12 => 0x5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555d80ff00afa3aff81fff80b5555f54fe00ffa3aff81fff01f5555f54fe00ffa3aff81fff01f5555b54fa00ffa3aff81ffd01f5555b54fa00ffa3aff81ffd01f5555b54fa00ffa3aff81ffd01f
  | 5, 13 => 0x5555fd4ff00ff030ae8176e8165555fd4ff00fe1652aa956aa945555fd4ff00fe0202a8156a8145555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f
  | 5, 14 => 0x5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ff032be81f7e81e5555fd4ff00fea2a7b81dfb81d5555fd4ff00fea2a7b81dfb81d5555fd4ff00fea2a7b81dfb81d
  | 5, 15 => 0x5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa203f8157f8145555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f
  | 6, 0 => 0x5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffa3aff81fff81f
  | 6, 1 => 0x55fffd4ffaaffa3affd7fff81f55fffd4ffaaffa3affd7fff81f5555fffff55ffa3aff81fffd7f5555fffff55ffa3aff81fffd7f5555fd7ff05ffa3aff81fff87f5555fd4ff00ffa3aff81fff81f5555fd4ff00ffb7fffa9fffa9f5555fd4ff00ffa3aff81fff81f
  | 6, 2 => 0xd5d5ff4ffc0ffb3effe1fffe1f7777fddff33ffafbff9bfff9bf7777fddff33ff0f1ae9b76e9b677779cdbb33bfafbff9bfdd9af7777fddff33ffafbff9bfff9bf5f5ffd7ff0fffebaff87fff87f5555fd4ff00ffa3aff81fff81f5555b54aa00ffa3aff81fd501f
  | 6, 3 => 0xdd00ff6554453f3ed520abfe5fdd00ff6554452f2e51208bbe5dddddff6ffccfff3effe5fffe5fddddff6ffccffe3affc5fffc5fcccceb2ffcccbf0e7fe59bfe59cccceb2ffcccaf0e7be59bbe5988884a2ffcc03f043fe403fe40d5d5ff4ffc0ffb3effe1fffe1f
  | 6, 4 => 0xddddf32eecceff3effe5ff765bddddf32eecceef2e7be5df3659dddd900aa88aff3effe5fd520bdddd900aa88aef2e7be5dd1209dd55ff6ff44fff3effa1fffe5fdd55ff6ff44fef2e7ba1dfbe5dddccff6ddccdbf3ef765bbfe5fddccff6ddccdaf2e73659bbe5d
  | 6, 5 => 0xa0a04a8fff003b453ff803ff80ddddff6ffccfff3effe5fffe5fddddff6ffccffe3affc5fffc5fddddff6ffccfff3effe5fffe5fddddff6ffccfef2e7be5dfbe5dddddff6ffccfe4202ac556ac54ddddfd4ff88fff3effe5fffa1fddddfd4ff88fef2e7be5dfba1d
  | 6, 6 => 0xf5f0ffcf5f0f3b7ffd79ebff9ff500ffc555053b7fd528abff9ff5f5ffcfff0ffb7ffff9ffff9ff5f5ffcfff0ffa3affd1fffd1ff5f5fd4ffa0ffb7ffff9fffa9ff555ffcff50ffb7fffa9ffff9ff0f06fcfff0f3b57bff9e3ff9ef0f06fcfff0f3157bef9e3ef9e
  | 6, 7 => 0xf5f5ffcfff0feb2e7bf1dfbf1df5f5ffcfff0fe0202ad156ad14f5f5fd4ffa0ffb7ffff9fffa9ff5f5b7cfaf0ffb7ffff9ffd79ff5f5b7cfaf0ffb7ffff9ffd79ff5f5b7cfaf0ff177bef9f7c79ef5f5900aaa0afb7ffff9fd528bf555ffcff50ffb7fffa9ffff9f
  | 6, 8 => 0xaa00000000003fc51528015280fdfdffefffcfff7ffffdffffdffdfdffefffcfff7ffffdffffdffdfdffefffcfef2e7bf5dfbf5df5f5ffcfff0ffb7ffff9ffff9ff5f5ffcfff0ffa3affd1fffd1ff5f5ffcfff0ffb7ffff9ffff9ff5f5ffcfff0ff177bef9f7ef9e
  | 6, 9 => 0xaaaa000aaaa024802ad6000000aa004abff5503fc53fa803ffe0aaa04abf5f503fc53d7803ffe0aa884abdddd03fc5376c03ffe0aaaa4ab55ff03fc5157e03ffe0aa554ab5555affc5152957ffe0aa004ab555503fc5152803ffe0aa004ab555502480000002ad60
  | 6, 10 => 0xaaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0aaaa480ffaa03fc53ffe03fa80aaaa028fafa03fc53ffe03d780aaaa422eeee03fc53ffe0376c0aaaa254aaaa53fc53ffe015294aaaa000aaaa03fc53ffe015280
  | 6, 11 => 0xaaaa4abffff035c53efe03efe0aaaa4abffff02f843bf603bf60aaaa4abffff025c52afe02afe0aaaa4abffff0249aead6aaad6baaaa4abffff024802ad602ad60aaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0
  | 6, 12 => 0xaaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0aaaa4abffff03e803fd603fd60aaaa4abffff03fc53ffe03ffe0aaaa4abffff035c53efe03efe0aaaa4abffff035c53efe03efe0
  | 6, 13 => 0xaaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0
  | 6, 14 => 0xaaff4abffffaffc53fff57ffe0aaaa6ffffff53fc53ffe03fff4aaaa4abffff03fc53ffe03ffe0aaaa4abffff03fdffffeabffebaaaa4abffff03fdffffeabffebaaaa4abffff03fcd7ffe0bffe1aaaa4abffff03fc53ffe03ffe0aaaa4abffff03fc53ffe03ffe0
  | 6, 15 => 0xbbbb5efffff374f1aede66ede6bbbb1cdbbbb37ff5bffe65dba6bb335ef777737ff59dba67ffe6afafdabffff0ffed7ffe1fffe1afafdabffff0eea86bd61ebd61aaaa4abffff03fc53ffe03ffe0aaaa4abffff025c52afe02afe0aaff4abffffaffc53fff57ffe0
  | 7, 0 => 0xee00ebb555543fcf55288bfff9ee00ebb555542f8e51208bbf79eeeeebbffffcbfcf7fff9bfff9eeeeebbffffcae8a7bd79bbd79eeeecabffff8bfcf7fff9bffe9eaea6bbffffc3fc73fff83fff8eaea6bbffffc3fc73fff83fff8bbbb5efffff37ff5bffe67ffe6
  | 7, 1 => 0xeeeee32eeeecbfcf7fff9b76d9eeeee32eeeecaf8e7bf79b3659eeee800aaaa8bfcf7fff995289eeee800aaaa8af8e7bf7991209eeaaebbffff43fcf7ffe8bfff9eeaaebbffff42f8e7bf68bbf79eeccebbddddcbfcf776d9bfff9eeccebbddddcaf8e73659bbf79
  | 7, 2 => 0xfaaa6ffffff53fd7bffea3fffeeeeeebbffffcbfcf7fff9bfff9eeeeebbffffcbfc53fff13fff0eeeeebbffffcbfcf7fff9bfff9eeeeebbffffcaf8e7bf79bbf79eeeeebbffffca4802ad712ad70eeeecabffff8bfcf7fff9bffe9eeeecabffff8af8e7bf79bbf69
  | 7, 3 => 0xfaf06fff5f5f35d7bc79e3effefa006ff555553fd79528a3fffefa006ff5555535d79428a3effefa006ff555552480000002ad74fafa6fffffff3fd7bfffe3fffefafa6fffffff3fc53fff43fff4fafa6fffffff35d7beffe3effefafa4abffffa3fd7bfffe3ffea
  | 7, 4 => 0xfafa4abffffa3fd7bfffe3ffeafafa27cfafaf3fd7bfffe3d79efafa27cfafaf35d7beffe3c79efafa000aaaaa3fd7bfffe1528afaaa6ffffff53fd7bffea3fffefaaa6ffffff535d7befea3effefaaa6ffffff524802ad602ad74faf06fff5f5f3fd7bd79e3fffe
  | 7, 5 => 0xfefeefffffffbfdffffffbfffffefeefffffffaf8e7bf7dbbf7dfe00eff555553fdfd528abfffffe00eff555553fdfd528abfffffafa6fffffff3fd7bfffe3fffefafa6fffffff3fc53fff43fff4fafa6fffffff35d7beffe3effefafa6fffffff24802ad742ad74
  | 7, 6 => 0xfffffd4ffaaffebaffd7fff81fffff900aaaaafffffffffd528bffaafffffff53ffffffeabffffffaadabffff03ffffffeabffebff55fffff55fffffffa9ffffffff55fffff55ffebaff81fffd7fff00fff555553fffd528abfffffefeefffffffbfdffffffbffff
  | 7, 7 => 0xfffffffffffffffffffffffffffffffffffffffebaffd7fffd7fffffffffffffefae7bf7dfbf7dffffffffffffe4a02ad756ad74ffffffffffffffffffffffffffffffdabffffaffffffffffffebffffdabffffaffe53fff57ffe0fffffd4ffaaffffffffffffa9f
  | 7, 8 => 0xff00fff555553fffd528abffffffffffffffffffffffffffffffffffffffffffefae7bf7dfbf7dffffffffffffe4a02ad756ad74ffff900aaaaafffffffffd528bff00fff555553fffd528abffffffffffffffffffffffffffffffffffffffffffffe53fff57fff4
  | 7, 9 => 0xff00f32444442fae51208b3659ff00900000003fffd528a9528bff00900000003fffd528a9528bff00900000002fae5120891209ff009000000024a00000000000ffffffffffffffffffffffffffffffffffffffe4a02ad756ad74ffff900aaaaafffffffffd528b
  | 7, 10 => 0xff00fff5555524a0000002ad74ff00fff555553fffd528abffffff00fff555553fffd528abffffff00dab555503fffd528abffebff00fd4550053fffd528abfa9fff00b7c505053fffd528abd79fff00b7c5050535f79428a3c79eff00f32444443fffd528ab76db
  | 7, 11 => 0xff00fff555553fffd528abffffff00fff5555535f79428a3effeff00fff5555535f79428a3effeff00fff555552fae51208bbf7dff00fff555552fae51208bbf7dff00fff555552eaa51008bbd7dff00fff5555534f1840822edf6ff00fff5555524a0000002ad74
  | 7, 12 => 0xff00fff555553fffd528abffffff00fff555553fe5152803fff4ff00fff555553fffd528abffffff00fff555553ebad500abfd7fff00fff555553fffd528abffffff00fff555553fffd528abffffff00fff555553fffd528abffffff00fff555553fffd528abffff
  | 7, 13 => 0xff00fff555553fffd528abffffff00fff555553fffd528abffffff00fff555553fffd528abffffff00fff555553fffd528abffffff00fff555553fffd528abffffff00fff555553fffd528abffffff00fff555553fffd528abffffff00fff555553fffd528abffff
  | 7, 14 => 0xff33fff7777774f18c9a66edf6ff339cd333337fffddbaeddbafff0ffff5f5f5ffffd7aebfffffffaafff55ff53fffd57eabffffff55fff5555fffffd529ffffffff55b540000fffffd529fd529fff00fff555553fffd528abffffff00fff555553fffd528abffff
  | 7, 15 => 0xffccf32cccccafae73659b3659ffcc90088888bffff76db9528bffcc90088888afae7365991209ff88fffdddd53ffff76cabffffff44fffdd55dbffff729bbffffff44fffdd55daeaa73019bbd7dffc0fffd5d5d3ffff569abffffff33fff777777fffddbaefffff
  | 8, 0 => 0xffccfffdddddbffff76dbbffffffccfffdddddbffff76dbbffffffccfffdddddafae73659bbf7dffccfffddddda4a0224512ad74ffccfffdddddbffff76dbbffffffccfffdddddbffff76dbbffffffccfffdddddafae73659bbf7dffccf32cccccbffff76dbb76db
  | 8, 1 => 0xfff0ffff5f5f3ffffd79ebfffffff0ffff5f5f35f7bc79e3effefff0b7cf0f0f3ffffd79ebd79ffff0b7cf0f0f35f7bc79e3c79efff0900a0a0a3ffffd79e9528bffa0ffff5f553ffffd78abffffff50ffff555f3ffffd29ebffffffccfffdddddbffff76dbbffff
  | 8, 2 => 0xfffcffffdfdfafae7b75dbbf7dfff0ffff5f5f3ffffd79ebfffffff0ffff5f5f3ffffd79ebfffffff0ffff5f5f3ffffd79ebfffffff0ffff5f5f35f7bc79e3effefff0ffff5f5f2fae7971cbbf7dfff0ffff5f5f24a0285142ad74fff0ffff5f5f3ffffd79ebffff
  | 8, 3 => 0xff55fffff55fffffffa9ffffffff55fffff55fffffffa9ffffffff55fd4ff00fffffffa9fffa9fff55fd4ff00fffffffa9fffa9fff55900aa00affffffa9fd528bff00fffff5553fffffa8abfffffffcffffdfdfbfffff7dfbfffffffcffffdfdfbfffff7dfbffff
  | 8, 4 => 0xfff5ffffff5ffffffff9ffffffffddfffffddfffffffedffffffffddfffffddfefae7be5dfbf7dff55fffff55fffffffa9ffffffff55fffff55fffffffa9ffffffff55fffff55ffebaff81fffd7fff55fffff55fefae7ba1dfbf7dff55fffff55fe4a02a8156ad74
  | 8, 5 => 0xffaafffffff53ffffffeabffffffaafffffff53fe53ffe03fff4ffaafffffff52fae7bf68bbf7dffaafffffff524a02ad602ad74ffaafffffff53ffffffeabffffffaafffffff53ffffffeabffffffaadabffff03ffffffeabffebffaa900aaaa03ffffffea9528b
  | 8, 6 => 0xffff900aaaaae4a02ad7540000ffffffffffffffffffffffffffffffffffffffe4a02ad756ad74ffff900aaaaafffffffffd528bfffaffffffff3fffffffebffffffeefffffffdbfffffffbbffffffeefffffffdafae7bf79bbf7dffaafffffff53ffffffeabffff
  | 8, 7 => 0xffff900aaaaaf5f7befff5428affff900aaaaaf5f7befff5428affff900aaaaaefae7bf7dd1209ffff900aaaaaefae7bf7dd1209ffff900aaaaaeeaa7bd7dd1009ffff900aaaaaf4f1aedf744082ffff900aaaaae4baead7fc000bffff900aaaaae4a02ad7540000
  | 8, 8 => 0xffff900aaaaafffffffffd528bffff900aaaaafebaffd7fd500bffff900aaaaafffffffffd528bffff900aaaaafffffffffd528bffff900aaaaafffffffffd528bffff900aaaaafffffffffd528bffff900aaaaafffffffffd528bffff900aaaaafffffffffd528b
  | 8, 9 => 0xffff900aaaaafffffffffd528bffff900aaaaafffffffffd528bffff900aaaaafffffffffd528bffff900aaaaafffffffffd528bffff900aaaaafffffffffd528bffff900aaaaafffffffffd528bffff900aaaaafffffffffd528bffff900aaaaaffe53fff555280
  | 8, 10 => 0xffff92baaffafffffffffd57ebffff92baaffae5e52aff5407e0ffffb54aaaaffffffffffd529fffff900aaaaafffffffffd528bffff900aaaaafffffffffd528bffff900aaaaae4a02ad7540000ffff900aaaaafffffffffd528bffff900aaaaafffffffffd528b
  | 8, 11 => 0xfffff10eeaaeeeaa7bd7df3019ffffb30eaeaeffffffffff569bffff9efbbffbfffffffffddfefffff9cdbbbbbfffffffffddbafffff9cdbbbbbf4f1aedf74c9a6ffff9cdbbbbbe4a02ad7548924ffffd83afafafffffffffd7aebffffd83afafaeea86bd75c3861
  | 8, 12 => 0xfffff32eeeeeffffffffff76dbfffff32eeeeeffffffffff76dbfffff32eeeeeefae7bf7df3659fffff32eeeeee4a02ad7562450fffff32eeeeeffffffffff76dbfffff32eeeeeefae7bf7df3659ffffd22eeeeaffffffffff76cbfffff10eeaaeffffffffff729b
  | 8, 13 => 0xffffb7cfafafffffffffffd79fffffb7cfafafffffffffffd79fffffb7cfafaff5f7befff7c79effffb7cfafaff5f7befff7c79effffb7cfafafe4a02ad7568514ffff928fafaaffffffffffd78bffffb54faaafffffffffffd29ffffff32eeeeeffffffffff76db
  | 8, 14 => 0xfffff7efefefefae7bf7dfb75dffffb7cfafafffffffffffd79fffffb7cfafafffffffffffd79fffffb7cfafafffffffffffd79fffffb7cfafafffffffffffd79fffffb7cfafaff5f7befff7c79effffb7cfafafefae7bf7df971dffffb7cfafafe4a02ad7568514
  | 8, 15 => 0xfffffd4ffaaffffffffffffa9ffffffd4ffaaffebaffd7fff81ffffffd4ffaafefae7bf7dfba1dfffffd4ffaafe4a02ad756a814fffffd4ffaaffffffffffffa9fffffd80ffaaafffffffffffa8bfffff7efefeffffffffffff7dffffff7efefeffffffffffff7df
  | 9, 0 => 0xffffdabffffaefae7bf7dfbf69ffffdabffffae4a02ad756ad60ffffdabffffaffffffffffffebffffdabffffaffffffffffffebffffffcfffafffffffffffff9fffffff6ffeeffffffffffffedfffffff6ffeefefae7bf7dfbe5dfffffd4ffaaffffffffffffa9f
  | 9, 1 => 0xfffffffffffffffffffffffffffffffffffffff5f7befff7effeffffffffffffe4a02ad756ad74fffffbbffffefffffffffffffbfffffbbffffeefae7bf7dfbf79ffffdabffffaffffffffffffebffffdabffffaffffffffffffebffffdabffffaffe53fff57ffe0
  | 9, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefae7bf7dfbf7dffffffffffffe4a02ad756ad74ffffffffffffffffffffffffffffffffffffffe4a02ad756ad74
  | 9, 3 => 0xffffffffffffe4a02ad756ad74ffffffffffffffffffffffffffffffffffffffe4a02ad756ad74ffffffffffffffffffffffffffffffffffffffe4a02ad756ad74ffffffffffffffffffffffffffffffffffffffefae7bf7dfbf7dffffffffffffe4a02ad756ad74
  | 9, 4 => 0xffffffffffffe5e52aff56aff4ffffffffffffe4baead7fead7fffffffffffffe4a02ad756ad74ffffffffffffe4a02ad756ad74ffffffffffffe4a02ad756ad74ffffffffffffe4a02ad756ad74ffffffffffffe4a02ad756ad74ffffffffffffffffffffffffff
  | 9, 5 => 0xfffffffffffff4f1aedf76edf6fffffffffffff4f1aedf76edf6fffffffffffff4b0aed776ed76ffffffffffffefed6bff5ebff5ffffffffffffeea86bd75ebd75ffffffffffffeea86bd75ebd75ffffffffffffe4a02ad756ad74ffffffffffffe5ffeafffeafff
  | 9, 6 => 0xffffffffffffeeaa7bd7dfbd7dffffffffffffe5a63af7d7af7cfffffffffffffef9efdf7efdf7fffffffffffff5f5aeff76eff6fffffffffffff4fbeedffeedfffffffffffffff4f1aedf76edf6fffffffffffff4f1aedf76edf6fffffffffffff4f1aedf76edf6
  | 9, 7 => 0xffffffffffffefae7bf7dfbf7dffffffffffffefae7bf7dfbf7dffffffffffffefae7bf7dfbf7dffffffffffffefa43bf757bf74ffffffffffffefae7bf7dfbf7dffffffffffffeeaa7bd7dfbd7dffffffffffffeeaa7bd7dfbd7dffffffffffffeeaa7bd7dfbd7d
  | 9, 8 => 0xffffffffffffefae7bf7dfbf7dffffffffffffefae7bf7dfbf7dffffffffffffefae7bf7dfbf7dffffffffffffefae7bf7dfbf7dffffffffffffefae7bf7dfbf7dffffffffffffefae7bf7dfbf7dffffffffffffefae7bf7dfbf7dffffffffffffefae7bf7dfbf7d
  | 9, 9 => 0xfffffffffffff5f7befff7effefffffffffffff5e53eff57eff4fffffffffffff5e53eff57eff4fffffffffffff4b2bed7f7ed7effffffffffffefef7bffdfbffdffffffffffffefae7bf7dfbf7dffffffffffffefae7bf7dfbf7dffffffffffffefae7bf7dfbf7d
  | 9, 10 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefff7ffff7ffffffffffffffebaffd7fffd7ffffffffffffff5f7befff7effefffffffffffff5f7befff7effefffffffffffff5f7befff7effefffffffffffff5f7befff7effe
  | 9, 11 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef7fffdffffdffffffffffffffffffffffffff
  | 9, 12 => 0xffffffffffffffffffffffffffffffffffffffffbefff7ffff7ffffffffffffffebaffd7fffd7ffffffffffffffebaffd7fffd7ffffffffffffffebaffd7fffd7ffffffffffffffea03fd757fd74ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 9, 13 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7bffff7fffeffffffffffffffef7fffdffffdffffffffffffffe53fff57fff4ffffffffffffffe53fff57fff4ffffffffffffffe53fff57fff4
  | 9, 14 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 9, 15 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1274 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_1128 : ∀ i, 1128 ≤ i → i < 1152 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 1128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1152 : ∀ i, 1152 ≤ i → i < 1176 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1176 : ∀ i, 1176 ≤ i → i < 1200 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 1176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1200 : ∀ i, 1200 ≤ i → i < 1224 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1224 : ∀ i, 1224 ≤ i → i < 1248 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 1224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1248 : ∀ i, 1248 ≤ i → i < 1272 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1272 : ∀ i, 1272 ≤ i → i < 1274 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 2 1272 = true)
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
private theorem wjoin_1104_1152 : ∀ i, 1104 ≤ i → i < 1152 → wireDOK i = true := range_split wcheck_1104 wcheck_1128
private theorem wjoin_1152_1200 : ∀ i, 1152 ≤ i → i < 1200 → wireDOK i = true := range_split wcheck_1152 wcheck_1176
private theorem wjoin_1200_1248 : ∀ i, 1200 ≤ i → i < 1248 → wireDOK i = true := range_split wcheck_1200 wcheck_1224
private theorem wjoin_1248_1274 : ∀ i, 1248 ≤ i → i < 1274 → wireDOK i = true := range_split wcheck_1248 wcheck_1272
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
private theorem wjoin_1056_1152 : ∀ i, 1056 ≤ i → i < 1152 → wireDOK i = true := range_split wjoin_1056_1104 wjoin_1104_1152
private theorem wjoin_1152_1248 : ∀ i, 1152 ≤ i → i < 1248 → wireDOK i = true := range_split wjoin_1152_1200 wjoin_1200_1248
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_768_960 : ∀ i, 768 ≤ i → i < 960 → wireDOK i = true := range_split wjoin_768_864 wjoin_864_960
private theorem wjoin_960_1152 : ∀ i, 960 ≤ i → i < 1152 → wireDOK i = true := range_split wjoin_960_1056 wjoin_1056_1152
private theorem wjoin_1152_1274 : ∀ i, 1152 ≤ i → i < 1274 → wireDOK i = true := range_split wjoin_1152_1248 wjoin_1248_1274
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_768_1152 : ∀ i, 768 ≤ i → i < 1152 → wireDOK i = true := range_split wjoin_768_960 wjoin_960_1152
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_768_1274 : ∀ i, 768 ≤ i → i < 1274 → wireDOK i = true := range_split wjoin_768_1152 wjoin_1152_1274
private theorem wjoin_0_1274 : ∀ i, 0 ≤ i → i < 1274 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_1274
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1274 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_1274 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1274 then wireAt i else 0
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c0 : span (Z 5) 10 0 = true := by decide +kernel
private theorem z5_b0 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok z5_c0
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := z5_b0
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
private theorem z6_c10 : span (Z 6) 7 320 = true := by decide +kernel
private theorem z6_b10 : ∀ i, 320 ≤ i → i < 327 → Z 6 i = true := span_ok z6_c10
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := range_split z6_b8 z6_b9
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 327 → Z 6 i = true := range_split z6_m0_4 z6_b10
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 327 → Z 6 i = true := range_split z6_m2_0 z6_m1_2
private theorem z6 : ∀ i, 0 ≤ i → i < 327 → Z 6 i = true := z6_m3_0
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
private theorem z7_c95 : span (Z 7) 30 3040 = true := by decide +kernel
private theorem z7_b95 : ∀ i, 3040 ≤ i → i < 3070 → Z 7 i = true := span_ok z7_c95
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
private theorem z7_m0_47 : ∀ i, 3008 ≤ i → i < 3070 → Z 7 i = true := range_split z7_b94 z7_b95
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
private theorem z7_m1_23 : ∀ i, 2944 ≤ i → i < 3070 → Z 7 i = true := range_split z7_m0_46 z7_m0_47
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
private theorem z7_m2_11 : ∀ i, 2816 ≤ i → i < 3070 → Z 7 i = true := range_split z7_m1_22 z7_m1_23
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 7 i = true := range_split z7_m2_4 z7_m2_5
private theorem z7_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m2_6 z7_m2_7
private theorem z7_m3_4 : ∀ i, 2048 ≤ i → i < 2560 → Z 7 i = true := range_split z7_m2_8 z7_m2_9
private theorem z7_m3_5 : ∀ i, 2560 ≤ i → i < 3070 → Z 7 i = true := range_split z7_m2_10 z7_m2_11
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m3_2 z7_m3_3
private theorem z7_m4_2 : ∀ i, 2048 ≤ i → i < 3070 → Z 7 i = true := range_split z7_m3_4 z7_m3_5
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m4_0 z7_m4_1
private theorem z7_m6_0 : ∀ i, 0 ≤ i → i < 3070 → Z 7 i = true := range_split z7_m5_0 z7_m4_2
private theorem z7 : ∀ i, 0 ≤ i → i < 3070 → Z 7 i = true := z7_m6_0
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
private theorem z8_c51 : span (Z 8) 16 1632 = true := by decide +kernel
private theorem z8_b51 : ∀ i, 1632 ≤ i → i < 1648 → Z 8 i = true := span_ok z8_c51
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
private theorem z8_m0_25 : ∀ i, 1600 ≤ i → i < 1648 → Z 8 i = true := range_split z8_b50 z8_b51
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
private theorem z8_m1_12 : ∀ i, 1536 ≤ i → i < 1648 → Z 8 i = true := range_split z8_m0_24 z8_m0_25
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
private theorem z8_m4_1 : ∀ i, 1024 ≤ i → i < 1648 → Z 8 i = true := range_split z8_m3_2 z8_m1_12
private theorem z8_m5_0 : ∀ i, 0 ≤ i → i < 1648 → Z 8 i = true := range_split z8_m4_0 z8_m4_1
private theorem z8 : ∀ i, 0 ≤ i → i < 1648 → Z 8 i = true := z8_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c0 : span (Z 9) 32 0 = true := by decide +kernel
private theorem z9_b0 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := span_ok z9_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c1 : span (Z 9) 31 32 = true := by decide +kernel
private theorem z9_b1 : ∀ i, 32 ≤ i → i < 63 → Z 9 i = true := span_ok z9_c1
private theorem z9_m0_0 : ∀ i, 0 ≤ i → i < 63 → Z 9 i = true := range_split z9_b0 z9_b1
private theorem z9 : ∀ i, 0 ≤ i → i < 63 → Z 9 i = true := z9_m0_0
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204481279560632099594892404223639552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (340204481279560632099594892404223639552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204481279560632099594892404223639552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 7 → Bool => (340204481279560632099594892404223639552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_full

end PEqualNP.Outside.V_meta_113451__k11_aux

theorem PEqualNP.Outside.V_meta_113451__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204481279560632099594892404223639552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204481279560632099594892404223639552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113451__k11_aux.upper, PEqualNP.Outside.V_meta_113451__k11_aux.lower⟩
