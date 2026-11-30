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

namespace PEqualNP.Outside.V_meta_112063__k11_aux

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
def goal_63 : Nat := 0xfffffffffffffaf0ffccf80000000000fffffffffffffaf0ffccf80000000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 71), (9, 73), (11, 43), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 84), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (36, 44), (36, 100), (37, 45), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 56), (40, 104), (41, 43), (41, 45), (41, 57), (41, 105), (42, 43), (42, 46), (42, 58), (42, 106), (48, 50), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 68), (64, 80), (64, 96), (65, 69), (65, 73), (65, 81), (65, 97), (66, 70), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (72, 73), (72, 76), (72, 88), (72, 104), (74, 75), (74, 78), (74, 90), (74, 106)]
def r1sG : List Nat := [4, 5, 6, 7, 9, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 34, 35, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 41, 42, 42, 42, 42, 48, 48, 48, 49, 49, 49, 52, 52, 52, 53, 53, 53, 64, 64, 64, 65, 65, 65, 65, 66, 66, 66, 67, 67, 67, 67, 72, 72, 72, 72, 74, 74, 74, 74]
def r2sG : List Nat := [68, 69, 70, 71, 73, 43, 75, 44, 76, 45, 77, 46, 78, 47, 79, 80, 81, 50, 82, 51, 83, 84, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 50, 98, 43, 51, 99, 44, 100, 45, 101, 46, 54, 102, 47, 55, 103, 44, 56, 104, 43, 45, 57, 105, 43, 46, 58, 106, 50, 56, 112, 51, 57, 113, 54, 60, 116, 55, 61, 117, 68, 80, 96, 69, 73, 81, 97, 70, 82, 98, 71, 75, 83, 99, 73, 76, 88, 104, 75, 78, 90, 106]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [73835307677792, 81532075125828, 45308267604792, 45308738554156, 34403395985488, 81540477112416, 46407778841144, 73801315140681, 81532056841284, 58592466849888, 43015226810418, 45398329209440, 45256593320747, 73844029939785, 73801081827920, 46348120966188, 73848190682208, 73801080187721, 58592635412560, 58562536693840, 81541201938761, 46408250968376, 58455196052274, 45368400163401, 34403398986825, 73895603101764, 34266378428460, 81497695215684, 34403395526724, 46313879134258, 43062032804914, 34261611328073, 73895437219936]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 16
  | 6 => 308
  | 7 => 3070
  | 8 => 1631
  | 9 => 63
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf3dafbfeea6befd8c7d0b008acb929129511740f947cf9c961966a725df9ee65494cc1f6490f6fb13f091c1e3a443adf3392352c296905c71a2cbd420f0839b0
  | 6, 0 => 0x38e1745b37de05e837c7482937c70d7e376bf13d36a7a2a6368a885c356f0909353c8f27322de9ae31f75c6431c00f3230151a1a2e23ccfd2e049a672ca025a52a7bf4eb29e7c0a824714673236d8a5a2299d545220ff10c21cfcfb221903f10216a62d2206a935c1fe1ff1f1f20a27b1dace8a71b5c24a11ae141251ac2d5e619bf9826179ccea3178ad40c17574434159ecf4414dfd360141a76b9132e1eaa125ac10d10b13dac105935511017cada0fdb84240e2361580d94f4230b521fce0b0fd9760abf820b0a1a0cb709cbe685093d97080790480d06b721fd06a38539064ae6150560e5f704dc089704c6bc0b03e2167a03ae5fe201d740340097b801
  | 6, 1 => 0x6b4dfd406ae878d06ac240326ab0f3a86a1d236d6a162ab669b79ead6957477768bb8b6d679cf81d66fa8e6b66e88264658231226533e35162f15307629eac93622b66a5619ed69a60bcd74b5b2711f75ae147445ac89a0d5953dc7258c552fc5825131256e72817569d531d54e9a5ed542c5c4c5377b10d535d724353575de6521571ad51085f3b4fba414c4eb54a954e7659eb4dd944924cb8c2714c7f86554b37cdd14a4b555b4a26971a4892fbbf485c42964816ed6947232d32451925f343994fa84392d4774277837e4107745d3f46c19d3e77e15b3e630a1e3e35c2573e2668ed3e1f61fe3ddff9da3d49dbdf3d1991933a71abe23a0d67fe397b9e47
  | 6, 2 => 0xa02461119f4d1b829edd88669e444e2a9d9e64d09c8903d99c296811999ce97299706beb9968876d98322c5997cb5ceb95fd8ce895f23b2095d5085594f24922948bca4c94581f369418f1c79321bbee93117421906429448f9615868f6233da8dd24bb08ca418d18c45e1668bf73955891ef90587d1e93883250bba82ca35cf82832f32822f929382045ec880ce1f5980cc4292804e796e804d1533801eb05f7f56d74b7f0860a37ec584737ea15c127e4da8417e1db31d7c6851b57b5c82e27b4a27b87b4979d379cb06ae780a6d1d76c777fd762b993176171e02757cdd7a715dd6866f8e4f256eb9fa666dd3636a6cf7a69a6c3fec4c6bf8be386b717aa5
  | 6, 3 => 0xd837ea84d82eb67dd62bbfafd5ff5467d5aa2a5ed53e4747d4ad99d8d441e03fd39e6323d1eea083d1ea3eebd1828903d01ee112cf6f4d21cf5a2043cebff657ce83a500cc9823c4cc04529ccbd1a968c89a510ec7982541c66aeef8c553ccb0c46c0df0c3e73c70c32dffebc29294f2c23cabdac1ddb957c0dea8e7c00e08d3bef7a716bc006f07ba82bf87b9605a43b8f9aaf8b63ba18fb5dd3b3db50d1501b4e93d0db4350713b3fcfac4b2fe2f83b2386b6db1af2960b18e9e29b0ff3fd3b04a3e89afa63d1caecfec65ae2d6b03acbb5b16aa7e8d95a8ad95aca893cf29a636d692a4841445a3c91d15a30e2f1fa2fe6c4ea29f577ba2847ceba076def2
  | 6, 4 => 0xffacc6b1ff8c87d4feccc8dbfd7e680dfc86d557fb3ed001fb151c21fafd84f6faa51d6efa878646fa85a748f89f22a3f657642af64ec512f4e30827f45e30e0f348ce00f1f42682f1e092bff159fc96f14668d3f13c561beec563aeed106a28ec2720b3ebfa9311eb477cdfeadd2960eabe31f9ea63c9e4e82b6c6fe8165e40e805881de7177c36e6efc0e5e5c84abbe59ac222e56a8bcbe477935be298a709e17da49ae130ec17e110baf0e00ed951df5cef78df39bf8edec20f55de67297edc662da2db2ab59ddae1a275d9b15d20
  | 7, 0 => 0x6f50be806ec302b06e128cc06c10bd706a6b0140697c5c50680c11a065e7ea60655df8e06504473064f84d6061827e30603ddaa05ec3ba605eba4d205e7a60505d0aab705b8066d05ab63710570852b0560e5f70537312304f511a004eafa7604cd4ef004bdfd1504af2a770477114d047669ac045b156b043830370431abe803c268dd03b3cfcc03ab37b403854c20035f1e5b035811a50357473f03548e6103347f4802fe4b1902cb752402c629f902b00350028df6f20284f6ae0266d8110258c8fb01e9e4c501e7ad3b01c572d901bdf88801a9994901a7337401a289cf01925d00014d7aff013e72590112de72010d098800da85ac00d09b22009b0528
  | 7, 1 => 0xcaf95dd0ca6a9960c9535c70c7960220c75d93e0c5a41170c44f7170c38e15d0c2cf64f0c0a9a7e0be1c84c0bde3dee0bd946370bc0c7830bb461790bb18b870b8c924a0b603f200b5a47880b5311050b45ea7d0b3c64570b101d760b048c6e0acd4d620abf49910a93a5d40a9032790a8cc1c40a8378680a76b3880a75f38a0a4eaa4d0a3c3c560a2c22f70a2a1a660a15a49d09fa7a7c09f0246d09ea444c09e74e85094841f7093ba60b092354be090183b308ff12c708fb920e08d626e408bb7cf808a5546b089f21c40862d8ce085402dc083300da080ba65a07e212ea07b3852e07ad338c0790480d077b22800762c266075b2e8007527bea072ee8fc
  | 7, 2 => 0x1205e1dc11fff03711eb063011de5ab011c91c7711c064ba119ab1631193bac71191f132118db6b211767d64115a2b27111aecc810c378e510bb110410a83058109a83cc108162d0108115e8107f80a91067208f10475c46104558ef101023b2100d5fb8100524d50feffbb80fe31d770fd0cc8f0fbfdca00fbc95040fbad5680fb3e12d0f9453a70f8154230f80b2290f7076810f3995ce0f375c3f0f3190460f2868540f23380b0f1c860c0f0b67a30ef099cf0eecac370e81582b0e75421d0e7256cc0e6a7f740e3178be0e16c2770df47bec0de4cb3f0d9a109c0d99d9790d8b1e2e0d6be8f70d2998d90d293ecc0cfc260a0cf40c000ce3791f0ccc85e1
  | 7, 3 => 0x15b52dbb15b3953615ac8d5215a4be27159bef7715886e4515879b201580a11515680073155e9f40155c2bda1553002b15512f991542337f152b452c151e2b79151ace91151925d8151606ed15117c8914f9000214f862ec14f1ec3a14e4aed314c6c28014c525ac14a619001497ec0d148dcfc7148afbd0146a9338145605f2143ecd21143ec0de143367f3142d354c1424cf7d141e3ed61417f341140ff2fe13db13c113c1146213a751b71354d00f1349d39913428f67134198b61340614d132801331313b6fa130d48c812fcde0a12fc14f612ec421e12ebacae12e8d30712d539ee12bb6b9112a7ac971298bf8d1264668a124338121227b2e71224272b
  | 7, 4 => 0x1a2127331a206a141a1cb7c319f33624197afe7f196d4f0b196a1a671968802519675a7a193e69f5192a8a6018f368ca18f1a19c18d0a0d318b7ba2d18b7ac6118ab845d18994aee18989fbb188ff77d18718ca7185599b9184667c91839b9da1821f8bb182122b4181f7fe4181dbdf817f6497f17c5305c17c1254e17bcb62417a70719179c9b141798c5d6178606501776785917749721176fdbd4173f6e9517215f661704935b16f9d56916f727d516e724b416e043e216dcd2fd16cbd3211680afcc1662f6a6165ec1ec165ad8df16520091164cfac816332e0e161cd7791616d6b116126e5d16118bf016115d0315e9210415dc5d6b15d0cc6315c71d92
  | 7, 5 => 0x1f8370101f4f3ad71f15b9921effa7e81ef975411ee8f8511edf23141ecbbea31ec5be421ea1ca821e8d54571e8726cd1e7c40a91e5889591e5732431e563e891e3e48ba1e2a7bd41e1e20961e0dd8ab1dfee4e31dfd338b1dfbb3d41de579cc1de4d0af1dd352351dada13f1d9c0e9f1d8286561d572fff1d2ab0251cfee3f11ce8ebe01ccaaeb81c912d731c88068e1c6a81671c5e31271c361c7d1c2c48161c2076501befbfd51beaf9421be43f331bd9944f1bb712981bb4496e1b8014351b7a58c41b762dbb1b5c24a11b5a3d131b593a4a1b4692f01b3e6b601b3a45c11b1dd70d1b19e8031ad164ca1a8589ee1a66a71d1a60c82e1a3368361a2fbe41
  | 7, 6 => 0x24b8a79724a59d5e24a15c0224849c7e247fb5242434880624211381241498f923ce120623c7cd6223b2a44523aa8b2d239482652383ec56233dcc9c23351aa122e00d3022df98b222c5605722b174d222984795228276fd22447c85223c1bc92233fac822087f4c2204269d21eb35ac21d502e821aaeb0121a342242194fd3a217e4b5b216fd33a215b9fa2214dad122143414321306b99212e1826212c9b45210dd6832105e50120f6691320ddcbe520dda79f20ac3f01209f873f209d2f502077bce0206f331420604fcd2057de542044d94d201e02f320112f601ff8a6c01fe53ea01fe37da31fd8b0351fcc26e61fc63bf11fc087c11fbed4761f8e153b
  | 7, 7 => 0x2a59d22b2a3631542a0d916729f2277d29b534d029afdea12984555a296e0a7729499cee293991652938ba08292d13202926beff292072a628fad29228f0f19a28e9387628d4c17928cabd7e28c422be28bd83542887ce3928428fb228244dd028236ff428226727281fabdb27f9bc8427f3b4bf27e974ab27b0380f27ae89d827aa3b4427863cc52781cae927658f7c2731ea11270a85e72704414326d5629c269b4743265211a8264bdcbd264451e3263fde822627206b260dc527260a913c2603421a25ed559225810f732575ec37257517db2561db3425495fec2547fdea251cd3b42507158024f7147924e5f34624e527a024e0c13724ddc87f24dbd34a
  | 7, 8 => 0x2f68bc782f5db31e2f5a4d322f4bf5192f2ae5982f053c6b2e940d572e8029972e7d70d42e5848b12e3fad9b2e015a962df222392df159882deaee042db18c212d784d242d77e00c2d66fd262d5a540c2d2eacab2d2ddc432d29e2182d127dbf2d10c91f2d10b8ac2d050d282cecae072ce910672cc4ae6e2cb4c4a12ca828b52ca35b662c9d7c0a2c9349602c83463f2c7da8c82c772af62c3cfd682c27ffa22c213c362c1bd43f2c0f81382c09d8c42c08ec0a2be341c02bd4118a2bb418ca2bb147812bb02c8c2b7f5eb12b7a64072b787ef62b48aedd2b3d326c2b25e88c2b18dce22af538932ae3138d2ac63a9c2ac4e6b52abe3eca2ab752252a92c32b
  | 7, 9 => 0x3436a27834332bc2342b80bb3428488134245365342449f03413d96733fdf14c33e697383381c847335a828c334dbb13331e53d332f22b1c32d9f44932c2763132bffd9932b9a33532a372bf328c5b41327d2a32327ac9cd3264eca4325f95c8325f4317325b5927325567823252a30a324dab52321cd60a320c85d7320b14d432079df531ff29df31e32dfd31dfcf3f31d0813831c869a131bdcbf331a4c2203188ee443183834d3182dca4313be85e30ebb04830d4f7f430affe9d30ac4452309398fa307d62b0307832ca30733b2830505e12302bc9523020fa3e300ed673300aeb422ffc96b82ffa05632feac5ba2fe9199b2fe25be82fb268622f8f57af
  | 7, 10 => 0x3969501c394f71373948e015393d1ed93937d8f2392c3bf3392431393914aadc38ff4c8338e6ba1138db299738b7deeb38b5e5e238aeb629389830e9387a036e386d67823864e5963858153237da882837cfdf4837c454e837b4511437b3937a37a1410d3796ff92379074c63763cd733731c48237267f26370eb3b036e7a2d536e20a4236e05a6936c7d95b36b550283690aa9f368a2ef4366b5b4f36351ad63632911e35ebf53035e984de35e29fdd35b922ca35b4168b35ac86de359d3bbf359c6351358f5b7a357fed8d35776649353df229352c5dcb3526f09a35261220351a9cf735172e86350f0bef34f8495934e34712348db329348be5cd3480730b
  | 7, 11 => 0x3ea82ba63e909b863e8065c83e711c453e6fb5543e4e083c3e4819cd3e3de7743e37b4cd3e2ae7793de0b2e63dd46b7b3dcb93e33db7b5733da9500f3d9001a83d8d3d673d8c3d8e3d78144a3d58a7573d54e4433d465ccf3d36b42c3d2282063d0c457b3cfb62953cf235383cef04da3cd8b75a3cc910013cc674073cb48d673ca5c3fd3c9c99913c5f2b183beceff23bdba2c13bbc65113ba79ab53b7cfeb63b6db4b03b6aaa2c3b4e10023b3f7b1d3b3cf6ce3b234ce43b104d603b0548803af0c4f53aebc6a63ad3b2173acedd4c3ab3ca4b3a87b95c3a76d6763a1d4e5939f1c40939e159cb39c49df139b8020539ac08ed397b9e473979299a396fc94c
  | 7, 12 => 0x44628fe5444a4e8f4444e4f74444c3b3441558314409a6a943fdcbfd43f4311743f39d5543bcadf04378c6c0434728134326d569431e884e4317a3bd42f9b33142df8c6f42c22be242a12eb3429a522f426e4ada426c36e34265f7eb4264aab642633f87424d3e3e4241ad36421e1a7d4219e07442125e2f420a07a041f9d70141c729ae41b3145241a5fa4f417deae6417a5b55417a08b84179464d417434ae416943bf41522694414c4e17413821d14121b66f40d66c0840ab5f91409a5098407ace3b40762cfc407491a6404e86f6401d1e24400a321e3fffde613ff11c2a3fed874e3fde99633fc5edf93f8285ea3f76c1573f4611c33eefa88f3ee243b9
  | 7, 13 => 0x48216bdd482026b048194bbd48158c6f481521d0480ad2574800e5d247ff8f4e47f94b0547f77ab247f1890d47e5206447d0201c47ce62a547b84d3247a4f74f47a444dd479b4b6a47933aa5477f4f88476ceef84742459d473011364729e09d471d77a94702359b46f79a3846f06f0046e989a846d809e946d58c2d46ca874d46aa4f464691a2d8469184cb4671197f466624eb4660eddc4658b9654654179e4634446c460a1cf045fd37e045caac5e45be8f7945b8069b458830024574bee6454861304544ceb64543a9a3453093df4521951945171053450e1ee244f9d4a944e232a544dc9c8544b7489c44a2d4c4447534ea447488444473f4f644667c2a
  | 7, 14 => 0x4e07d1434dfba6004df0e2584deac8434dd8404d4dbf15ce4dbb04674d9fda4a4d8108654d6076734d4eacb84d3f9a224cda8d214cd350ca4c9d5ca04c6cd6a34c5ad9764c4648ad4c04ce9c4bf869714bf460374bd287fb4b9fdf0e4b8ff29e4b7088bb4b6a56144b5038164b4dc0c44b44a6fa4b22ed4e4b2194454b0c93fd4b0abad04b079fc34afe352a4afb98124ad7bf4b4ad15c3d4ab6be824aa4b2cf4a80b9b84a7f689d4a7eb97e4a03264149dfe14d49d64d574982b8c34977d8674973bef3496ec66e49060d5048f0fea748e6badf48dd458448d1b47c48cf11fa48abb52148a06fef487608e748597d5c4852535f484cd01e48431b98483beb19
  | 7, 15 => 0x529bbde5527e9dfa52799f64526f8e13525d1540524ac1455233afaf522736a75200900151fa5d5a51f8302b51ef016451e97d8251bb1c6c51b2ae14519f1c37518e3c70516ddd40516cccdd516bf89c5165f2235120b7e3510e8ed951040a6750a523db50a1966f50a04628509d4e2f508e57825087e8315073eeba506afed750681391505ce1aa5043f5eb500f8d5c50056b994ff4cd294fe3ada04fbdfe8a4fb96fe44faead6f4fa1e5214f7c16044f7c03e24f75d13b4f0e4d644f0cbf6b4f05709b4ee66d144ee501a04ee2bc8f4ed7e7244ecd58634ec3f9204eb0cc674eacfc9c4e8a34a54e774b224e6a249a4e57e9d94e56b4404e31695f4e2b36b8
  | 7, 16 => 0x589294ca5880620b587aa46e581e07e557e95fc957bf586157a4c97e579ceaf85797c6c8578e96ba574f64585738f4b35735c788571aeac95715d19956ecd67b56d1b580569f06105684d46f5665d2d35663d51d564d0ced5646c5435644d20a561ffb13560e9a155601fe2956009ed055ff68d055f1da9c55e74c7755deeb4a55c9ab31558d3db55581d516557fcfc3556d1f105540aee9553d03e2553b6a3f553a98ea549450c754804a55547e65445468a710545222d954511212543b066354373a335421ca37541cf306540ad8655400485053ba289653b2fad453b06c9853a52bea538da2d65388968653661c8153295ef2531435d552b877c352b5adcd
  | 7, 17 => 0x5d7d5bf25d745b7d5d5bf7a75d4cc6115d1ff1175d109d2c5cf405ab5cf386f05cca7d1a5cbc42095cbb41595caecb6b5c9607135c7562555c7150595c6f476e5c3254c15c2e59b05c263ffe5bfde5b55bf4daf05bf3d5755bdfbed85bbcd5ec5bad3d735ba8ec6d5ba23bd85b7163d05b705f3c5b6e118b5b66ed6a5b58d30d5b5428265b4142af5b39a4b35b2943fb5b245c085b0c506a5b0664225b04ee2a5aee50d05ae55f6b5ae0f0415ac93b6e5aaa406d5a7dbaa95a78dddb5a723b6959da349d59cdd0ad59c515fa5986766b597ef5e0597611025964e182592aa25c5928803c58e80bc958e2614b58cc9aca58c5f66a58c5e0f658c171d4589fcbee
  | 7, 18 => 0x62ffd15362f725c762e4e88662dddb9962ca4c7e62c4de5c62b3b1d762a61f8a629724816279b6a9624eb956624cdd326246de4d6237fc6561c87e9f61c83a5a61bebb0a61ba8ae661ac8b4461a412d16196f2f3615bbb916154eeb0613212c8611111ff610242af60f8c03860e77a6160dbc9c560d568a260c40b0960a6545260959cdc604ef39d6047369a603bfe595ff102c45fd83fe85fabbb4f5fa00d0e5f8dd89d5f22be625f13f9f25f1069515f0d48575eebaaa05eabfdc75eaa856c5e9eecec5e8e554b5e7db6905e7d74675e79670f5e59e2cb5e47d6ac5e41620b5dfb5c0f5df59ee75de72e105dda60955dcbb5485dc5cece5d99f73c5d85fb7d
  | 7, 19 => 0x68c18d1c68bdc6bb689442d4688ba60f6881079e68512e9e684fc31d682c2d8e6815871567d7022067c045a067b05bf067aee5f06797bce8678c25cf6781fd73677b0b606725d6f06701274d66fa99a566ee429366e336db66d462a866b0f10566a46d99665b9b846620497b65ddad8965cfc23165a26e1a659d44186541d3bc651909de650cbfe764e53cda64d372a164c9053e64a8d84964a8c50b6496cc426484e0456478c016646a22d4645f1df464597b626457d397644b35d5644589926445616b64438036643b610964359722643376c8642241cb64060e3563fb1a5a63e7e15663ac3e8d637ecb896376b4c8635725f2631b7dec630b2c0463059b1b
  | 7, 20 => 0x6dc1781e6dac1e9a6da424036d8d79276d7fc9b36d4e068b6d4275836d2907cf6d2205ff6ce1b89c6ca53c696ca223d86c8b50b46c8109446c7b12f16c79aba66c795c206c76f2e56c7510036c6ee3fa6c6dd70b6c5cf4256c4af91c6c2d0dfb6c2c393c6c00ed3b6bedc7dc6bc600066bc0bca86baabba06baaafd16ba0df4c6b9e1fb46b8b6b006b8488396b7a0ae16b6ac1b66b41486c6b3d74bd6b38bb5f6b3168a16b25a07b6b1df6a16b100f266b09addd6ae54a936ad06f506abee90f6abd55136ab0b4656a713c946a4dc7956a2af70e6a223ec36a11dc5f6a0dbf3b6a077a9769fd1e6169df38c169cd6d3969cb8736697cdade6924894568cdf3f1
  | 7, 21 => 0x72fea2c372f8ef5672f86d8372f2ac1b72e8bcb272df9b8172d91a6772ca44da72c1c6bd7299a17572932a0f72836d2f723bb19a72328121722ff7a97228e76e71e5fc1071954066719500fe715f63aa715c9fc9713fa8d87137e7f670f1227b70f0ab1470e19ab170d5c63e70c3f1c770bbcef770a41a17708d25a770868e187061862970235e3d7019dc88700424ba6fcd39966fc37cc06fbfb6b56fb2cb576faac1d66f5c367a6f3b01f26f2cba066ed852e76ed813aa6ed4205a6eca64366ebdece96e751fa36e5d61a76e552a116e4198106e4063366e2e43236e2e402a6e0899886e03fccf6dfcaa386df337786dcdc76d6dcced716dccdffc6dc6ed08
  | 7, 22 => 0x7903955878ee397078d5d95678b7298078a7f128785ac285783ed7147833460c782fc763781e3e8878102bbe77f4f4ed77cd323d77c28a6c77a7890d77a4ad2877a4129977943044778b3ed37776f49a7772d533775f8e21775f5296775adc957740af6e7735279b773280c577296147771f7d7e7719c20e76db608676b3b31976783e7f7668c8177634629576190a4f75fda89675d42b9a75b0524b7590c603758eebcb75894b9e756d4c49754c368e753889c9752c5d6f751e4ea474e9c81274d3ba8c74ca5e2f74bddbd5749239cf7459469c74231a407415d82273e43bf873e086d273815f3f7355acf3733cf97873246b19731e9c42731e3f8072fff0a1
  | 7, 23 => 0x7dab1cdf7d9822577d812bf37d54df3c7d53849f7d3c1fa37d33de737d1ebf637d1c89ba7cfec1167cfc888e7cf4fd5d7cc2a4a77c919dbb7c89dc007c82e1f47c7054f07c6615dd7c47ddd27c2aad517c2582517c0f82a57bffd8b47bff6b0a7bf980e57bbc6b067bb011c97ba9a6af7ba3c7b37b7895217b780a247b5a65757b5517bc7b2dc61e7abacd8e7ab3687b7aa8e1727aa5df687a966bae7a9630577a7bf70e7a763c797a749aa37a6ea8fe7a64009a7a5ba9167a5b11cd7a5a46cf7a4ab9437a44f9d47a32edcd7a06445f79fb3f7f79bec59479b5854179ac062f79a76ea5796bb047796b5189795feca5795e61f3795529da793d83147933285d
  | 7, 24 => 0x81d6ae3081c6657581bb8ba181825f66816956f58164f10281622191815f4402815beeea813d2e4b813018ec812dec58812331028109cbe880f46b1380efce0080ebb05c80e52f6a80e4bf0f80cd8a2c80af5e0280abe736808f616c807c9240807052548055a41480398c3e8038fc6f8023dba780204d57801d1b23800ccebc7fdd96647fbdea9d7fa8fd517f9f9d7f7f9569a17f9519147f93467f7f8d99237f6e18cf7f4730c67f4121eb7f3c4c957ee600eb7edde67a7ec0aad07eacafca7ea3bb1d7e94138d7e8c75977e7ebdc07e7cce9b7e67243d7e52f4527e4fda457e4c8ed67e48abfc7e0beb227e09396d7dda7de67dd2df8f7dcd58077db10e84
  | 7, 25 => 0x86b1491286a4d135869880038687f856867dbc3c866b62308648f02086417c038638d9318610d30985e665ff85a04645859155c685870d83857303b68571f28b855c6d1f8559abe385579be1853a19b784fd8c9084f9c3cf84f4d71e84d9950b84c6533d84b7625d84ac66f3849e9572846a603984611267845a0e748430def4842f56ce8415517f83ccea9c83c874e58398cbc383972e478389d7c783897561837b8d4f8370502c836cc7da8345f3558340458e832985b2832243cc831b82bd831a0a458305082282efdf0582ea281682e4bc4b82d24cfd82b391878263b93282368fd5821d863d821ccc688217d29e820cef638205adf281ec6a3e81dc12a7
  | 7, 26 => 0x8bedbfca8bed02d08bebc0588be259f08bd084208b8514f68b53b28e8b2cc84a8b220fce8b14605a8aec8d4c8ae78e0a8ad4ab548acac39e8ac87efa8abc99718ab14fd98aa325478a9372558a85e99d8a791bf88a671c4f8a667fba8a5295ac8a417df38a3f44ac8a37f9168a3065db8a1d8ead89dfd4e089d40a1c89b07a6789a728bf89a2056e8978efbf89777d75895750f28942c47b89343b48892c222c891c1a3a88f5682288ea664e88e2f2c488e0ac8388d10d4b88cdc9a788c8dce588c08ca487e244a387df00ff87d5f15a87c996e887c508f987b7b87f87a9aa9987a7472b875fc919875127f5874379bb873994de86fe852c86fb853586b94aec
  | 7, 27 => 0x90f76aeb90f6870090e7bf6b90bc16a8909a84139071a5c090663ca69063d43f9062db1c902e381c9025cadb901aa3f390193458900659ac8fc603c48fbc29728f7a27568f62b4668f628bc28f32e3c08f2997a58eefa3228ed9a49f8ed3e7068ecc9eef8ea25fb88e9e16218e992a918e721bd68e71fae18e30ab1c8e2f63058e2d62358e24cd998e20d2f38e1d04ed8e19f1088e0fcd518dee83c18de359608ddaf89f8dda5dc18dd56bdd8dd148178dc34f628da2f39b8d9392868d8ba4428d81f2d28d6dad078d5e10328d3e76688d379d538d2cf4738d27605e8d076a6f8cec0a138cd08a3c8cc508f88cb82a408c8889d48c7a63fd8c6f6c318bf330f3
  | 7, 28 => 0x97888bc99776f59f975dc2079754eb5c974c1dee96f2071796acccd796a768b0969cf31b967abd9b96719eef966e41fa9637b59f962c5b1c95cf917b95b6b968959956bd958b0720957b18d7956438c8953be8229537aec6952fa5a295040fff9500bef794e5db0794dd437694cd8dc494ad503f9495c2ac947ea7da947879d694780d45946b4f6d9432fae1943126739408ab0793ebec3393d4103993d306ba93cb598f93af32b9937ef193937cf74c936f226c936b7a789341011993255caa9314ca9e9303fa5d92a2314f9239af8f9236ad0f92003e2391ef3db891ca301b91bc404391ae6ec2919119e3918d5f4191761923915acae4910dbbf890f8532e
  | 7, 29 => 0x9d67a7fa9d4edb0b9d4778f99d27661b9d07cada9cbd2c6f9cab334d9ca101779c9633059c8a34bd9c617e959c60b9049c49803b9c411eab9c389d559c33e5449c2425ce9bdd42a39bc9710c9bc825a59bb3ff609bacf4949ba788a39b7ac9979b659ba49b5834a59b3392a69afc0a9d9af9dc8e9af99fd19af563099aef50439aeea6629ae5452d9ac546a69ac12db99a91d00e9a90f8a99a842f789a7bf3799a6c05aa9a5036859a272ff89a002f5e99fb81be99da184299bf326d99bd768d9977cb2d99690c27995fc57a9956250099223b6199218ad5991164e098ed2bfe98db935d98c5a73d98830917985688d4985446649828a64c9808778597ee12d9
  | 7, 30 => 0xa2d4b77aa2bea113a2aef4a3a286b0cba26e8969a26cabc7a262e884a25e9ec1a241f446a2276adda1fb6a61a1f4bb9fa1eef376a1adbec0a175bc17a1644f72a157b386a15572d8a14b2eefa1449b5fa13ee9d4a1015e81a0ed5da7a0e6b619a0d78a73a0c38ea9a0be3159a0b16f6ea0b081e5a09bd170a086cbdba07952f2a06b43c0a04d0634a046de26a013d3ad9feeb7379fbd96909f9d30029f7c1d349f694e569f44b9cb9f4354c59f038ee49f011f099eec84939eebf2d69eeaf6fc9eda14169ed3849c9ec9392a9eb3fc179eaeee7c9e920de59e6748aa9e50c8d39e27db919e1b3fa59dd9662c9da1f4c69d9b16929d810d339d6bb1279d69d14c
  | 7, 31 => 0xa8c17e35a8b963dea8b72f4ba8ad95aca8a4bacfa87ceec0a86ff8cca85a59c6a8436bf6a83946d5a837bbeea824468da81a8044a7a5ac71a79ea6f1a7805658a73e437da73685c5a6f8d173a6e11e2ba6c6a2eaa6b358d3a69c991ea696b92ba68f5a10a661bc90a6421907a5f9559ca5f4b37fa5eb6cada5dc22d1a5cd85d2a5ca59a7a5b4cf1ba5a75ec2a59b5f71a5952451a56d2cf2a51ed0b3a50f351ba4fbd990a4f9639ea4de095ca4cc6f53a4c5b930a4c54d0fa4ad7d65a4a0d22aa492e4c8a4915bd7a489b682a44216cba4354c1ca3a60ee8a3a0b7b3a37197e3a352e62fa33f149ba33dbd12a31d8acda303a0a4a2f9e8b0a2f77c48a2ddd855
  | 7, 32 => 0xae2cb7f8ae2461daae063c67adec3f70ade18f30add76a1dadcc8e26ada57f4cad8ff77aad8a3464ad81c19ead7b1d10ad6e078dad5c0c66ad43b60aad3afae4ad147067aced7313acd483c0acc5b278acb00dbeacaa6d11ac889ce4ac836450ac785f70ac30828dabb4e7bfabb419ababaa2218aba1e735ab9a84e0ab981436ab6df7fbab516f38ab082809aabbf705aaba6789aa8536c7aa7a1a40aa5f8795aa574cb2aa51a694aa2accd8aa21cd19aa112d73aa0e96fdaa0770f8a9e1ed8fa9c0f86ca9a403eea9a2b29fa99fe868a991a617a98b6328a9819977a9778667a976f097a97687c9a96fa1e9a95e4ddaa9205724a91835c2a8fe90afa8f3902d
  | 7, 33 => 0xb29d0a1cb29786ebb28be1b7b280641ab27d0642b279c0e8b25afb16b254b672b2481a9db1f7ee56b179642eb175fed8b15b066bb1412985b13dcac1b137981ab1355a57b1326bbfb1118df3b10a2186b10672d1b1006fe4b0fe2d2eb0f8ee3ab0e3f0f6b0d494cdb0cb7730b0b5e838b0817133b07df96eb04d41ecb03a1047b02c0622b0075598afed3708afec819fafdfb565afd02a53afbfd831afb4d351afb39494afae53b7af6b4db5af5ec6c2af449938af4117cdaf36d6b0af1f7c2daf176879af044350aee4a2e2aed19405aea8c256ae97e38cae8cf3d1ae859567ae858fd0ae7f739dae7dd036ae646f3eae590ff6ae4e30c3ae398af7ae2eae37
  | 7, 34 => 0xb785aa79b75d6e1fb73fc992b72f4151b72b2878b71bb563b708d8bbb704c0efb6f4e0dab6c7e5d3b6b71047b69d800cb6990f0cb6879fd6b6765dbbb66e272ab615ebb4b615747db60eb3f9b60329f5b5e9d092b5e449b9b5c20f2fb5bd657fb58cfb0db5674807b545d6fcb5432e8bb5238ca7b50dd77cb5019261b4db8e26b4b8cefab4a6494ab4869dbeb47a3ea2b46faa32b46de67db453eb86b452b54fb441637eb40df883b3fd94b4b3f447a0b3f314e3b3ebb524b3e01a0ab3d67c3ab3d03791b3907f3db383e35fb37474f3b372dc56b36cedf1b3646f10b355b9beb332866eb305fd52b30586cab2f08682b2ed7245b2cdf65eb2c5d146b29eb14d
  | 7, 35 => 0xbd9b436fbd88adb4bd7e9ccbbd7b8d4ebd459eebbd3c9e37bd32a556bd317d16bd20f667bd204538bd1e5e67bd03098ebd00778ebcc36ddfbcb9a7a7bcb79536bcaf9a73bc79d7d8bc773a7fbc5dcfd1bc4d56a6bc4c0ae9bc36e497bc1d0253bba8179dbb956920bb7fd2ffbb68e946bb664befbb5dfbd9bb59da17bb3e5379bb2f9153bb0a0b64baf23eecbaab56a6baa4282aba9c6a48ba970f50ba7240b3ba62c775ba5f6494ba4228eaba392a8eba1e4ec3b9fd5139b9eb35ceb9c3c907b9987634b9941074b9525f95b951cfc5b933891ab90b9c7bb8f9d960b8cec011b8aab136b8a3bbe8b887f59cb86385f0b84ddbb1b81d6636b80784bbb79f10df
  | 7, 36 => 0xc156c490c11dd1d3c113f61ac1065a4fc1017769c0d618e3c0bc5c74c08c12efc08212ccc07d514fc06c2373c0581890c0425fbec03f7d6fc0264a3cc0223288c020138cbfffdf2ebfe1ff0ebfda10fcbfd33750bfcd712fbfc7ce36bfbec5a1bfad5798bfad4efebfa17e47bf9c23b7bf98fe51bf94d70fbf85586bbf72893fbf6ec26cbf6527b0bf648fc2bf381b23bf20820abf1dbb02bf1baf7dbf131222bf130ca4befe5a53bef7c53bbeb2cb8cbea4e957be82f957be6f36dcbe6adfbbbe4da411be3b43debe2039e3be19f53fbe03b10abdf2b4a1bded7565bdebe7f4bddec16ebddc8720bdd3dd79bdc67ef5bdb87d12bdb6a1cfbdaf7e02bdac6105
  | 7, 37 => 0xc5f50377c5cbd7f6c5a263c7c59ef742c591d2e8c55f1c1dc555401bc553ccb0c5423938c533bb28c510325ac4fae84dc4ce771bc4b1f886c4b1ad5fc499b003c4933871c48d681ac468935fc43c218fc42b8eb3c41833cbc40c42dbc3fb6fddc3ca1e7fc3c7f60ec3a941b9c3a25df2c3948c71c386370bc38613b4c380591bc3738ba8c36d26ebc325bb3ec32243ddc31e8d49c3184983c30741c5c2e0f430c2cddd1ac2c6ebddc2b13c75c29fb517c27959a1c23f85e9c23b9c88c23a02dac23568d1c216e4f1c2020a20c1fa932bc1ef6085c1e80cefc1daa423c1d8ae57c1d656b3c1d3f2c6c1a28ab2c19dca23c19a12aac18a17f2c189c5efc16842ef
  | 7, 38 => 0xcd0cb243ccffe45cccd8c3b0ccd07404cccb6d57cccb62dccc8bf9f6cc5151bccc25657fcc1de430cc1a2677cbb59a9ecb708f95cb588b0bcaffe94bcae92406cae5c0d7cab38a4bcaae3f03ca96d748ca327a21ca30cfb7ca22bf49ca05abbaca0143c4c9e4618dc9dd8509c9c51934c9bf5ae3c9b086a7c9a96600c9a3f818c99104f0c9639d1dc95d134ec9337a19c91faa53c8e92d29c8e63534c8ca1f56c8bc69d8c8b13ea4c84aa019c838f1fdc824e033c802d4ffc7fa4aebc7f6392cc7f41e3cc7ebe359c78fadd4c76d998dc75a6367c7341848c704c86bc6dfa679c6b01ad2c6adaf7ec67fb2fdc661a915c6520049c61d4399c60b1756c60ac32a
  | 7, 39 => 0xd1e9c9a9d1c29b77d1c03051d1a48ccdd16f0992d149cd7bd13d5026d1182d6ad1077805d0fa9755d0e0dcc6d0bfc369d0a62cefd0a293bed09c6959d099da89d061480ad020785ed01f14b7d01bae82d00e9fc9d00c9537cfea750ccfcd92e7cfca6067cfc0166dcf8a8d56cf7993a0cf675d50cf65eff8cf5c7e97cf5a2043cf45984dcf3aad8ccf34bbe7cefec192cef99e12ceea7d73ced34781cecf33aacec70266ceb4e779ce87d5c2ce767b42ce5a88e6ce524347ce4681b6ce263894ce115032ce0882bccdf6b2abcde2bb95cdb44c59cd9fe2f0cd9bec3fcd9a1d0fcd7d9df6cd7649afcd57a393cd42ea5ecd421f9bcd3b326acd2b336ccd1b29c3
  | 7, 40 => 0xd7b37907d79f3fbdd78a9e9bd77a7504d75ca3cdd74f2045d742d921d7363435d720dfb2d716012ed7156bded70ea6e5d6e6666cd6e1f73fd683bea4d677c52bd6720974d66a15b7d65d092cd65c5784d63f47ddd63a557ad628347ad6030903d5ea2eccd5cf2eadd5a84b09d5a602d7d5727515d55ae72cd550f0b9d54a444bd548cb4dd54319d2d540cbd5d5234aaad506127cd4e9cbb8d4d69ea7d4a586a8d47740b1d4650acad421f74fd3fe30cad3f7631cd3f2ed67d3c7c260d39cb989d372a609d3511374d341ae3ed33b514ad339cce6d32da1d6d2b8234ed2936af0d2808665d26bd728d2521288d245a1e4d243c656d20678f1d1f9f15cd1f83390
  | 7, 41 => 0xde024bd9dd9b3674dd903fc7dd8804e4dd69cb9add67cdf7dd65eeeedd50aeffdd4b8be9dcf1890adcee4bdcdcccb1cadcc916a8dcbc75dddca201d4dc9f3e40dc56f858dc5526cedc32dc15dbddb631dbb4d08adbae8be6db83ed79db8242d1db6e62eddb3e9e26db0a87f7dafdf39cdaea921fdae05f2cdada47b8dac8c114dac2cf6fdab4dbdfdab2f770da97a035da7f4d02da5095eada2989a5d9f60420d9dd4635d9daa9d4d9c74d92d9b988a6d9b5f808d987838dd97a2677d96cf356d9456344d9425fe1d929ffc7d8ff9db6d8f337a7d8a641d5d89d2765d8900f51d867da5ed860223fd8477998d82fcbb4d8263f99d7df6544d7d18a5cd7d0c718
  | 7, 42 => 0xe3b1e176e3826ae0e381e2c4e36dc0cee36ce27ce36190b9e3380dcae329f155e32017c6e2ea4b0fe2df0be9e2df07fde2ca61dde2aba539e29c05e7e27fb8fce2678ee2e23aa0dfe22247f9e2214bcee214ebd4e1ed7347e1c89bbee1b64802e1b3193be1946d7ae180469fe1550d5ee138f23ce125e247e111192be0f0f0abe0d044f2e0c8dd77e06bb316e05fbebee04f5267e044ac95e03eb50ae02f8d32e028eb1ce02165b9dfd0332fdfcc240adfc01dc7dfbc0b06dfb6e8fddfb3c1bcdf905fb5df76679ddf68896ddf616755df613abfdf4ec898df4380a6df231c2ddeb4661ddeb3a1aade846b86de7b1207de45c532de3405a2de217e78de10f30a
  | 7, 43 => 0xe91caa02e91a9ffde911e123e8edbe6de879ae0ce85444d9e83e6572e82e8dcee825a28ae81ceef4e81659b9e80b9ab5e7e9872ce7a34a23e795200de7912b4de78dca5ce7813ccbe777a3fee74f5d40e74e5ae4e732f800e70d4b1be6eb6034e6e65891e6cded60e6ccec62e67acbdbe675b20de64136b3e619c6efe6066ee3e5f2a65de5ecc1bee5d8aaffe5ccb77de5c2b098e5c1c768e5be4e73e5bc99e9e5b6d214e59fe8a1e5950109e5936b51e58f0f64e55950e6e52aa431e51cd5dfe519c14be50944dfe4f90b58e4d0fc4be4c40e73e4b94f4ce46f690ce46788c6e46323f1e45aecdae40f4115e40e9fd6e3f6841fe3f63fbce3dac3c7e3c3267d
  | 7, 44 => 0xf02e2877f015f3cdefeee539ef9b0f98ef8f54acef642cb2ef6409f4ef605589ef40da0aef2cba64ef1fc752eef96432eec62152eeb34ba8eea44ab6eea42f84ee9c0eacee7e73f2ee7d92f9ee337455ee203ef3ee1ac1adede01e42edbd6fbaed9d5261ed9b192eed7b86cfed62298eed4f06f5ed2f9be3ed078f35ece679b0ecd85c9bec9583bfec907bc7ec8287f7ec7950e4ec5713deec52b7deec1fe157ec162882ec066844ebe36a12ebdb6968ebcf084feb8f6beceb7e93e3eb74b190eb5a525ceb4c8d9ceb347997eafc307eeaf586e5ea9c501aea7c94b3ea207983e9fafa9be9ce2bbfe9a6cc65e9929364e991d73ae96580aae9607541e95c5f75
  | 7, 45 => 0xf5d854d3f5c27f09f5c03968f5a1dc9ef593c49df56c54baf56676caf5571607f52f75e0f52c270df504aaf8f4f36478f4d74ed4f4d6917df4cca5f4f484ea1cf47cca0ef479382cf45e3434f4509119f4029b82f4008ea7f3a026fff38d714bf37035a1f3397c65f31399b1f3046400f303ef82f2efbaf3f2edee7af2e1528ef2d289e8f2d272a2f2cba1c7f2b80ca5f29fc185f26b215df268d355f261297bf23c729ef2287d6df202129ef1f42682f1d1d56ef19adaf3f1903213f15875e0f150f215f1500ea0f14cf16ef14aad71f1336189f117938af1069fb9f0fba43af09d0cbff098e93bf09805a4f0804683f064aa61f0537673f050fd6af033c1c0
  | 7, 46 => 0xfafbcd0afaf4fb0dfae4f45dfae443dcfacff042fac54c75fac398bffab47c1ffa9fd5b1fa9095edfa721f36fa43d3a9fa2222b2fa0afde2f9fe6879f9e42316f9e0007af9b92e39f9ac9b26f9a868b9f9926147f98f600af98e2d96f962912ef95bf1c4f938bc7ef909e259f8fbfcb4f8ad9a4ff8a6df37f8a22f41f8950ba9f88619c9f85d0a8ff8533437f847c6c4f8164584f80c09cef7a9d6f4f778083ef76ac02ef75ced3df74f3ac6f71f1fd6f70ad3ebf6ec48bdf6e80685f6e2c053f6cd89ecf6ac083ef6a9db65f6a352b5f6a1b08af6a16fa6f6a04243f6997a93f68958aef67439aff624a5f8f61f7de3f61b85c1f611ac62f5f3e0e4f5e83724
  | 7, 47 => 0xffec4cbaffeb7995ffe4d3e8ffdc531bffce0b9dffcbdee8ffb6dea0ff9fc23eff9718dbff8209eeff6854f6ff4882cdff3359b0ff2e3a87ff290421ff0ebcf0ff05bd46fee7e002fed251fbfebea222fea33325fe9e0f6ffe97b16ffe7c0202fe6f6616fe5d136bfe5065d0fe340867fe1ae844fe167909fdef3d03fda6a292fd9ce7b5fd6fb3a5fd6b3e49fd633253fd477a98fcf9a809fccbde86fca70c0cfc9fdf3afc8707b7fc693050fc674350fc5aa4fafc5598e9fc2e3b2ffc16ed66fbda5bd9fbda333ffbd6d0cbfbbe099cfbb2b308fba6f53cfb9d94fafb61be5cfb480f10fb313ba6fb2a9afdfb25c2e8fb05c802fafe6241
  | 8, 0 => 0xae73bb40aca57660ac818af0ab3dc890a8ed0ec0a6f2ba00a6d03160a1d3f570a1c270d09ea54f009b3b5a209a61727097fbce309787fa40969b65c0840f8b608320c6d0830298b082676e2081d600007b23aed079f8f70079d7a95077bd6300755f7b7072ee8fc06f8c65406f28f8006ec302b06bedc3f0697c5c5067d0ac20640a8a8063ebff806340a88062d427b05ad804e053731230536905c0495e24a0462e5cb0459a41b04580ced0438303703b0233a03af7e69038bcbba034096e102fe4b1902f017b00264e3e6023f935702141e1801d380ce01cc040501b61bb501a7337401a2052700d09b2200b8ef42009f20200088e64b00679f2c0002fecb
  | 8, 1 => 0x15680073155b10e11553002b151e2b7914e6ddd814c525ac1481699e142a47b9141c6c3c13d253a113aec90f1370d2a5136638d7135f2c21133b99c4133a298f1324ade412e1a7e2129a63bd127e7ae21225d94d1201838e11ef8f1411ae4df011a5bb9a118b5b1a117af57b11767d64113fd63d110dbdc7109a83cc1091c72b106eda5d105b2117100666ba0febee640fafedc10fa6dcba0fa6aace0f8085f10f5defdc0f1884d50f0be6710e0ac7bf0dda92540dcda6df0dcb75420d9a40730d7258c50d629c640d55534a0d4ee3850cbc791b0c8e22330c4275ce0c3765b00c359c1e0c3382bf0c1256550c1162510bc0c7830baf37b10b7867b00b101d76
  | 8, 2 => 0x1f8370101f7407dc1f6291dd1f6186e71f3b103d1eff685c1e8356941e59ab6c1e4f268e1e1d7cf21d107a491cfee3f11cf219421cb6841e1cb327381ca598921c9184271c912d731c66f8a91c51b0931c3e87b81c3acdba1c3483d41bb4496e1b8ef7b71b6be99b1b3530a21af3bcb71ac18b061a6a8be61a47fa961a01688519ce66f419b8f13c19b039d219a6a44419a30d12195bd45d1928969518f368ca18f0afec18d0a0d318ab08f71899e6d4185bc132183a1b56180c8a9c17bdec2f17860650177cdc661769dce21758e01d16fc266416c33a1916bddd6a16974ddc165a4e08163241e316023be415dc5d6b15a422ca1599452d158874341574c9f4
  | 8, 3 => 0x29377281290cf43028f0f19a28c422be2887ce39287668392854021628000c8727e23a1127d07af527cc4ad827c83fca27c4aafa272879e22714538a26fe425126fa2e8e26b2e66226871ef8267f50db2665dc68264451e3260afbe82603421a25d71d0c25684bdf256278f2254a4cf32540d519253f2be324b8a797241faae123d7dfa923c82ede23bcefe123b5d79c23432e7e232f1baf232dff0a22ce8efe22b8c15222a76b3b21f77c7221d502e821b5e2f821ad83dc219c89f921904f6c216e8b1b213668e820e72c4520bea25f20ac3f0120969f65207963bb206e3b0b204a02df2022ccf02011c0ce1ff97a8d1fc78f7e1fc63bf11fc202921f8e2474
  | 8, 4 => 0x34f4e60034ec421c3499506d347535df343ba28233c6d88a33b99e7d33b987f833704d99335d0d0131e5fcb031c869a131bcba6e31605eab313f270630e4c21b30998aa9309285f8305bde053027ad362ffc96b82fadbe692f9940a12f3c13a62f15f25f2ec04e8f2ebff71b2ebedca52ea988cf2e9808942e946ed32e6c38ea2e40646f2e213d662e0c525c2df4c9172defb7be2daa357a2d6f2b412d10b8ac2ce011202cd037e52c9349602c5f5ba42c5c8f612c3362922c08120e2be0aecb2bcf33292b9fd4562b787ef62b6b5e552b48aedd2b32fe422aa6e4902a6dc1992a1d8b2929f2277d29c9ca8d298024ef29692a9029625f922956aa6c294aa70a
  | 8, 5 => 0x3ee243b93eda10bf3eb485a13e4693043e3c8d8e3e2c57a23e0166703df874043db63b843d57dec33d465ccf3d35c7273d0d42c93d089e833cd311d83ccd3a8e3cb075153c93ff033c51cf7d3c5159973c312aff3c130ee03c11454e3c06697e3b8ae0e13b1ff75e3afc530f3a79fe5e3a2347b239f1c40939d8451839c56f69394df9c63948e0153914e5b63900804238c7938b38c160e438bbcecd387aa06f38719ff4386e24a83851a43538490b5e3826c65737edd7e837939dfd3791bb1b37748af73759b0fc371c1c5836fccded36d33a7e36bd351a368be4ac3684346236736ef5366c144b3638929a35eafd8c35959c18357cd31e357c3257351a9cf7
  | 8, 6 => 0x46d809e94671197f4658b96545f7ff9045d76cdb45ab408b45aa940445a2820c4598a2264594a32e457f62fb450e1ee2450ac7a744f9d4a944e81a6e44e232a544a2f93e448dd021448cd25844536ba2442b6de144224d0e43942626438bd949433a649d433a06ab42fce28642fb2f6d42fad6dc42c0bdb142a61a3942a12eb3428ae1754278fbf2425c81fe4259bd86424d3e3e4201827d41f0f98241e372b541cbf1b441c6a3c541b03c5941a5fa4f4189f7204168cb83413c9dd041330a3040cb239440c3b25640ac12b4407a55a4406746364057b245402a66b33ff0e56e3fc13f943f807b8f3f660e0f3f54d3ec3f3db45e3f3200143f18ebac3eef5bb5
  | 8, 7 => 0x50aad10950a16b14508d943e5087e831502dd0b44fc9120b4fb96fe44f845e804f7483ad4f6f39334ee501a04eb0cc674e9ca1cd4e97b6024e77a1d64e774b224e16d4b14dfecbb04dee9c0c4dd2ae5f4dcca4f04d71863d4d6076734d57216a4d0a8d594ccdc2724c6cefb04c5a8a8d4b9aceed4b8419324b5038164b4695994ad7bf4b4ab6be824aa6ff344a7fd9964a7f689d4a770fa249a967774982b8c3498044164976e3c84962fa15493473eb491642ce49121e0c490ff7cc48f6a41748dd4584485bf8fa48194bbd47f77ab247f31c6447f1890d47df6d1f47cba84b479b4b6a47997a83477f4f88476e91e34767e1c24729728b471dc70046e61f9d
  | 8, 8 => 0x5b55b6fa5b5428265b30c4b95b054fa65af355645ae0f0415aaa406d5a5c197159f9345959f65d6659d896f559b83dea59879bba5924a2e059043ee958cd70345899041158881bd9585c43f0583dc6325811ecd35806a9ca57e95fc957d9d19157c51660576717ae56bdd7fa56bc97815665d2d3565fd3e155e6a51855e0e26b55aa53d7559d9d1155733f2954976a0b547e6544543f5a0f54394bdb542aa3cd53e96ae553e0f7f253dcd4d753c016565395007f53295ef2531435d55300cdad52eeb15852abad1452a4c00e52a07ea15259597b523db5535230208e521aa4e35200f17d51892d0c517c0ae3513095945126c97850e50b9650c9b75650bd2659
  | 8, 9 => 0x65f8f518659dd5c26571454865603ef26541b366649b5a71649a7c876497d9cc6436cc18642402c563ef2c8b63a256b2639547ad6394bd5262dcf51e62ce076c62915dc8628c90476289cbb76278a429627155fb62642fbc624f608a622168ff621b66336218ef7661a91038619556ec61525b1d613212c861056fd06074954e6069a751604b10675fd71efb5fc519065f44d3005f32ef645f13f9f25f10cacd5edc7b955e79670f5e5dcebc5e577de65e0eebbf5e0357bb5df59ee75de771575de681085dc6304a5da6afb85d7acd1a5d565aa75d451d8d5d2c36325cd8eb5b5cc965bc5cbc53255c9aab1a5c3b04d45bfcd5895bf4daf05bc48fba5b8e50d8
  | 8, 10 => 0x6d6e4f056d6569566d4d31cf6d4483516d3605526c9560f66c8c1e456c75cd386c6dd70b6c5cf4256c58b0db6c09f0f46bfb5a8e6bf6cb7e6bd082dc6bb29be66bac88196baabba06b9e1fb46b7fdeab6b4f2fea6b4466116b42b8d96b38eebe6b1df6a16b0c749e6b0702946b05fd2d6af65a586aec79e76aad6e616a84d5256a4266946a178cde6a10bdee69abbfd569933ef5698f809f6973324f696cfc64696bfbfe691753d768fd18e968eabe5968e27f256895c45c6862273b682e38ef6826e3706812bc09676f472d6738c55566eadf3166ea402a66e8704566d7ba0f66b910f066a6e74766a6208c668b237f668168ec666aef996666a1096636be6e
  | 8, 11 => 0x77a4ad28779d2f97777c05be77653a5f775adc957749a729773261ad76cb3bfa76b6bb7a76783edb763b4cb67608f93a75fbd2be753f76a47520245a7512660f74e9360474e0f48b74b17eb5747e274d747092ad746f7e7d7463c2627421c6fe740a5b5673bafa4273b6c09773678279731e3f8072e6d0ae72c6d69b727898ab726c26147247247871f442c471f1356c71eb9c4a71e316c271d1f3dd71cf991b71a3d26e71649e8c714da8e1713d75a77117c37c70d5c63e70c3a41470ad6ece708896f5708347ff6fb2164d6fab45706f6137856f3fba506f2d95066ed852e76eb8e9886eb318436e60fd476e3bcd366da979bb6da76bba6d942d026d7ae677
  | 8, 12 => 0x7fcf46657fb1dc527facfbc07f5ea3107f3cd2a27f33d4827f1c8de77ec0aad07e8202f17e784afd7e5e1a847e477db27e1321787dda74e07dd37d647dce07847dab3e7f7d83de6d7d33de737ce8d3187ca5d7047c9fb36f7c88e2e17c4219467c112b667be01a067bc2f1937bbc6b067bace4d67baa48dc7b9cd9617b95da117b5ac6f17b3b15157b34f57f7afc607d7ac31c187aa7d06b7a9a629c7a7e56427a7d31327a7857107a32edcd7a25bdaf7a06445f79fb3f7f79db3cb479c8023d798d684879456d1b793ea3457922e77f78dfc1d3789df2927875b9b0786a5fa5785d7799783ed714783d1cad7833460c7815d67d77bd8a8a77b7766c77af2946
  | 8, 13 => 0x88ba222c8874ad4188742742886db65c885e53e08826568f87e9b46087dfceda87cec44287c508f98777a5bf877216f9876f87a98740567c86975f7a863b7d11862c4713861f698a85ef9b2385e665ff85d00cdd85b5fe1385a046458553510a854ae3408547efcd85294c618521dfff84f432d684bf035b84aea70584ad407f84a500a0849e9572846c04d78456359f842fbcb2842c061a83f34c268398cbc3836f9bb883585d198340458e83326c6982ea281682cf7ab78280693e823de9e6820bc9be81feab5481e41ffc81622191815beeea81478ce38119c1be80efce0080cd8a2c80a896298075e2668074a0ce8070525480580983804ad1a080426dff
  | 8, 14 => 0x94ba2b8b94662135945fd2a19432fae1937a988a92f26a8b9237cba59207ec7791f4ad5b91e78af391cd7ff191c1a3dc91ae6ec291ad4cf191135f8a90f6e87c90f6870090ea588b908be86d9063d43f9000bcbb8fbdb50a8f3e0f248efdbda28efdaf408ef8460f8ed9a49f8ec9ca828ebf090a8e71fae18e53a9528e5297e38ddaf89f8dcbe8ee8dade4aa8da2f39b8d9f3cd38d27605e8c7931838c40eab28c2c44368c1967b38bd084208baae22f8baa686f8b99ca218b999d1e8b948ef68b3eae4b8b2e97008b1624028b0c6de98b02e5ac8ae2a6738ac87efa8ac1e80a8a85e99d8a6b1b168a667fba8a3ed6548a334a8a8a22325b8957eef688dcf3d2
  | 8, 15 => 0xa0abd8b6a09f0737a07f6a58a039a0dda019d9e09feeb7379fca57c29fb1a46f9f08ac129edd59419ec7c90e9e9ac6b69e96a96b9e807e139e7b122e9df00ea39dead8ec9de1783d9dbe89b49da1f4c69d9ebedb9d92bebe9cdc78079cd1c0409ca0bea69c24836b9bf05d9b9be3c1af9be23c5a9b22456e9ad1de1a9a6a51029a5b24e69a465f289a3b18819a1d79889a11e88099c9ef3599bc95ce99690c27993b55c49935b427991faec398f180ca98ce8df4980cedb79809e21f97b3f93c97888bc997823faa9743f3f3971f230997146e8596a428499680bfcd95febf9e95d8b57895d48ed295aee668958e27ff955603e2951dc52e95028f0694dd4376
  | 8, 16 => 0xaade99a3aad809adaabbf705aa9a885daa611753aa40e17aaa0770f8a9fbf42ca9d4ec07a9b017b9a986e509a94cbe08a9187f5ca911288da8f215aaa8f0b6b6a8c32da7a8c17e35a81a8044a818c5dda7b66f64a7a77b27a79933baa75e147ca75c05d8a6ef72ada6ef3715a6de0a8ca6b05685a69474b9a69264aaa67e4b98a5e11150a5ca59a7a5bdd3e4a59cde46a592266ca536c01ea51c28caa50b2a7ba5041e50a4f94e22a4e69a83a4c5b930a4bc9dbba47f9452a44e90faa4354c1ca40fc583a3da2136a38c99e0a3674c38a2f2fe7aa2da584fa2a9554ca2813423a26cabc7a2399747a1ca04dba19479bda161e560a151461ea0be3159a0b081e5
  | 8, 17 => 0xb5e5e840b583e091b56d423bb5647040b51bf83eb4cc678bb47eca3eb47ad9eeb3e76d06b3e2f7ccb3a98756b3a28e7eb385e789b3462f17b3311d88b32e06b0b32c30ffb32a467bb30dacadb2bf8df0b264c8b9b23dbabbb1dcc42bb179642eb160be03b1549cf6b0f45630b0bdc282b0b5f44fb08cac6eb0506b23b04d41ecb000fe5eaff76a8eafea2aeaafc56f86afc35fa4afb99b13afb92e9caf4bd447af064ccbaea8c256ae83be7fae6e9419ae6e6326ae52693eae36859bae2016dbada90f42ad9de8ddad7f3e5bad79806ead771e5cad4e2ec2acc446ebac766ba3abadb375ab896928ab866158ab7818abab76a1c9ab032519ab01e554aafab23c
  | 8, 18 => 0xc13c28fbc118a86fc0d291acc0d07bbfc0bc5c74c0767496c0581890c050604fbfc9043fbfc6a140bf74a209bf67fc7cbf4b0a33bf30a206bf1f469abf1dbb02bf131222bede7e32bed6d0d7be9ab23abe6b89babe5f4f32be44fd28be2a0786be270861be1400ffbdfe1b49bdd3dd79bdb6a1cfbda7921ebd3671dfbceed18bbcdf1a34bcd8cef2bc48a66fbc16261bbbd8fd5cbbc30ee2bb6926e2bb62cb71bb275565bafcd157bae3bd71bacb8b98bac3b7d0baa03fdbba72ff12ba63bd13ba1a81dcb9f9b62fb9082ec1b8faaaa9b8dc424ab89c897bb884093cb80aaaf4b7fe2c5db7ee72f3b7d5b8d2b6a3d870b69d800cb6748299b615747db5fb12ba
  | 8, 19 => 0xcacf0c23cab65837ca68e9cbca64e45fca515fa2ca464b2fca22bf49c9fce1fbc9dd8509c9ada6efc9a1d8bcc95d134ec94b24a8c9132b93c8fbb0acc8aa3724c88f1018c88afd94c866e27ac84f841ac7fc9c00c7ce2dc4c7bb1180c7a1cec6c77faef7c75a1080c7596ef3c744ae60c6b8c54ec6b07c4ec6adaf7ec68ae4dfc6738c88c63ad008c633e951c60a83f9c5d010efc5619111c53c11cec522e571c4fae84dc4f94da9c4bfe976c4b59df1c48db83ac4789cdcc4487dfac441ca65c423fdbbc3f3a7efc3a8823fc3a25df2c3948c71c374086dc3738ba8c33eb8fbc2b46190c21fc73bc1ff08d2c1f92e28c1f3b1d3c1d3af03c1b3713dc18254a1
  | 8, 20 => 0xd5bd9edbd5788776d55ae72cd5312454d50b5b2bd4f3b7fcd4b1a816d4a61d91d4386f17d43799a7d3ed91dfd3e1292ed3d138fbd3b0228ad3670d93d333226fd32fe24ed31c2728d2b856f1d2b24dc2d2960bd9d29285f6d26a7275d2624941d20efac0d1f9f15cd1c7619dd1accaf6d166a199d15724d4d155d137d0f623e0d0dd81f2d0c376f0d0a62cefd07ab067d039d6f1d01bdecccfd176d8cfc00ff9cfa00f99cf81bb77cf5997f8cf1ca107cf019f30cee49b55ce8a13d3ce8821c6cde983aacdcd9971cd416eb1cccb62dccccad74eccb940b2ccb82137cc5331d2cc032ac0cba323f1cb657fe8cb618d34cb4bade5cb456df5cb091a33caecedb4
  | 8, 21 => 0xddfc2243ddf76ac5ddba4ae3dda306bbdd903fc7dd8804e4dd84b872dd5ebe0fdce0cfebdcd5d420dca9067fdc9f585ddc79141ddc4da621dc344077dbf474a5dbf14eb3dbbcb51adb6e0992db567218db247441dad83359daa9da22da776086da514801da4dfb6cda2989a5d9e7f2e8d9d79d5cd9cddf25d9c91a02d9973b54d978ee12d9735368d96f66e0d906ad7ed8a14b62d87e7f7fd87bda66d86a1bc3d860223fd8283e70d819fe37d8043741d7e8f97ed7db514ad7d9dc6cd7d18a5cd787700bd762f5c0d75f1683d7363435d72badebd70ad9f0d66c9d4ad65d2d27d65d1fabd6589b09d6560a9dd645ccdad64196dcd628347ad5dfd4a7d5dcbe3d
  | 8, 22 => 0xe6e32207e6904753e685abd0e65be4f4e65b1678e6466259e5dfec0ce5bc99e9e578dcc9e5760670e5732ee5e50166f0e4dc876ae47d89cee46f690ce46323f1e43cabd1e3ff85ffe3f6aa71e39585e7e362a314e34b63b6e3380dcae310e216e2e6c1cbe2df0be9e2d82c96e2ca8c61e2c447bde2b78cdde2b74b4ee2a3e031e29c05e7e273f793e2678ee2e254801de24cbc60e236bb04e213e5e4e1ed7347e1b64802e19f4c4be16de82fe1295fa0e0a9ae3ae0a53bbee06bb316e0405ea9e03fbb9ee03f6b70e0262f33dfdc36ebdfd8c258dfc83041dfb587fedf954443df613abfdf0a183ddef5211bde8949bfde7d95bede7900c4de1a834ade05faad
  | 8, 23 => 0xf050fd6af042e7e8f0424665f033c1c0f0196312f0138211efe444b9efcda6e5efc7662def58b41def566a9aeec62152ee7ccbaaee3af862ee197f74ee03fbe9ee020b1bedfc43caed9dc1b1ed9087b2ed8f4ca4ed7b86cfed6964a5ed4f06f5ed1d5fccecd3cc46ec8287f7ec5c414aec3a2824ec06abfdebdb6968ebbbeb06eb9db969eb7e93e3eb768b55eb6a4a73eb27942aeb0bfb93eae673edea9f776eea97ee80ea9598f4ea7be90bea52d8c3ea424883e9f810e4e9d490a2e9c16110e93b2187e9311a43e8ddcfc9e85444d9e8071f8ce8010082e7f43b8be7e9872ce7b16202e71d1baae71504e9e709f652e700806ce6f9510ce6f89a5ce6e5ef06
  | 8, 24 => 0xf918fb9ff8ce4b10f89da6fef88171faf847c6c4f83e70c9f8376d7af7f0a1a8f7e65623f7c75581f6ecd2f7f6a96a58f69fa519f69b4425f66dc2cef6368a68f6131626f611ac62f60f9281f5b1ca83f57f0010f56c54baf539e004f52349e4f504aaf8f5046735f4f26090f4c3a77ef48f7245f46f63e0f45a1dd8f42bf253f424de39f418e304f3fd5a38f3e7ffedf3b92da3f39d169af37b3450f37035a1f339fe58f303ef82f2da43b6f2c31185f27161fbf268d355f26155bff24bf24cf24a356ef2287d6df1ea3c02f1d8ddadf15ca4c9f15abfb8f150f215f14aad71f11833a7f102de84f0fba43af0dc6f23f0c095ccf0956460f07a57b0f059d3ad
  | 8, 25 => 0xffa40342ff8209eeff024ea3ff00bd64fedc36b0fe8cda03fe82ca5bfe7dce7bfe167909fdc805a7fdba7e16fd88be2cfcfdca14fccfbcc9fc89b7c2fc2c68defc242765fc16ed66fc122c65fbd16cb2fbb39a88fba742b4fb557e15fabbf999fa793df5fa77d78efa0bb6a4f9dd918df9926147f98c3af8f92b6a14
  | 9, 0 => 0xfc2c68def7f0a1a8f15abfb8edfc43cae9d490a2e19f4c4bdce0cfebdad83359d3b0228ad0c376f0c3948c71c0581890be5f4f32bdb6a1cfbaa03fdbb7d5b8d2afb99b13ada90f42a9fbf42ca59cde46a09f07379cdc780798ce8df490f6e87c8ebf090a8ddaf89f861f698a7afc607d783ed71477bd8a8a74e0f48b5e79670f5bf4daf05b30c4b95aaa406d5899041157e95fc9565fd3e152a4c00e5230208e4ee501a04e9ca1cd4ab6be824962fa15438bd9493cb0751537939dfd35959c1833b99e7d2c5f5ba42b787ef62a1d8b29260afbe821ad83dc20ac3f011cf21942151e2b791225d94d11ae4df00dda92540c3765b00baf37b10697c5c5
  | 10, 0 => 0x8ddaf89f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555555555555000000000000000033333333ffffffff000000000000000033333333333333330000000000000000333333330000000000000000000000000f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ff00000000000000000000ffff0000ffff000000000000000000000000ffffffff
  | 0, 1 => 0xffffffffffffffff0000000000000000ffffffff000000000000000000000000ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f00000000000000000cccccccccccccccc0000000000000000cccccccc000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f00000000ffffffff000000000f0f0f0f000000000f0f0f0f0000000000ff00ff00ff00ff00ff00ff0000000000ff00ff0000000000ff00ff000000000000ffff0000ffff0000ffff000000000000ffff00000000ffffffff000000000000ffff000000000000ffff
  | 0, 3 => 0xcccccccccccccccccccccccc00000000cccccccc00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000555555555555555555555555000000005555555500000000555555550000000033333333333333333333333300000000333333330000000033333333
  | 0, 4 => 0xffffffff00000000ffffffff00000000ffffffff000000000000000000000000ffff0000ffff0000ffff000000000000ffff000000000000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ff00ff0000000000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f0
  | 0, 5 => 0xf0f00000f0f00000f0f00000f0f00000a0a00000a0a00000a0a00000a0a00000505000005050000050500000505000000ff000000ff00ff00ff00ff00ff000000ff000000ff000000ff000000ff00000000ffffffffffffffffffffffff00000000ffffffffffffffff0000000000000000ffffffff33333333ffffffff
  | 0, 6 => 0x5500000055000000550000005500000033330000333333333333333333330000333300003333000033330000333300000fff00000fff00000fff00000fff00000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0000ffff0000ffff00000f0f00000f0f00000fff00000fff
  | 0, 7 => 0xaaaa0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aa000000aa000000aa000000aa00000055ff000055ff000055ff000055ff00005555555555550000555555555555000055550000555555555555555555550000555500005555333377773333777700005555000055550000555500005555
  | 0, 8 => 0xff000000ff000000ff000000ff000000fafa0000fafa0000fafa0000fafa0000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f00000cccc0000cccccccccccccccccccc0000cccc0000cccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaaaaaaaaaa
  | 0, 9 => 0xffff0000ffffffff0000ffff00000000ffff0000ffff0000ffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff000000000000ffff0000ffff00000000000000000000ffff00000000ffffffff000000000000ffff000000000000ffff000000000000ff000000ff00ff00ff00ff00ff00
  | 0, 10 => 0x33003300330033333333333333333300330033003300330033003300330033000f0f0f000f0f0f000f0f0f000f0f0f000f000f000f000f00ff00ff00ff00ff000f000f000f000f000f000f000f000f0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffff00000000ffff0000ffffffffffffffffffff
  | 0, 11 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aa00aa00aa00aa00aa00aa00aa0055555500555555005555550055555500550055555555550055005555555555005500550055005555555555555555550055005500550055005500550055005500333333003333330033333300333333003300ff003300ff003300ff003300ff
  | 0, 12 => 0xff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000000000ff00ff0000000000ff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000f000f000f000f000f000f000f000f000cccccc00cccccc00cccccc00cccccc00cc00cc00cc00cccccccccccccccccc00cc00cc00cc00cc00cc00cc00cc00cc
  | 0, 13 => 0xff00ffff00ff0000ff00ffff00ff0000ff00ff55ff55ff00ff00ff55ff55ff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff0000000000000000
  | 0, 14 => 0x3030303333333330303030333333333030303030303030333333333333333330303030303030303030303030303030300ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffff0000ffff0000ff55ff00ff55ff00ff55ff00ff55ff00ff05ff00ff05ff00ff05ff00ff05ff00ff00ffffffffff00ff00ffffffffff
  | 0, 15 => 0x5050f0f05050f0f05050f0f05050f0f05050505555555550505050555555555050505050505050555555555555555550505050505050505050505050505050505000500050005000500050005000500033303330333033303330333033303330303333303033333030333330303333303030f0f03030f0f03030f0f03030f0f
  | 1, 0 => 0xa0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000a000a000a000a000a000a000a0005ff05ff05ff05ff05ff05ff05ff05ff05550555055505550555055505550555050f050f050f050f050f050f050f050f05055555050555550505555505055555
  | 1, 1 => 0xf0f00000f0f00000f0f00000f0f00000f000f000f000f00ff00ff00ff00ff000f000f000f000f000f000f000f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0ccccccccccccccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa
  | 1, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f00000000000000000f0f0f0f00000000ffffffff000000000f0f0f0f000000000f0f0f0f000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f0000ffff0000ffff0000
  | 1, 3 => 0xf0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f0fffffffff
  | 1, 4 => 0x1111111111111111555555555555555511111111111111113333333333333333111111111111111111111111111111110fff0fff0fff0fff0fff0fff0fff0fff0fff00000fff00000fff00000fff00000ff00ff00ff00ff00ff00ff00ff00ff00f0fffff0f0fffff0f0fffff0f0fffff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0
  | 1, 5 => 0x1515151515151515151515151515151513131313131313131313131313131313115511551155115511551155115511551133113311331133113311331133113311115555111155551111555511115555111133331111333311113333111133331111111155555555111111115555555511111111333333331111111133333333
  | 1, 6 => 0x3300ff003300ff003300ff003300ff00330033003300330033003300330033003030f0f03030f0f03030f0f03030f0f0303030303030303030303030303030302a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2222aaaa2222aaaa2222aaaa2222aaaa222222222222222222222222222222221f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f
  | 1, 7 => 0x3333333333330000333333333333000033333333330033003333333333003300333333333030303033333333303030303333333322222222333333332222222233333333000000003333333300000000333333003333330033333300333333003333222233332222333322223333222233330000333300003333000033330000
  | 1, 8 => 0x3333333333333333777777777777777733333333333333333f3f3f3f3f3f3f3f333333333333333333333333ffffffff3333333333333333333333333333333333333333333333333333333300000000333333333333333333330000333300003333333333333333330033003300330033333333333333330000000000000000
  | 1, 9 => 0x33333333ffffffff33333333ffffffff33333333cccccccc33333333cccccccc33333333777777773333333377777777333333333f3f3f3f333333333f3f3f3f3333333333ff33ff3333333333ff33ff333333333333ffff333333333333ffff3333333333333333ffffffffffffffff3333333333333333cccccccccccccccc
  | 1, 10 => 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33ff33ff33ff33ff33ff33ff33ff33ff33cc33cc33cc33cc33cc33cc33cc33cc337733773377337733773377337733773333ffff3333ffff3333ffff3333ffff3333cccc3333cccc3333cccc3333cccc33337777333377773333777733337777333333ff333333ff333333ff333333ff
  | 1, 11 => 0x5550555055505550555055505550555055445544554455445544554455445544550055005500550055005500550055005050f0f05050f0f05050f0f05050f0f0505050505050505050505050505050504444444444444444cccccccccccccccc444444444444444444444444444444443f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f
  | 1, 12 => 0x5555555555555555550055005500550055555555555555554444444444444444555555555555555500000000000000005555555555005500555555555500550055555555000000005555555500000000555555005555550055555500555555005555505055555050555550505555505055550000555500005555000055550000
  | 1, 13 => 0x5555555555555555aaaaaaaaaaaaaaaa5555555555555555777777777777777755555555555555555f5f5f5f5f5f5f5f555555555555555555ff55ff55ff55ff555555555555555555555555ffffffff555555555555555555555555555555555555555555555555555555550000000055555555555555555555000055550000
  | 1, 14 => 0x555555ff555555ff555555ff555555ff55555555ffffffff55555555ffffffff55555555aaaaaaaa55555555aaaaaaaa55555555777777775555555577777777555555555f5f5f5f555555555f5f5f5f5555555555ff55ff5555555555ff55ff555555555555ffff555555555555ffff5555555555555555ffffffffffffffff
  | 1, 15 => 0x55ff55ff55ff55ff55ff55ff55ff55ff55aa55aa55aa55aa55aa55aa55aa55aa55775577557755775577557755775577555f555f555f555f555f555f555f555f5555ffff5555ffff5555ffff5555ffff5555aaaa5555aaaa5555aaaa5555aaaa5555777755557777555577775555777755555f5f55555f5f55555f5f55555f5f
  | 2, 0 => 0x88880000888800008888000088880000880088008800880088008800880088008080808080808080808080808080808077777777777777777777777777777777666666666666666666666666666666665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a57575757575757575757575757575757
  | 2, 1 => 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a88cc88cc88cc88cc88cc88cc88cc88cc8888aaaa8888aaaa8888aaaa8888aaaa88888888aaaaaaaa88888888aaaaaaaa8888888888888888cccccccccccccccc888888888888888888888888888888888888888888888888000000000000000088888888000000008888888800000000
  | 2, 2 => 0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000a0a00000a0a00000a0a00000a0a00000a000a000a000a000a000a000a000a00099999999999999999999999999999999
  | 2, 3 => 0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa0000000000aa00aa00aa00aa008800880088008800aa00aa00aa00aa000000000000000000aa00aa0000000000aa00aa0000000000aa000000aa000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5
  | 2, 4 => 0xaa80aa80aa80aa80aa80aa80aa80aa80aa55aa55aa55aa55aa55aa55aa55aa55aa22aa22aa22aa22aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aa00aa00ff00ff00ff00ff00aa00aa00aa00aa00aaaaaaaaaaaaaaaa
  | 2, 5 => 0xaaa0aaa0aaa0aaa0aa00aa00aa00aa00aaa0aaa0aa00aa00aaa0aaa0aa00aa00aaa0aa00aaa0aa00aaa0aa00aaa0aa00aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa00aa00aa88aa88aa88aa888888888888888888aa88aa88aa00aa00aa88aa88aa00aa00aa88aa00aa88aa00aa88aa00aa88aa00
  | 2, 6 => 0xaaaa8888aaaa8888aaaa8888aaaa8888aaaa5555aaaa5555aaaa5555aaaa5555aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa00000000000000000000aaaa000000000000aaaa000000000000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 2, 7 => 0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa000000000000000000000000aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aa00aa00aa00aaaaaa00aa00aa00aaaaaa00aa00aa00aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
  | 2, 8 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaa00000000aaaaaaaaaa00aa00aa00aa00aa00aa00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0000aaaaaaaaaaaa0000aaaa
  | 2, 9 => 0xaaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa88aa88
  | 2, 10 => 0xaaaaaaaaaaaaaaaaaa88aa88aa88aa88aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa0000000000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa8888888800000000aaaaaaaaaaaaaaaa8800880088008800
  | 2, 11 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaa88888888aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00aaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0
  | 2, 12 => 0xaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000
  | 2, 13 => 0xaaafaaafaaafaaafaaafaaafaaafaaafaaaaffffaaaaffffaaaaffffaaaaffffaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 2, 14 => 0xaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaff88cc88cc88cc88ccaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaafaaafaaafaaafaaafaaafaaafaaafaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaabbaabbaabbaabbaabbaabbaabbaabb
  | 2, 15 => 0xbbbbbbbbbbbbbbbb3333333333333333bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaabb33bb33bb33bb33bb33bb33bb33bb33babababababababababababababababaafafafafafafafafafafafafafafafafafafaaaaafafaaaaafafaaaaafafaaaaafaf0f0fafaf0f0fafaf0f0fafaf0f0f
  | 3, 0 => 0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0ccccccccccccccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000c0c0c0c000000000c0c0c0c000000000c0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
  | 3, 1 => 0xcc33cc33cc33cc33cc33cc33cc33cc33cc00cc00cc00cc00cccccccccccccccccc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000000000000000cc00cc0000000000cc00cc0000000000cc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 3, 2 => 0xcccc3333cccc3333cccc3333cccc3333cccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0000cccc0000cccccccccccccccccccc0000cccc0000cccc0000cccc0000cccc0000cccc00000000000000000000cccc000000000000cccc000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc88cc88cc88
  | 3, 3 => 0xccccc800ccccc800ccccc800ccccc800ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc8888ffffaaaacccc8888ffffaaaacccc8888cccc8888cccc8888cccc8888cccc8888cccc0000cccc8888cccc0000cccc888888888888cccc888888888888cccc888800000000cccc888800000000cccc8800cccc8800cccc8800cccc8800
  | 3, 4 => 0xcccccccc000000000000000000000000ccccccc0ccccccc0ccccccc0ccccccc0cccccc88cccccc88cccccc88cccccc88cccccc00cccccc00cccccc00cccccc00cccccc00cccc0000cccccc00cccc0000cccccc00cc00cc00cccccc00cc00cc00cccccc0000000000cccccc0000000000ccccc8c8ccccc8c8ccccc8c8ccccc8c8
  | 3, 5 => 0xcccccccc80808080cccccccc80808080cccccccc44444444cccccccc44444444cccccccc33333333cccccccc33333333cccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc00cc00cccccccccc00cc00cccccccccc0000cccccccccccc0000cccccccccccc00000000cccccccccccccccccccccccc00000000cccccccc00000000
  | 3, 6 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc00000000ccccccccc0c00000ccccccccc0c00000ccccccccc000c000ccccccccc000c000cccccccc88888888cccccccc88888888cccccccc88888888cccccccc00000000cccccccc88880000cccccccc88880000cccccccc88008800cccccccc88008800
  | 3, 7 => 0xcccccccccccc0000cccccccccccc0000cccccccccccc0000cccccccc00000000ccccccccccc0ccc0ccccccccccc0ccc0cccccccccc88cc88cccccccccc88cc88cccccccccc00cc00cccccccccc00cc00cccccccccc00cc00cccccccc00000000cccccccccc000000cccccccccc000000ccccccccc8c8c8c8ccccccccc8c8c8c8
  | 3, 8 => 0xcccccccccccccccccc00cc00cc00cc00ccccccccccccccccc0c0c0c0c0c0c0c0cccccccccccccccc8888888888888888cccccccccccccccc3333333333333333cccccccccccccccc0000000000000000cccccccccccccc00cccccccccccccc00ccccccccccccc0c0ccccccccccccc0c0cccccccccccc8888cccccccccccc8888
  | 3, 9 => 0xcccccccccccccccccccccccccccc0000cccccccccccccccccccccccccc00cc00ccccccccccccccccccccccccc0c0c0c0cccccccccccccccccccccccc88888888cccccccccccccccccccccccc00000000cccccccccccccccccccccc00cccccc00cccccccccccccccccccc8888cccc8888cccccccccccccccccccc0000cccc0000
  | 3, 10 => 0xcccccccceeeeeeeecccccccceeeeeeeeccccccccddddddddccccccccddddddddcccccccccfcfcfcfcccccccccfcfcfcfccccccccccffccffccccccccccffccffccccccccccccffffccccccccccccffffccccccccccccccccffffffffffffffffccccccccccccccccccccccccffffffffcccccccccccccccccccccccccccccccc
  | 3, 11 => 0xccccfcfcccccfcfcccccfcfcccccfcfcccccddddccccddddccccddddccccddddccccccffccccccffccccccffccccccffccccccccffffffffccccccccffffffffccccccccffffffffccccccccccccccccccccccccffffccccccccccccffffccccccccccccffccffccccccccccffccffccccccccccfcfcfcfcccccccccfcfcfcfc
  | 3, 12 => 0xcfcfcfcfcfcfcfcfcccccccccccccccccfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0000cfcf0000cfcf0000cfcf0000ccffccffccffccffccffccffccffccffccffccffccffccffccccccccccccccccccff00ffccff00ffccff00ffccff00ffccccffffccccffffccccffffccccffffccccffffccccffffcccccccccccccccc
  | 3, 13 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ddddddddddddddddddddddddddddddddddddddddddddddddccccccccccccccccdddddddddddddddd5555555555555555dddd5555dddd5555dddd5555dddd5555ddccddccddccddccddccddccddccddccd5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 3, 14 => 0xeccceccceccceccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeac0eac0eac0eac0eac0eac0eac0eac0eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaea00ea00ea00ea00ea00ea00ea00ea00
  | 3, 15 => 0xeecccccceecccccceecccccceecccccceeccaa00eeccaa00eeccaa00eeccaa00eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ee00ee00ee00ee00ee00aa00ee00aa00ee00aa00ee00aa00ececececececececececececececececececececececececcccccccccccccccc
  | 4, 0 => 0xeeeecccceeeecccccccccccccccccccceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaacccc8888cccc8888eeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000eeee0000eecceecceecceecceecceecceecceecceecceecceecceecccccccccccccccccc
  | 4, 1 => 0xeeeeeeeecccccccccccccccccccccccceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaacccccccc00000000eeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeee00000000eeeeeeee00000000eeeeeeee00000000cccccccc00000000eeeeeaeaeeeeeaeaeeeeeaeaeeeeeaeaeeeecccceeeecccceeeecccceeeecccc
  | 4, 2 => 0xf000f000f000f0000000000000000000f000f00000000000f000f00000000000f0000000f0000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeecccccccceeeeeeeecccccccc
  | 4, 3 => 0xf0f0000000000000f0f0000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff00ff00ff00ff00ff000fffff000fffff000fffff000fffff000f0f0f000f0f0f000f0f0f000f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f000f000f000f000
  | 4, 4 => 0xf0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000000000000f0f0f000f0f0f000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00000f0f00000f0f00000f0f00000f0f00000f0f000000000000000000000
  | 4, 5 => 0xf0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00000f0f0f0f0f0f00000f0f0
  | 4, 6 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f000f00000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 4, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f000f0f0f000
  | 4, 8 => 0xf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 4, 9 => 0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f333f333f333f333f333f333f333f333f0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000ffff
  | 4, 10 => 0xf5f5f5f555555555f5f5f5f555555555f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f55555f5f55555f5f55555f5f55555f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f555f555f555f555f555f555f555f555f500f500f500f500f500f500f500f500f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f33333333333333333
  | 4, 11 => 0xfa00aa00fa00aa00fa00aa00fa00aa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f5fff5fff5fff5fff5fff5fff5fff5fff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f55555555555555555
  | 4, 12 => 0xfac8fac8fac8fac8fac8fac8fac8fac8faaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaaaaaaaaafaaafaaaaaaaaaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00aa00aa00aa00aa00fa00fa00aa00aa00fa00fa00aa00aa00
  | 4, 13 => 0xfaf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0f8f0f8f0f8f0f8f0faf0faf0faf0faf0f0f0f0f0f0f0f0f0faf0faf0faf0faf0aa00aa00aa00aa00faf0faf0aa00aa00faf0faf0aa00aa00faf0f0f0faf0f0f0faf0f0f0faf0f0f0faf0aa00faf0aa00faf0aa00faf0aa00faeafaeafaeafaeafaeafaeafaeafaea
  | 4, 14 => 0xfafaf0f0fafaf0f0f0f0f0f0f0f0f0f0fafaf0f0f0f0f0f0fafaf0f0f0f0f0f0fafaeaeafafaeaeafafaeaeafafaeaeafafaaaaafafaaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaaaaaaaaaaaaaaafafaaaaaaaaaaaaafafaaaaaaaaaaaaafafa0000fafa0000fafa0000fafa0000faf8faf8faf8faf8faf8faf8faf8faf8
  | 4, 15 => 0xfafafafaeaeaeaeafafafafaeaeaeaeafafafafaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaaaaaaaaaaaaaaaaafafafafa00000000fafafafa00000000fafafaf0fafafaf0fafafaf0fafafaf0fafafaaafafafaaafafafaaafafafaaafafafa00fafafa00fafafa00fafafa00fafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 5, 0 => 0xfafafafafafafafaaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000fafafafafafaaaaafafafafafafaaaaafafafafafaf0faf0fafafafafaf0faf0fafafafafaaafaaafafafafafaaafaaafafafafafa00fa00fafafafafa00fa00fafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaf0f0f0f0f0f0f0f0f0f0f0f0
  | 5, 1 => 0xfafafafafafafafafafaaaaafafaaaaafafafafafafafafafaf0faf0faf0faf0fafafafafafafafafaaafaaafaaafaaafafafafafafafafafa00fa00fa00fa00fafafafafafafafaf8f8f8f8f8f8f8f8fafafafafafafafaf0f0f0f0f0f0f0f0fafafafafafafafaeaeaeaeaeaeaeaeafafafafafafafafac8c8c8c8c8c8c8c8
  | 5, 2 => 0xfcccfccc00000000fcccfccc00000000fcccccccfcccccccfcccccccfcccccccfc00fc00fc00fc00fc00fc00fc00fc00fafffafffafffafffafffafffafffafffafafafafafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0fafafafafafafafafafafafaaaaaaaaafafafafafafafafafafafafa00000000
  | 5, 3 => 0xfcfcccccfcfcccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccfcccfcccf000f000fcccfcccf000f000fcccfcccccccccccfcccfccccccccccc
  | 5, 4 => 0xfcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfcccccccccccccccccccccccccfcfcfcfc00000000fcfcfcfc00000000fcfcfcfc00000000cccccccc00000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccfcfccccc
  | 5, 5 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccfcccfcccfcccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcccccccccccccccccfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0fcfcfcfcf0f0f0f0cccccccc00000000
  | 5, 6 => 0xff000000ff000000ff000000ff000000ff000000ff0000000000000000000000ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefefefefefefefefefeccccccccccccccccfefefafafefefafafefefafafefefafafefef0f0fefef0f0fefef0f0fefef0f0fefeaaaafefeaaaafefeaaaafefeaaaa
  | 5, 7 => 0xff00fa00aa00aa00ff00fa00aa00aa00ff00f000ff00f000ff00f000ff00f000ff00cc00ff00cc00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00aa00aa00aa00aa00ff00aa00aa00aa00ff00aa00aa00aa00ff005500ff005500ff005500ff005500ff0000ffff0000ffff0000ffff0000ff
  | 5, 8 => 0xff00ff000f000f00ff00ff000f000f00ff00ff0000ff00ffff00ff0000ff00ffff00ff000000ff00ff00ff000000ff00ff00ff0000000000ff00ff0000000000ff00ff00000000000000000000000000ff00fa00ff00fa00ff00fa00ff00fa00ff00fa00ff00aa00ff00fa00ff00aa00ff00fa00fa00fa00ff00fa00fa00fa00
  | 5, 9 => 0xff00ff00ff000000ff00ff00ff000000ff00ff00fa00fa00ff00ff00fa00fa00ff00ff00f000f000ff00ff00f000f000ff00ff00ee00ee00ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000000000ff00ff00aa00aa00aa00aa00aa00aa00
  | 5, 10 => 0xff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff000000000000000000ff00ff00ff00aa00ff00ff00ff00aa00
  | 5, 11 => 0xff00ff00ff55ff55ff00ff00ff55ff55ff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00ff00ff00f000f000ff00ff00ff00ff00ff00ff00cc00cc00ff00ff00ff00ff00ff00ff00aa00aa00
  | 5, 12 => 0xff33ff3333333333ff33ff3333333333ff333333ff333333ff333333ff333333ff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff00ffffff00ffffff00ffffff00ffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffff00ff00ff00ffffff00ff00ff00fff0fff0ff00ff00fff0fff0
  | 5, 13 => 0xff88ff00ff88ff00ff88ff00ff88ff00ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff00ff00ff00ff00ff55ff55ff55ff555555555555555555ff55ff5555555555ff55ff5555555555ff555555ff555555ff555555ff555555ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff333333333333333333
  | 5, 14 => 0xffaafaaaffaafaaaffaafaaaffaafaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff00ff00ff88ff88ff88ff88ff88ff88ff88ff88
  | 5, 15 => 0xffaaffaaffaaffaa0000000000000000ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ff00ff00ff00ff00ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaa00000000ffaaffaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ff00ff00
  | 6, 0 => 0xffccaa88ffccaa88cccc8888cccc8888ffcc0000ffcc0000ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff00ff00ffc0ff00ffc0ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 6, 1 => 0xffccfcccffccfcccffccfcccffccfcccffccfa00ffccfa00ffccfa00ffccfa00ffccccccffccccccffccccccffccccccffccccccffccccccccccccccccccccccffccccccff000000ffccccccff000000ffccccccccccccccffccccccccccccccffcccccc00000000ffcccccc00000000ffccaa88ffccaa88ffccaa88ffccaa88
  | 6, 2 => 0xffccffccff00ff00cccccccc00000000ffccffccccccccccffccffccccccccccffccffccccccccccccccccccccccccccffccffcc00000000ffccffcc00000000ffccffcc00000000cccccccc00000000ffccff00ffccff00ffccff00ffccff00ffccff00ffccff00ff00ff00ff00ff00ffccff00ff00ff00ffccff00ff00ff00
  | 6, 3 => 0xffccffccffccffccffccffccffccffccffccffccffccffccffccccccffccccccffccffccffccffccff00ff00ff00ff00ffccffccffccffccfcccfcccfcccfcccffccffccffccffccccccccccccccccccffccffccffccffcc0000000000000000ffccffccff00ff00ffccffccff00ff00ffccffccff00ff00ff00ff00ff00ff00
  | 6, 4 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff0aaa0fff0aaa0fff0aaa0fff0aaa0fff00000fff00000fff00000fff00000ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeccccccccccccccccffeeaaaaffeeaaaaffeeaaaaffeeaaaa
  | 6, 5 => 0xfff0fff0ff00ff00fff0fff0ff00ff00fff0fff0ff00ff00ff00ff00ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff000000000fff0fff000000000fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00ff00ff00fff0faf0fff0faf0fff0faf0fff0faf0
  | 6, 6 => 0xfffafffafffafffafffafffafffafffafffafafafffafafafffafafafffafafafffaf0f0fffaf0f0fffaf0f0fffaf0f0fffaaaaafffaaaaafffaaaaafffaaaaafff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff00000000000000000
  | 6, 7 => 0xffff0000aaaa0000ffff0000aaaa0000ffff00000f0f0000ffff00000f0f0000ffff00000000ffffffff00000000ffffffff000000000000ffff000000000000ffff0000000000000000000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcccccccccccccccccfffcf0f0fffcf0f0fffcf0f0fffcf0f0
  | 6, 8 => 0xffff0000ffff0000f0f00000f0f00000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff00000000ffff0000ffffffff0000ffff00000000000000000000ffff0000ff000000ffff0000ff000000ffff0000f0f00000ffff0000f0f00000ffff0000cccc0000ffff0000cccc0000
  | 6, 9 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff000000ffff0000ffff0000ffff0000f0f00000ffff0000ffff0000ffff0000cccc0000ffff0000ffff0000ffff0000aaaa0000ffff0000ffff0000ffff000000000000ffff0000ffff0000ffcc0000ffcc0000ffff0000ffff0000ff000000ff000000
  | 6, 10 => 0xffff0505ffff0505ffff0505ffff0505ffff00ffffff00ffffff00ffffff00ffffff00ffffff00ff00ff00ff00ff00ffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffffff0000fffff0f0ffff0000fffff0f0ffff0000ffff0000ffffffffffffffffffff0000ffff0000ffff0000ffffffff
  | 6, 11 => 0xffff3333ffff3333ffff0000ffff0000ffff3333ffff33333333333333333333ffff333333333333ffff333333333333ffff3030ffff3030ffff3030ffff3030ffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0a0affff0a0affff0a0affff0a0a
  | 6, 12 => 0xffff8888ffff8888ffff8888ffff8888ffff8800ffff8800ffff8800ffff8800ffff55ffffff55ffffff55ffffff55ffffff5555ffff5555ffff5555ffff5555ffff5555ffff55555555555555555555ffff555555555555ffff555555555555ffff5500ffff5500ffff5500ffff5500ffff3333ffff3333ffff3333ffff3333
  | 6, 13 => 0xffffaa00ffffaa00ffff8800ffff8800ffffaa00ffffaa00ffff0000ffff0000ffffaa00ffffaa00cccc8800cccc8800ffffaa00ffffaa00aa00aa00aa00aa00ffffaa00aa00aa00ffffaa00aa00aa00ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff0000ffff0000ffffa000ffffa000ffffa000ffffa000
  | 6, 14 => 0xffffaaaaeeeeaaaaffffaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaacccc888888888888ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaa00000000ffffaaaa00000000ffffaaa0ffffaaa0ffffaaa0ffffaaa0ffffaa88ffffaa88ffffaa88ffffaa88ffffaa00ffffaa00ffffaa00ffffaa00
  | 6, 15 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000ffffaaaaffffaa00ffffaaaaffffaa00ffffaaaaffff0000ffffaaaaffff0000ffffaaaaffff0000ffff0000ffff0000ffffaaaaffaaaaaaffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaaff00aa00ffffaaaafafaaaaaffffaaaafafaaaaa
  | 7, 0 => 0xffffaaaaffffaaaaffff8888ffff8888ffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaaaaffaaaaaaffaaaaaaffffaaaaffffaaaaff00aa00ff00aa00ffffaaaaffffaaaafafaaaaafafaaaaaffffaaaaffffaaaaeeeeaaaaeeeeaaaaffffaaaaffffaaaacccc8888cccc8888ffffaaaaffffaaaacccc888800000000
  | 7, 1 => 0xffffc0c0ffffc0c0ffff0000ffff0000ffffc000ffffc000ffffc000ffffc000ffffaaffffffaaffffffaaffffffaaffffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffffaaaaffffaaaaffffaaaaaaaaaaaaffffaaaaffffaaaaffffaaaa00000000ffffaaaaffffaaaaffffaa00ffffaa00
  | 7, 2 => 0xffffccccffff0000ffff0000ffff0000ffffccccffff0000cccccccc00000000ffffccccccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffcccc00000000ffffcccc00000000ffffcccc00000000cccccccc00000000ffffcc00ffffcc00ffffcc00ffffcc00ffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 7, 3 => 0xffffeeeeffffeeeeccccccccccccccccffffeaeaffffeaeaffffeaeaffffeaeaffffccccffffccccffffccccffffccccffffccccffffccccffff0000ffff0000ffffccccffffccccffccccccffccccccffffccccffffccccccccccccccccccccffffccccffffcccc0000000000000000ffffccccffff0000ffffccccffff0000
  | 7, 4 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f000000000fffff0f000000000fffff000fffff0f0fffff000fffff0f0fffff000fffff000fffff000fffff000fffff000fffff000ffff0000ffff0000fffff000ffff0000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 7, 5 => 0xfffff0f0fffff0f0fafaf0f0fafaf0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffff0f0ffff0000fffff0f0ffff0000fffff0f0ffff0000ffff0000ffff0000fffff0f0fff0f0f0fffff0f0fff0f0f0fffff0f0fcfcf0f0fffff0f0fcfcf0f0fffff0f0fafaf0f0fffff0f0fafaf0f0
  | 7, 6 => 0xfffff0f0fffff0f0fffff0f0f0f0f0f0fffff0f0fffff0f0fffff0f000000000fffff0f0fffff0f0fffff000fffff000fffff0f0fffff0f0fffff000ffff0000fffff0f0fffff0f0ffff0000ffff0000fffff0f0fffff0f0fff0f0f0fff0f0f0fffff0f0fffff0f0ff00f000ff00f000fffff0f0fffff0f0fcfcf0f0fcfcf0f0
  | 7, 7 => 0xfffffafaaaaaaaaafffffafaaaaaaaaafffffaf0fffffaf0fffffaf0fffffaf0fffffaaafffffaaafffffaaafffffaaafffffa00fffffa00fffffa00fffffa00fffff5f5fffff5f5fffff5f5fffff5f5fffff3f3fffff3f3fffff3f3fffff3f3fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000
  | 7, 8 => 0xfffffafafffffafafffffafafffffafafffffafafffffafafffffaaafffffaaafffffafafffffafaffffaaaaffffaaaafffffafafffffafafafafafafafafafafffffafafffffafaccccc8c8ccccc8c8fffffafafffffafaaaaaaaaaaaaaaaaafffffafaffffaaaafffffafaffffaaaafffffafafafafafafffffafafafafafa
  | 7, 9 => 0xffffff00ffffff000000000000000000ffffff00ffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000ffffff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ffffff0000000000ffffff0000000000fffffcfcfffffcfcfffffcfcfffffcfcfffffcfcfffffcfccccccccccccccccc
  | 7, 10 => 0xffffffccffffffccffffffccffffffccffffffccffffffccccccccccccccccccffffffaaffffffaaffffffaaffffffaaffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ffccff00ffccff00ffffff00ffffff00ff00ff00ff00ff00ffffff00ffffff00cccccc00cccccc00
  | 7, 11 => 0xffffffff00000000cccccccc00000000ffffffff00000000aaaaaaaa00000000ffffffff000000003333333300000000ffffffff0000000000000000ffffffffffffffff000000000000000000000000fffffff0fffffff0fffffff0fffffff0fffffff0fffffff0ff00ff00ff00ff00fffffff0fffffff00000000000000000
  | 7, 12 => 0xffffffff0000ffff0000ffff0000ffffffffffff00000000ffffffffffffffffffffffff00000000ffffffff00000000ffffffff00000000ffffff0000000000ffffffff00000000ffff000000000000ffffffff00000000ffccffcc00000000ffffffff00000000ff00ff0000000000ffffffff00000000f0f0f0f000000000
  | 7, 13 => 0xffffffff555555555555555555555555ffffffff33333333ffffffff33333333ffffffff333333333333333333333333ffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff00ff00ffffffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ffffffffff0000ffffffffffff0000ffff
  | 7, 14 => 0xffffffffaaaa0000ffffffff00000000ffffffffaa00aa00ffffffffaa00aa00ffffffffaa00aa00ffffffff00000000ffffffffaa00aa00aa00aa00aa00aa00ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff00000000ffffffff88888888ffffffff88888888ffffffff55555555ffffffff55555555
  | 7, 15 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaafafafafaaaaaaaaaffffffffaaaaaaaacccccccc88888888ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaa0000000000000000ffffffffaaaa0000ffffffffaaaa0000
  | 8, 0 => 0xffffffffccccccccffffffff00000000ffffffffccccccccccccccccccccccccffffffffcccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000ffffffffcccc0000ffffffff00000000ffffffffcc00cc00ffffffffcc00cc00ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffff00000000
  | 8, 1 => 0xfffffffff0f0f0f00000000000000000fffffffff0f00000fffffffff0f00000fffffffff0f00000ffffffff00000000fffffffff000f000fffffffff000f000fffffffff000f000ffffffff00000000ffffffffeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeeeccccccccccccccccffffffffccccccccffffffffcccccccc
  | 8, 2 => 0xfffffffffafafafafffffffffafafafafffffffffafafafafafafafafafafafafffffffffafafafaaaaaaaaaaaaaaaaafffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0fffff0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0ccccccccc0c0c0c0
  | 8, 3 => 0xffffffffff00ff00ffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff00cccccccccc00cc00ffffffffff00ff000000000000000000ffffffffff000000ffffffffff000000ffffffffff000000ffffffff00000000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffcfcfcfccccccccccccccccc
  | 8, 4 => 0xffffffffffff0000cccccccccccc0000ffffffffffff00000000000000000000fffffffffff0fff0fffffffffff0fff0fffffffffff0fff0ff00ff00ff00ff00ffffffffffccffccffffffffffccffccffffffffffccffccccccccccccccccccffffffffffaaffaaffffffffffaaffaaffffffffff00ff00ffffffffff00ff00
  | 8, 5 => 0xffffffffffffccccffffffffffffccccffffffffffffccccccccccccccccccccffffffffffffaaaaffffffffffffaaaaffffffffffffaaaaffffaaaaffffaaaaffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffffff0000ffff0000ffff0000
  | 8, 6 => 0xffffffffffffff00ffffffffffffff00ffffffffffffff00ff00ff00ff00ff00fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0ffffffff00000000fffffffffffff0f0fffff0f0fffff0f0fffffffffffff0f0ffff0000ffff0000fffffffffffff0f0f0f0f0f0f0f0f0f0fffffffffffff0f00000000000000000
  | 8, 7 => 0xffffffffffffffff33333333ffffffffffffffffffffffff3333333333333333ffffffffffffffff3333333300000000ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff00ff00ff00ff00ffffffffffffffffff0000ffff0000ffffffffffffffffffff00000000ffffffffffffffffffffffff0000000000000000
  | 8, 8 => 0xffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff5f5f5f5f5f5f5f5fffffffffffffffff5555555555555555ffffffffffffffff5555555500000000
  | 8, 9 => 0xffffffffffffffffcccccc00cccccc00ffffffffffffffffcccc8888cccc8888ffffffffffffffffcccc8800cccc8800ffffffffffffffffcccc0000cccc0000ffffffffffffffffcccc000000000000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffaaaaaaaaaaaaaaaa
  | 8, 10 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffccccccccffffffffffffffffffffffffccccccccccccccccffffffffffffffffcccccccccccc0000ffffffffffffffffcccccccccc00cc00ffffffffffffffffccccccccc0c0c0c0ffffffffffffffffcccccccc88888888ffffffffffffffffcccccccc00000000
  | 8, 11 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffffcccfcccfcccfcccfffffffffffffffffafafafafafafafafffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f000000000fffffffffffffffff0f00000f0f00000fffffffffffffffff000f000f000f000fffffffffffffffff000f00000000000
  | 8, 12 => 0xffffffffffffffffffccffccffccffccffffffffffffffffffccccccffccccccffffffffffffffffffaaffaaffaaffaaffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff0000000000ffffffffffffffffff00f000ff00f000ffffffffffffffffff000000ff000000ffffffffffffffffff00000000000000
  | 8, 13 => 0xffffffffffffffffffffff00ffffff00fffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff0f000000000ffffffffffffffffffffccccffffccccffffffffffffffffffffaaaaffffaaaaffffffffffffffffffff0000ffff0000ffffffffffffffffffff000000000000fffffffffffffffffff0fff0fff0fff0
  | 8, 14 => 0xffffffffffffffffffffffffffff0000ffffffffffffffffffffffffff00ff00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffccccccccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10e1f2bd27725496354637cadc11f1d060010e1f2bb961c7414004387caec5b81d050010e1f2bb55847414004387caee5b6adc50010e1f2bb55787414004387caee56119f58c70e1f2bb96e07418004387caee5611a45870f95dcb605847418004387caee589152589b0e1f2bb96e0b71a314387caee5b81d060010e1f2bbc61a8f94004387caf49c3a3e5
  | 6, 0, 0 => 0xf95a7adc47c740a7b0008d50a5e8a3e3a0585800455870f95dcb705b8c0021c3e569ec1d6e23e60011921c3e576a7408fb000870f95a7ac247c7418004387caf5186af647cc0021c3e269eb711f15260010e1f2bb96e0740353000870f95dcb123a05858004647caed5689d02c2c0021c3e5624740b082f60010e1f2bd269e8f8a93000870f7da7ad947c5858003e5772b70d216101ec001f2b4f47c740b086c6
  | 6, 0, 1 => 0x1142143e55b88f8b0b450870f95a7adc4c48f9c0043869eb191f1d02c2c0021c3e5772b09109d060010e1f2b4f5948f8ce3000870f95dcb4f3a01c580043867ab711f1d02c2c0021c3e57a8ee58796160010e1f2bb55b8ab8b0b000870f95a7abf47c74180046a8a0f95dcadc2c2c0021c3e5746af11f1d06870f95a7adc47c740933800870f95dc9d02c21618004387caee5819d02c2c0021c3e5772c40d41616
  | 6, 0, 2 => 0x10e1f2b4f47c74038b000870f95a7adc47c4418003e5772d3d611d001ec0021c3e569eb711f19d60010e1a7a3e3a058437b000870f95ceb1247c8198004387caee5a7ac2188c0022e41369ecc8e81616870f95c0b4f5b88f8753800870f95a7adc4b68058004387caf51dcb0d2c2c00234c55854b711f16160010e1f2bc9772c48b0b000870f95daadc3a0585a31c387caee5a79d023ef1361c3e569eb711f11f7
  | 6, 0, 3 => 0x10e1f2b705b874017b0007caee5891d02c203d8004387caee56e1fe3a0c0021c3e5778ee5611d060010e1f2b4f5848f8623000870f7da7ad747c5858004387caee56e1942a4c001f2b445b88f8e816160010e1f2bb9624584623000870f95b82dc4d474180043869eb711f16119cd0e20a3e5772dc16e1d070010e1f2ba76e0b70e83000870f95ea3b95787418004387cae8d991d02c2c0021c3e5778add1f1d06
  | 6, 0, 4 => 0x89b0e1f2b7069eb711f3800870f95d1ac247c7418004387caee56e19823ec0021c3e5772b70d096160011aa2ac295b88f8b0b000870f956e23e3a04d980044b7caee56e1d02c2c001f2b4f5b88c0e816160010e1f2b4f47c74093346a870f95b82c447c741c004387cad3d0e1d02c2c0021c3e569eb08e809760010e1f2ba35b89bce830008d50e1f2bb95847418003e569eb091f1d001ec0021c3e5772dc16e1d06
  | 6, 0, 5 => 0x870f95dcb4f584740623800870f95ceb8c6248f98004387c2d3d1f1a823ec0021c3e56cec491f16160010e1f2bb9620740b0b0007caed56e1d02c203d80047083d045a79d02c2c0021c3e576ab71469d060010e1f2bb55b8584623000870f95a7b1247c5498004387cad3d6e23e40ac0021c3e569ec353123e6000f95a7adc47c74077b4387caee56e1a42c23a9c004387cadc16e2783a0c001f2adc47c740b084f6
  | 6, 0, 6 => 0x10e1f2bb95b86908fb000870f95ea3b95847418004387caee56e1d0078c0021c3e57a8ec4e816160010e1a7adc47c740a130008d50a5cd2dc47c585a31c387cadc1a7a3e3a0e0021c3e56e0c356e23e6870f95dcb605b87408fb800870f95dcb123485858004387caee56e1a41d4c001f2b4f5b8740b089a60010e1f2bb95b8728b0b000870f95dcb1231a5858004387cad3d6e26f3eec0021c3e569eb711f1036
  | 6, 0, 7 => 0x10e1f2bb96e0b70cc30007cad3d6e23e2c232180043869eb71149d02c2d0e1f2bb969eb08e80ea70010e20eb4f5888f8b0b000896f95cc2dc47c585800438702d3d6e23e04ec0021c3e5772dc16e0c460010e1f2adc3a0584183000870f95dcb465b85498004387caef9a7abe3a0c0021c3e569eaf9379d06870f95dcb123a0584623800870f95a7b27584741a1c3e5772d816e2933a0f1aa2ac387cadc16e23e7
  | 6, 0, 8 => 0x10e1f2b7569eb711f3000870f95a4adc47c5498004387cae01a7adc47cc0021c3e569e8f8b08d560010e1f2b815b88f826b000870f956e2223a0585800438748b70e816104ec0021c3e5702d3d1f06a60010e1f2bb973ac48b0b000870f91dcadc3a05858004387cad3d6123e338c0021c3e5772b70e804660010e1f2bb95b8a4cd23469870f95b82dc47c741c003e5772dc16e1d001ec0021c3e5772b713c9d06
  | 6, 0, 9 => 0x870f95a7adc47c548733c387caee5b02dc350585c00438826e8d6e1d02c2c0021c34f5b8740b089c60010e1f2b4f47c5d4353000870d3d6e23e35a585a1c3e569eb091f1d01d4e0021c3e5772e216e1d060010e1f2b4f650860e8300069eb711f1d02c20a58004387caee56e1a4276c0021c3e569e8f8c796160010e1f2bb169e7408fb4387caee5891d02c23a9c004387caee5b0adc3a0c0021c3e5772b08e81946
  | 6, 0, 10 => 0x11921c3e5772dc0e83000870f95ac2dc3a00bda1c3e576ab70e81611d4e0021c3e57a8c9d8696160010e1f2bb9702d3d6e3000870ee56e1a42c209d800455870f95e93b92c2d0e1f2bb9718d816e1d070010e1f2bb95b868cb0b000870f95dcb123a03a9a1c3e5772e95b82dc3a0f0e1f2bc7772d816e1d070010e1f2b4f5b87408c3000870f95a7adc55e7c98004385b88f8e81610a2c0021c3e570ed196e23e6
  | 6, 0, 11 => 0x10e1f2b4f5b874080b000870f95dcb7057c7418004387caee5b5adc3a0c0021c34f5b88f8e80f5600113e1c3e5772b70b0b000870f95a7b274c47418004387caee4d21610d4d0e1f2bb96e0b70e80c470010e1f2bb9624584853000870f95dcb8c5b86918004387caee5891d023ec0021c3e269eb511f16160010e1f2bc7772b70d23455870f95dcb605b8585c004387caee58f9a42c2c0021c3e5772d616e1d06
  | 6, 0, 12 => 0x10e1f2adc47c7407d3000870f95dcadc3305858004387caee5a7ac2350c0021c3e576ab70e811f60010e1f2b7064eb70e830008e10a20f23e3a05858004387cae05a7adc47cd0e21abe569eaf8e811f70010e1f2adc3a0584503000870f95b6b4f5b88f98004387caf41dcadc2c2c0021c3e56ccb711f20160010e1f2bb9624a4ce83000870f95daadc3a03a98004387cad3d6e23e072c0021c3e5772c49031d06
  | 6, 0, 13 => 0x10e1f2bd2772740b0b46a8c6f95a7a3e3a047dc004387caf0ddcb4f5b8c0021c3e573ab711f1fe60010e1f2bb55b8a4ce83000870f95d3b4f5807418004387cad3d6e29b4dec0021c3e5748b70e816160010e1f2b7057c8f8e830008d3155f2bb95b85858004387cad3d6e23e2eac0021c3b969eb08e80276870f95dcb705b87407538008ab0e1f2b4f5b89b98004387caae11f1d02c2c0021c3e5772b70d11616
  | 6, 0, 14 => 0x10e1f2bb45b8740b0b000870f95de3b95b87418004387caf1ddcb123a0c0021c3e5722e318fa3e60010e1a7ac247c74013b4387caee5aeadc3a0585c00438772c48e816104ed0e1f2bb96c0b70e816170010e1f2b4f5848f8d430008ab0e1f2b6f5b88f9a1c3e56c0b71279d02c2e0022ac387caee5a7ac260010e1f2bb96246a0b0b000870f95a7ac147c7418004708ab0a16e23e2c2c0021c3e5772b08e804d6
  | 6, 0, 15 => 0x10e1f2bb55b86a0b0b0008ab0e1f2b4f5848f98003e569eb711f1c42c2c0022ac387caee58916160010e1f2ac247c74026b000870f95a7ac047c741a1c4357caee5b82dc3a0e0021c3e569eb70c416160010e1f2b4f47c7407f30007cad3d6923e3a058580044e7cadf9a7adc47cc0021c3e569eb70b08d760010e1f2bc369eb711f3000870f95dcb8c6247418004387caee56e1a42c2c0021c3e55b8690b082f6
  | 6, 1, 0 => 0x10e1f2bb96e0b10e83000870f95dab8c5b874180043869eb711f19d04ec0021c3e5772d5d6e1d060010e1f2b685b89bce83000870f956e23e32e5858004387cad3d6e26e3a0c0021c3e5772c495796160010e1f2bb9624740943000870f95dcadc2c23418004387caee5a7ac2340c0021c3e5702d3d6e09760010e1daadc3a058413b0007cae05a7adc47c03d8004387caed56e1d02acc0021c3e5746ccd4d9616
  | 6, 1, 1 => 0x10e1f2adc32c58417b000870f956e23e2c2349800459826d3d6e1d02c2d1aa324387cadc11f1d070010e1f2bb9722c7cb0b0008ab0e1f2bb55b85858004387cae75892a32c2d1aa31be5772b70e81617870f95dcb5f5b8740b0b8007b8d3d6e23e3a05858004387caed4e81610d4c0021c3e578ced56e1d060011c2144065b88f8b0b0008d4f95cb2dc47c5858004387cad3d6823e338c0021c3e547c740b08736
  | 6, 1, 2 => 0x10e1efb4f5888f88fb000896f95dcadc3505858004387caee5a7abf3a0d18a1c3e5772d3ce811f70010e1f2bb9678b08e83000870f95a79d02c2289800438772dc16e1d004ec0021c3e576acc8e816160010e1f2bb96e0b70d43000870f95dcadc4d27418004387cad3d5e2343a0c0021c3e569eb091f1a060010e1f2b6f5b88f8e83000870f95dcb4f5847418004387caee56e1962c2c0021c3e569eb08e802f6
  | 6, 1, 3 => 0x8d50e1f2bb95887408fb800870f95ea38c61a8f98004387cadc16e23e3fec002283e572eb711f1616
  | 7, 0, 0 => 0x10e1f2be169e8f8e811f70010e1f2bb969e6a0b086a70010e1f2b4f5b88f8cb16170010e1f2b4f5b88f8928c470010e1f2b4f666860d416170010e1f2ba769eb70e811f70010e1f2bb95b8740ca16170010e1f2bd969e8f8e816170010e2093e569eb70e816170010e1f2b4f5b88f8e814070010e1f2b9a69eb711f0ea70010e1f2b685b88f8e811f70010e1f2adc3a0650b082f70011921c3e569eaf11f1d070010e1f2b4f5b89651f1d070011561c3e569eb70b08437
  | 7, 0, 1 => 0x10e1f2b4f5b89a8e811f70010e1f2b4f5b89d11f1a870010e1a7adc5368f8b08277870f95a7adc47c740a38ea80010e1f2bb95b8894e816170011561c3e5772d196e16170010e1dcb8c69eb70e80277871051f2bb969eb70e811f80010e1f2bb95b86a0b084d70011c1edb4f5b88f8e816170010e1f2b4f5dc8f8e80dd70010e21533c5b88f8df96170010e1a7adc5588f8b08277870f95a7b1f47c634b08c480010e1f2b4f5887408f89770011561c3e5766b711f1617
  | 7, 0, 2 => 0x10e20434f5b88f8b08cf70010e1f2b4f666860e813070010e1f2b4f5b8a70e816170010e1a7adc47c740b502770000021c3e5772c48e816160010e20434f5b88f8d416170010e20f3e569e8f8d416170010e1f2b4f5b8864e816170010e1f2bd456e8f8d416170010e1f2b4f5b48f8e816170011ca1c3df69eb711f1617000f95a7adc47c6a07500f70010e1f2b4f618b711f1617870f95a7adc47c6a0b090280010e1f2b4f5b88f8e808570010e1f2b4f5b88f9069617
  | 7, 0, 3 => 0x10e1f2bb95b87402683e70010e1f2b4f5ae8f8e816170010e204be569eb711f16170010e1f2b4f3a025c4286a70010e1f2b4f5ca740b088d7870f95a7adc47c740b08ea80010e1f2b4f626b711f16170010e1f2b7069eb711f1a870010e1f2b4f5b89a51f1d070010e1f2b4f5b88f8d816170010e1f2b4f6308f8d416170010e1dcb4f3a05843502770010e1a7adc47c3a86202770010e1a7b33430740b08277870f95a7adc5788f8e80c480011a61c42a5b88f8e81617
  | 7, 0, 4 => 0x10e1f2b4f664a4d1f1d07000d3d6e23e3a03a81380f7001171f2b4f5b88b8e80ea70010e1f2b4f5b898d1f1d070010e1f2b4f5b88f8b090e70010e1f2bb9678b70e80ea70010e1f2adc3a025c4284d70010e1a7adc4e88f8e802770010e1f2b4f5b86a07509770010e1f2b4f5b89f91f0c470000021c3e569eb091f1d060010e1a7adc47c5845d82770010e1dcadc3a05842682770010e21034f5888f8d41617001155f2b4f5b88f8b080a70010e1f2b4f5b8abcc29617
  | 7, 0, 5 => 0xf95a7adc4fc8f8e800f70010e1f2b4f5b88f8d41567001191f2b4f5a28f8e811f7001121f2bb969eb70e814c70010e1f2b4f47c7409d86a70010e208be569eb71499d070010e1f2b4f5b88f8e80e270010e1f2b4f65c8f8e816170011561c3b969eb70b082770010e1f2b4f5b8a4d1f1b770010e1f2b4f5b8a4d1f1bb70010e20f34f47c740b082770010fa1c34f5b88f8b082770010e1f2b4f59c8f8e816170010e1ea2b747c740b08277870f95a7adc47c740b08e88
  | 7, 0, 6 => 0x10e1f2b4f5b88f8d413070010e1f2adc47c7409d84d7870f95dcb4f5b8740b08f880010e1f2b4f5b88f8d403e700112df2b4f5b88f8d416170010e1f2adc47c7408684d70010e1f2bb969eb70e811f7870f95a7adc47c7408f85a80010e1f2b9d6248f8ca1617870f95a7adc47c740b08c180011c21c3df69eb711f16170011561c3e569eb704b88570010e1b834f5b88f8e802770010e1f2b9d5b88f8ca0ea78d51561c3e5772b711f16180010e1f2b4f5b87408f82f7
  | 7, 0, 7 => 0x10e1f2b8c69eb714da3e7000f95a7adc47c8508500f70010e1f2b4f47c6a0bb86a70011c207b4f5b88f8e816170010e1f2ba769eb71499d070010e1a7adc47c584678277870f95a7adc47c740b090080010e1f2bb969eb70ee16170010e1a7adc47c760b082770010e1f2b4f5b8abd379d070010e1a7adc3a03a84b82770010e1f2b4f5b89c11f1d070010e1f2b4f5b88f8e814870010e1a7adc47c6a0b082770010e1f2b8c69eb715623e70010e1f2bc7772d3ce806a7
  | 7, 0, 8 => 0x10e1fa3e569eb711f1d070010e1a7adc47c740ab02770010fe1c3e569eb711f16170010e1f2b4f5b88f8e803a70010e1f2b4f5b8958e816170011561c3e569eb711f13b78a10e1f2b4f5b88f8b08ea80010e1f2b4f66cb711f1d070010e1f2b4f5b89f8e809770010e214b4f5b88f8b08c470010e1f2b4f5b89e0e80ea70011a9f2bb975ab70e816170010e1f2bc7772b70e804d70010e1f2b4f5b8af11f19c70010e2033e569eb711f0ea70010e1f2b9a69eb711f11f7
  | 7, 0, 9 => 0x8d50e1f2b4f5888f8e811f80010e1f2b8c5b88f8e803e70010e1a7adc47c7401f02770011561c3e578eee5a7adc70010e1f2b4f5368f8b086a7000f95a7adc47c638b080f70010e1fb34f5888f8e811f70010e1f2b4f5f6b711f1d070010e1f2b4f5b8740bc16170010e1f2b8b69eb711f1d070010e1f2bb9718d3ce806a70010e1f2bb36648f8e816170010e1f2b8c69eccd0c1d070010f9f2b4f5b88f8b08c070010e1f2b6e5b88f8e811f70010e1f2b4f5588f8b086a7
  | 7, 0, 10 => 0x10e1f2b4f5b89891f1d070010e1f2bd669eb711f16170010e1f2bbb69eb711f1d070010e1f2b8c69eb711f0bb70010e1f2bb9718b70e804d70010e1f2bae69eb70b08c47870f95a7b0d5b88f8b08ea80010e1f2bc569eb711f1d070010a5a7adc47c740b080f7000f95a7adc47c6a08f80f70010e1f2b4f5b88f8d40ff70010e1f2b4f5b8850850977870f95a7adc47c740b081b80010e1f2adc5588f8b084d70010e1f2b4f5b8ae51f1d070010e1a7adc47c740980277
  | 7, 0, 11 => 0x10fa1c3e5718d3d6e23e70010e1f2bd4718add1f1d070010e1f2b4f5b894d1f1d07000f95a7adc47c690b080f70010e1f2b4f47c3a86206a70010e1f2adc47c740b082570010e1f2b4f5b88f8b08c570010e1f2b4f5b88f8e716170010e1a7adc47c47c620277870f95c634f5b88f8e810280010e1f2b4f5b88f8e80dd70010e1f2bc769eb711f1a870010e1f2b4f5b88f9019d070010e1a7a3e3a05dc3502770010e1f2adc5368f8b084d70010e1f2bb969eb71331d07
  | 7, 0, 12 => 0x10e1f2bb93a05843504d70010e1f2adc47c3a86204d70010e1f2b4f5b88f8fa9d070010e1f2b4f5b88f8e815070010e1f2b33430740b084d70010e1f2b4f47c740b086e70011561c3e5772e31a7adc7000f95d734f5b8740b080f7870fbdf2b4f5b88f8e816180010e1f2b4f5b88f8b08cb7870f95a7aec5b88f8e816180010e1f2b3e5b88f8e81617001155f2b4f5b8aad1f16170010e1f2b7f69eb711f0c470010e20f3e5718d3d1f1d070011c21334f5b88f8e81617
  | 7, 0, 13 => 0x10e1f2b4f5b88f8ae0c470010e1f2b4f49a740b08637000d3d6e23e3a047c1380f7001171f2b4f5b88b8e811f70010e1f2b4f5b8740b084570010e1a7adc47c7407f82778d30e1f2bb95b88f8e81618891105f2b4f5b88f8e816180010e1f2b4f5b89bd139d070010e1f2bb9678b70e811f70010e1f2b4f4e88f8e806a70010e1f2bb969eb71031d070010e214b4f5b8740b089770010e1f2b4f5b88f8b084270010e1f2b4f5b86a08f89770010e1f2b4f47c5845d86a7
  | 7, 0, 14 => 0x10e1f2b4f5b8690b08977000f95a7adc47c72cb080f70010e1f2b8c69eb711f19970010e1f2adc47c7408b04d70010e1f2b4f5c48f8e811f7001191f2b4f5a2a4d1f1d070010e1f2adc4e88f8e804d7000f95bfb4f5b88f8e800f70010fa1c3e569e8f8b086a70010e1f2b8c69eb711f1a870010e1f2bb35b8860e816170010e1f2b4f5b88f8e815f70010e21038c69eb111f1d070010e1f2adc47c5845d84d7000f95a7a3e3a03a83500f70010e1f2bd1772d3ce81617
  | 7, 0, 15 => 0xf956e23e3a03a82680f70010e1f2b4f5e48f8e811f70011561c3e5772d3cb086a70010e1f2bd447c740b08747001191f2b4f47c740b086d70010e1e3b4f5b88f8e802770010e1f2b4f5b88f8d316170011561c3e569eccd0c16170010e1f2b4f6248f8e816170010e1f2b8c69eb711f0cf7000d3d6e23e3b85841380f70010e1f2b4f5b88f90996170010e1f2b4f5b88f8e808170010e1f2b4f5b8a4ce802f70010e1f2b4f5d4b711f1d070010e1f2b4f5b88f8e80ea7
  | 7, 1, 0 => 0x8ab0e1f2b4f5b88f8b08ee80011aa14b435b88f8e81617870f95dcadc442740b08ea80010e1f2b4f5b88f8b087670010e1f2b7069e8f8e806a70010e1f2b4f5b87401782e70010e20f3e547c740b084d70010e1f2b4f5b88f87500570010e1f2b4f5b88f8ee10c70010e1f2bd1734d3d1f16170010e1f2b9d5b88f8ca11f70010fa1c3e55b88f8b084d70010e1f2b4f5b87404b89170010e1f2bb969eb71499d07870f95a7adc5268f8e805a80010e1f2bb569eb70e81617
  | 7, 1, 1 => 0x10e1f2b4f3a03a84b86a70010e1f2b705b88f8e804d70010e1f2b9a69eb7149a3e70010e1f2b4f47c6a0b086a70011561c3e569eb713a23e70010e1f2bdf772d3d6e16170010e1a7adc3a047c4b82770010e1f2b4f5b8868e816170010e1f2bb95b8740b082b70011561c3e5692b711f16170010e1f2b4f5b88f8b08c370011561c3e5772b70b084d70010e1f2bb969eb70e802e7000f95a7adc47c740ae00f7001171f2bad69eb70e816170010e1f2b4f5b8a4d2c9d07
  | 7, 1, 2 => 0x870f95a7aca47c740b08ea80010e2102c447c740b084d70010e1a7adc3b85844b82770011561c3e57a8add1f16170010e2033e569eb711f11f70010e1f2b4f5b872cb089770010e1f2b4f5b8a4d1f1a07001155f2b4f5b88f87500f70010e1f2b4f5b89951f1d070010e1f2b7f69eb70e809770010e1f2b4f47c5846786a78ab0e1f2b4f5b88f8b090280010e1f2b4f5b88f90396170010e1f2bd4772b70b08c470010e1f2bb95b86a0c916170010e1f2b4f5b88f8d407c7
  | 7, 1, 3 => 0x11561c3e56e0d3d6e23e7000f95a7a3e3a047c0780c70010e1f2b4f5b8740ae09770010e1f2bc9772b70ca1617870f95bb34f5b88f8e80ea8870f95a7b1b5b88f8b08ea80010e1f2adc47c5846784d7000f95a7adc47c618b080f70010e1f2b4f5b8740b091770011a9f2bae686b70e816170010e1f2bd45ecadd1f1d070010e1c634f5b88f8e802770010e1f2adc3a03a84b84d70010e1f2adc47c6a0b084d70011561c41e7cad3d1f16170010e1f2b4f5b89e0e811f7
  | 7, 1, 4 => 0x10e1f2adc47c740ab04d70011561c3e569eb707509770000021c3e576ab70e816160010e1f2b4f64eb70b08c470010e1f2b4f6208f8d416170010e1f2b4f47c7403503e7001155f2b4f5b88f8e195270011a9f2b7f686b711f1d070011561c42069eb111f16170010e20bb4f5b89f11f1d07000f95a7adc5268f8d400f7001171f2b4f5b8740b089b7000f95ea3b95b8740b080f70010e1f2b4f47c740b088e70010e1f2b4f5b8a4ce808570010e1f2b4f47c740ab06a7
  | 7, 1, 5 => 0x10e1f2b4f47c740b086770010e1f2adc47c7409804d70010e1f2adc47c7402683e70010e1f2b8c69eb711f1c070010e1f2b4f5b88f8e80e470010e1a7adc5268f86202770010e1f2b4f5b88f8da16170010e1f2bb9766b70e816170011421c3e569eb711f0ea70010e1f2b4f5ecb711f1a870010e1a7adc47c7403e02770010e1f2b9f69eb711f16170010e1f2bb95b8740b080d70010e21533c5b88f8b08c470010e1a7a3e3a05843502770010e1f2b4f47c7409806a7
  | 7, 1, 6 => 0x8ab0e1f2b4f5b88f8b08e680010e1f2b4f47c740b085870010e1f2b4f5b88e4e596170010e1f2b4f5b8a4cd409770011561c3e569eb711f1567870f95a7adc47c740b089f8000f95a7b275b8740b080f70010e1f2b4f5b88f8e996170011c1fd3db69eb711f1d070010e1f2a3e3a05dc3504d7001181f2b4f5b88f8e816170010e1f2b4f6068f8e81617870f95a7adc47c6fcb08ea80010e1f2b4f47c47c6206a70010e1f2b5b69eb70b08c470010e16e23e3a0584268277
  | 7, 1, 7 => 0x11561c34f5b88f8b082770011561c3e569eb711f13070011561c3e569eb711f03e7000d3d6e29347c7401380f7001171f2b4f5b8a4d171d070010e1f2b4f664ab11f16170010e1f2bab5b88f8e816170010e1f2b4f61ab711f0ea70010e1f2b4f5b88f8e815a70010e1f2adc47c47c6204d70010e1f2bb9678b71499d07870f95a7adc5788f8e80ea80010e1f2b5c5b88f8e816170010a99e2dc47c740b080f70010e1f2b4f5b88f8e801b70010e1f2b9d5b88f9031947
  | 7, 1, 8 => 0x10e1f2b4f5b89fd1f1d070010e1f2b4f666af8e816170011aa283e569eb711f16170011561c3e569e8f8bb86a70010e1f2b8c5b88f9011d070010e1a7af65b88f8e802770010e1f2ba069eb711f19c7000f95a7a3e3a047c3500f70010e1f2b4f5b88e4e815c70010e1f2b4f47c7407f86a70010e1f2bc969eb70cf1617000f95adb4f5b8740b080f7001121f2b4f5b88f8e814c70010e1f2b4f5b88f8e805f70010e1f2b4f5b88f8ed16170010e1ffb4f5b89f11f1d07
  | 7, 1, 9 => 0x870fe9f2b4f5b88f8e80ea80010e1f2b4f5b88f8e796170010e1f7be569eb711f1d070010e1f2bc769e8f8e806a7000f956e23e3a047c2680f7000f95a7a3e3a05849080f70010e1f2adc47c7407f84d70010e1f2b8c5b88f89a0c470010e1f2b4f5b8a4d1f1b870010e1f2b4f5b88f8e803d7870f95a7adc47c740b08f880010e1f2b9d5b8a4d1f19478d50e1f2bb95b8740b08c480010e1f2b4f5b88f8e811f70010e1f2b4f5b88f8e813c7870f95a7adc4a28f8e811f8
  | 7, 1, 10 => 0x10e1f2b4f5b88f8bf0c470010e1f2b4f5b88f8a90c470011a9f2bad5b88f8e816170010e1f2b4f5b88f8e815870010e1f2bc75b88f8e804d700110df2b4f5b88f8e814c70010e1f2b4a5b88f8b08c470010e1a7adc5267404b82770010e1f2b4f5b88f90011f70010e1f2b4f5b8abcb08d870010e1f2b4f5b8a8cb08c470010e1f2b4f5b88f8e813570010e1f2b4f5b88f8ee16170010e1f2b4f5b88f88f80570010e1f2b4f5b8740b083270010e21533c5b8740b08977
  | 7, 1, 11 => 0x10e1f2b8c69e8f8e806a7000f95a7adc546740b080f70010e1aa2dc47c740b082470010e1f2b4f5b8a75499d070010e1f2adc3a047c4b84d70011be1c3e5772b70e81617001161f2b4f5b88f8e816170010e1f2b4f648b711f1d07000f95c62dc47c7409a00f7001155f2b4f5b88f88f80f70011561c3e569eb711f0ff70010e2173e569eb711f1617870f95a7adc47c740b08c680010e1f2b4f5b8a4d3c1d070010e2033e569eb7149a3e70010e1f2b4f3a047c4b86a7
  | 7, 1, 12 => 0x10e1f2b8c5b88f8e804d7000f95a7adc2c23104b80f7000f95a7adc47c740a900f70010e1f2adc47c650b08357870f95dcb605b8740b08c480010e1f2b4f5d28f8b08b67001171f2bb35b88b8e816170010e1f2b4f5b88f86203870011561c3e578ed3d6e23e70011561c3e569eb711f0ee70010e1f2b4f64cb70e81617000f95a52dc47c740b080f70010e1f2bb95b8884e80ea70010e1f2b4f5b89e91f1d078ab0e1f2b4f5b88f8b087580010e1f2b4f5b8acd1f1617
  | 7, 1, 13 => 0x10e1f2bb969eb70e813b70010e1f2bb35b8a1d1f1d07000f95a7adc47c670b080f7870f95a7adc468740b08ea80010e1f2b4f5948f8e80ea70010e1f2b8c5b87409a09770011561c3e569eb708f89770010e1f2b4f5b8a88e816170010e20f4117cad3ce816170010e1f2b4f5889bd1f1d070010e1a7adc47c764b082770010e1f2b4f5b89991f1d070010e1f2b4f5b88f8f91d070010e1f2b4f616b711f16170011aa1c4295b88f8e81617000f95a7adc2c225c0780a7
  | 7, 1, 14 => 0x11aa1c3e575cb70e816170010e1f2b4f5b88f8d616170010e1f2b4f5b88f8d796170010e1f2a3e3a05843504d70010e1f2b4f5b8740a909770011561c3e5718d3d6e23e70010e21034f5888f8dd96170010e1f2b4f5b88f8e814970010e1f2b4f5268f86206a70010e1f2b4a5b8740b089770010e1f2bb95c6b70e816170010e1f2b4f6648f8d416170010e1f2b4f636b711f0ea7000f95a7adc47c7401c00f70010e1f2b4f47c7403e06a70011421c3e569eb711f11f7
  | 7, 1, 15 => 0x10e1f2b4f61ab711f11f7870f95a7adc47c740960ea80010e1f2b4f5b88f90710a70010e1f2bd169e8f8e816170010e1f2b4f5b88f8b080970010e1f2b4f63e8f8c68ea70010e1f2b4f430740b085370010e1f2adc5268f86204d70010e1f2b4f5b88f8fb1a870010e1f2ba969eb70e816170010e208be569eb70d416170010e1f2b5b5b8740b088f70010e1f2b4f5b88f9061a87000f95a7adc47c740b300f70010e1f2adc47c7403e04d70010e1f2b4f5b88f9031d07
  | 7, 2, 0 => 0x870f95dd3b969eb70e816180010e1f2bc7772d3d6e1a070011561c3e569eb711f07c70010e1f2b4f5b8a4ce813870010e1f2b4f5b8a4d1f1d070011561c3e569e8f8b086a70010e20a34f5b8740b089d70010e1f2b4f5b87404b83870010e1f2bb95b88dce816170010e1f2bb96e0b70e816170010e1f2ba869eb70e816170010e219c287cab70e81617000f95a7a9347c7403500f70010e1f2b4f5b8670b08977870fe9f2b4f5b88f8e801b80010e1f2b4f62ab711f1617
  | 7, 2, 1 => 0x10e1f2ae347c740b084770010e1f2b4f5b896ce816170011561c3e55b88f8b084d70010e1f2b4f5b88f8e802e7001141f2bdb69eb711f16170010e1f2b4f5b8a4d1f00578c70e1f2b4f5b88f8d416180010e1a7b3247c740b082770010e1f2b4f5da8f8e8161700118df2b4f5a28f8e81617000f956e29347c7402680f70010e1f2bb969eb715616170010e1f2b4f5b88f8df8ea70010e1f2b4f5ec8f8e806a7001165f2b4f5b88b8e816170010e1f2ba769eb70d41617
  | 7, 2, 2 => 0x10e20ebe569eb711f16170010e1a7adc47c7d8e802770010e208b4f5b8740b082770010e1f2b985b88f8ca16170010e1f2bb9738b70e816170010e1f2af65b88f8e804d70010e1f2b4f5b88f8fe1d070010e1f734f5b88f8b08bb70010e1a9b4f5b88f8e816170010e1f2bdf69eb711f16170010e1f2bb969eb714d9617870f95a7ac447c7408f8c480010e1f2b4f5b88f8e812770011561c3e569eb711f0e670010e1a7adc47c6dcb082770010e1a7adc47c6ecb08277
  | 7, 2, 3 => 0x10e1fab4f5b88f8e816170010e1f2bb969eb70750c47870f95a7adc47c6ccb08ea80010e1f2adc5267404b84d70010e1f2bb95b8a4d389d070010e1f2b8569eb711f1d07001155f2b4f5b8a4d1f00f7870f95a7adc47c740b08aa88db0e1f2bb969eb70e816180010e1f2b4f5b88f8b090b70010e1f2adc3ca740b089770010e1f2b4f5267404b86a70010e1f2adc2c23102684370010ea1c3e5772b70e816170010e1f2b4a5b88e4e816170010e1f2b4f6048f8d411f7
  | 7, 2, 4 => 0xf956e1d02c21342180f700118e1c3e569e8f8e811f70010e1f2b4f5b8a511f1d070010e1f2bb95b8884e811f70010e1f2b5647c740b086570010e1f2b4f5b8a84e816170010e214bae69eb70e816170010e1f2b4f5788f90c1d070010e1f2b4f5b899d1f1d070010e1f2b4f5b8740b084370010e1f2b4f5b8a4cd411570010e1f2b4f47c740bb06a70010e1f2bd469ec351f16170010e1d3b4f5b8740b082770011561c3e569ebd96e23e70010e1f2bc95b88f8ca1617
  | 7, 2, 5 => 0x10e1f2bd3718b711f1d07000f95dcb4f5b87407500f7870f95dcb4f5b8740b090280010e1a7b0247c7408f82770011561c3e569eb714989770010e1f2bb35b88f8e81617870f95a7adc47c740b087780010ee1c3e569e8f8e811f70010e1f2b4f5b8904e816170010e1f2b4f5b8740b083370010e1f2bb95b8650b08c470010e1f2bb969eb713a1d070010e1f2adc47c740b084e70010e1f2bb969eb70b08bb70010e1f2b4f5b89391f16170010e1f2b4f5b89651f0c47
  | 7, 2, 6 => 0x10e1f2b4f5948f8e811f70010e1f2bb968cb70e816170010e1f2b4f5b88f8e807b70010e1f834f5b88f8e80e370010e20f3e5772d3ce816170011421c3e569eb7149a3e7870f95a7adc47c740a38f280010e1f2b8c69eb711f1c9700117a1c3e569eb711f16170010fa1c3e5772d3d6e16170010e1f2bd4772adce816170010e1f2bb960cb70e816170010e1f2bdd69eb711f16170010e214b7f69eb711f1d070010e1f2b7169eb711f1d07870f95a7adc47c740928c48
  | 7, 2, 7 => 0x1191f2b4f5a28f8d416178d51561c3e569eb711f11f8870f95a7adc47c740980fc80010e1a7adc5267408a8277000f95dcadc3a0650b080f70010e1f2b4f5b8a451c9d070010e1f2b4f5b88f86208570010e1f2b4f5b88f90516170010e1f2bb96e0d3d6e1d070010e1f2b4f636b711f11f7870f95dcb4f5b8740b08e58000f95a7adc4b28f8e800f7870f95a7adc47c7b0e816180010e1f2b4f5b88f8f70d970011c1edb4f5b88f8b08c47000f95a7adc45c740b08037
  | 7, 2, 8 => 0x10e1f2b91718b711f1d070010e1f2b4f5b8aa9499d070010e1f2b4f47c740bb91f7870f95a7adc47c740b08f280010e1f2b4f63e8f8c691f70010e1f2b8c69ecc91f1d07001171f2b4f5b8ab11716170010e1f2b4f61ab7149a3e70010e1f2bb969eb70d416170011561c3e569eb711f1577870f95a7adc47c6a0b085a80010e1f2bae6fed3d6e1d070010e2103b969eb10e816170010e1f2b7b5b88f8e816170010e1f2b4f5b8740a709770010e1f2b4f5b86a0b082f7
  | 7, 2, 9 => 0x10e1f2b6469eb711f1a87001191f2b4f5a28f8e815670010e1f2b4f5ae8f8b08c47000f95a7adc47c7404280f7870f95a7adc47c5847500a80010e1f2b4f5b8964e809770010e208be5718d3d6e1d070010e1f2b4f47c740b085470010e1f2b4f5b8740b08dc70010e1f2b4f5b88d0e80ea70010e1f2b4f5b8ac4e816170010e1f2b645b88f8e80e070010e1f2b8c69eb711f1b770010e1f2bb969eb70b08cf70010e1f2b8c69eb711f1bb70010e1f2b4f494740b086a7
  | 7, 2, 10 => 0x10e1f2b4f47c6ecb086a7001191a7ad147c740b082770010e1f2ba25b88f8e8161787104da7adc47c740b08ea8870f95c634f5b88f8ce0ea80010e1f2bb969eb70e81567001021a7adc47c6a0b080f70010e1f2b4f5b8a7d1f16170010e1f2b4f5b8658b089770010e1f2b4f5b88f8df91f70010e20a34f5b889ce80ea70010e1f2b4f5b8ab143a3e70010e1a7adc47c740b081670010e1f2b4f5b88f8fa1a870010e1f2b4f5b89bd1f1a870010e1f2b4f5888f8e81477
  | 7, 2, 11 => 0xf95a7ad747c740b080f70010e1f2b4f47c7408f85a70010e1dcb4f5b8740b082770010e1f2b4f47c7d8e806a70010e1f2b3247c740b084d70010e208be569e740b086a70010e1f2b4f5b88f8e595c70010e1f2bb969eb70e813070010e1f2b4f5b88f8e808670010e1f2ba7718d3d6e1d070010e1f2bb969eb70e803e70011c1edb4f5b8740b089770010e1f2b9e69eb711f1d070010e1a7adc3a05841782770011921c3e569e8f8d411f70010e1f2b4f47c6dcb086a7
  | 7, 2, 12 => 0x10e20434f5b86a0b089770010e1f2bb969eb708f8c470010e1f2b4f5b88f8f516170010e1f2bb969eb70e09617870f95ea3b974ab70e816180010e1f2adc47c7d8e804d70010e208be55b8740b084d70010e1f2bb969e740bb86a70010e1f2b4f5b87404b88578c50e1f2bb969eb70e816180010e1f2adc47c6dcb084d70010e1f2adc47c6ecb084d7000f95a7adc55e614b080f70000021c3e5772dc16e1d068d50e1f2bb95b8740b08ea80010e1f2bd4772b70d21617
  | 7, 2, 13 => 0x10e1f2b4f5ae740b089770010e1f2b4f5b88f8eb96178ab0e1f2b4f5b88f8a90ea80010e2123e569e8f8e816170010e1f2b4f5b8a611f16170011561c3e569ecc91f16170010e1f2ba769e740b086a70010e1f2bb96a8b70e816170010e1f2b4f5b88f8b082870010e1efb4f5b8b111f16170010e1f2b8c69eb411f1d070010e1f2bb95b8a4d109d070010e1a7adc4de8f8e802770010e1f2b8c6c8b711f1d070010e1b234f5b88f8e802770010e1cd34f5b88f8b08277
  | 7, 2, 14 => 0xf95dcb4f5b87408f80f70010e1f2b4f594a4d1f1d070010e1f2bb969eb70e80ff7001155f2b4f5b88f8e18ea70010e1f2ac547c740b084d70010e1f2b4f5b88f8e813b70010e1f2b4f66e9891f1d070010e1f2b4f5b88f8e810d70011561c3e569eb711f1f670011561c4117cad3d6e16170010e1f2ba75b8740b084d70010e1f2b4f5b89491f1d07870f95a7adc47c7408f8a58870f95a7a3e3a047c750dd80011921c34f47c7408f82770010e1f2b4f47c740b08487
  | 7, 2, 15 => 0x10e1f2b4f612b711f16178d50e1f2bb95b8b10e816180011c1edb4f5b88e4e816170010e1f2b4f5b8ac91f1d07870f95dcb605b88f8e816180010e1f2b4f636b7149a3e70010e1f2bc769eb70e802f7000d3d6e23e3505841380f7001171f2b4f5b88b8d416170010e1f2bd469eaf11f1d070010e1f2b4f5b88f8d98ea78d30e1f2b4f5b88f8e811f80010e1f2bb9678b70d41617870ffda7adc47c7409f8ea8870f95a7adc47c6a08f8c480010e1f2b4f5b88f8ff9617
  | 7, 3, 0 => 0x10e1f2b4f63a8f8e811f70010e1f2b4f5b89891f0c470010e1f2b4f5b8a1d1f1a870010e1f2b4f5b88f8e896170010e1f2b4f5b8a991f16170010e1f2b4f63ea4d1f18d70010e1f2adc47c6a8b084d70010e1f2bb969ebdd6e1d070010e1f2b4f5267408a86a70010e20f4067cad3d1f16170010e1f2b4f5b88f8d41777870f95a7adc47c690b08c480011561c3e574ed3d6e16170011c2143db5b88f8e816170010e1f2b0247c7408f84d70010e1f2bc7772d3d6e1d07
  | 7, 3, 1 => 0x871051f2b7069eb711f1d080010e1f2b8c69eb70e802f70010e1f2b4f5b8ab11f16170010e1f2b6569eb711f1d070010e1a7adc3505844b82770010e1f2b4f5b88d0e811f7870f95a7adc47c740b08d480011561c3e569ec091f11f7001191f2b8c69eb451f1d070010e1f2b4f5b88f86e8c470010e1f2bc769eb711f1a070010e1f2adc5267408a84d78ab0e20a3e5772d3d6e16180010e1f2b4f5b88d4e816170010e1f2b4f5b88f8b088b70010e1f2bb95b8808e81617
  | 7, 3, 2 => 0x8710a1f2adc47c740b08ea80010e1f2b4f5b89e0d416170010e1f2b4f5b8a6d1f1617870f95d1adc47c740b08ea80010e1f2b4f5ae8e4e816170010e2083e569eb711f1617001171a7adc45c740b082770010e1f2b4f5b88f8e810f70010e1f2b4f5b8a4d1f1bf70010e1f2bb9718d3d6e1d07870f95c634f5b88f8e805a80010e214b4a5b88f8e81617870f95a7adc472740b08ea80010e1f2b665b88f8e811f70010e1f2b4f5b88f8b081970010e1dcb3c5b8740b08277
  | 7, 3, 3 => 0x10e1f2bc475cd3d6e1d070010e1ceadc47c650b082770010e1f2b4f5b8a591f16170010e1f2bb7694b70e81617870f95a7adc47c7b4b08ea80010e1f2b9a718d3d6e23e70010e1f2b4f5b88f8e80f270010e1a7adc47c740bb8277000f95a7adc47c7406e80f70011561c3e569eb714991570010e1f2b4f5b89811f1d070010e1f2b4f5b88f8d415170010e1a7adc47c7408602770010e20a34f5b889ce811f7000f95a7adc4c48f8e800f70011921c3e57a8ee4e81617
  | 7, 3, 4 => 0x10e1f2b4f5b88f8b080670010e1f2bb969eb70e807c70010e1f2b4f6248f8b08c470010e1f2b4f5b88f8df16170010e1a7adc44e740b081570010e1f2b4f5b88f87500a70010e1f2bb969e740b086a70010e1f2b4f5b88f8750c470010e1f2b4f666860e816170010e1f2b4f5b88f8e817970010e1f2b8c69eb711f1a070010e1a7adc50e8f8e802770010e1f5be569eb70e816170010e1f2b4f5f88f8e811f70010e1f2b4f3a05843502f70010e1f2b4f5b88f8e816a7
  | 7, 3, 5 => 0x10e20334f5b88f8b082770010e1f2b4f5b88f8ca15270010e1f2b9269eb711f16170010e1f2b4f5b88f8b08bb70010e1f2b495b88f8e816170010e209b4f5b88f8e80ea70010e1f2bb95b8740b084d70010e1f2b4f5b8988e809770010e1f2b4f5b8964e807c70010e1f2b4f5b88f8e813a70010e1f2b4f5b88f90090a7870f95a7adc47c740b088280010e1f2adc3a05842682f70010e1f2bb969eb71498c47870f95a7ac447c7408f8ea8001191f2ad147c740b084d7
  | 7, 3, 6 => 0x10e1f2b4f5b88f8d41477000f95a7adc47c7407500f70010e1f2bc7772cf16e1d07870f95a7adc47c740b090280010e21034f5888f8e81477000f95c634f5b88f8d400f70010e1f2b4f5b87406e89770010e1f2b4a5b88f8e596170010e1f2adc3be5842684370010e1f2b4f4de8f8e806a70010e1f2b4f5b88f8e811670010e1a7adc4f0740b082770010e1f2b4f614b711f16170010e1f2b4f5b89d11f1d070010e1f2b6469e8f8e806a70010e1f2b9a69e8f8b086a7
  | 7, 3, 7 => 0x11921c3e576ab70e816170010e1f2b645b88f8e804d70010e20f3e569e8f8e816170010e1f2b4f5b88f8e80df70010e1f2b9a5b88f8b084d7870f95ea3b95b8740b08c480010e1f2b8c5e6b711f1d070011aa1c3e5772b70e80ea70011922abe569eb451f16170010fa1c3e569eb711f16170010e1f2bd456e8f8e81617000f95a7b1247c740b080f7000f95a7adc47c84cb080f70010e1f2b4f5b88f8ff1d070010e21534a5b88f8e81617870f95a7adc5268f8e80a58
  | 7, 3, 8 => 0x10e1f2b4f6308f8e816170010e1f2b4f5b88f8d991f70010e20a3e5746b70e816170010e1f2b4a5b88f8e815c7001155f2b4f5b88f8e191f70011561c3e5772d3d6e16178ab0e1f2b4f5b88f8b085a80010e1c634f5b88f86202770010e1f2bbf772d3d6e1d070010e1f2b4f672b711f16170010e1f2bb95b88f8d21617000f95dcb4f5b8a4ce800f70010e1f2b3e5b8740b089770010e1f2adc4de8f8e804d70011561c3e569eb70b082f70010e1f534f47c740b08667
  | 7, 3, 9 => 0x10e1a7adc48a740b082070010e1f2b4f5b88f8cc96170010e1f2bb9718cf16e1d070010e1f2b675b88f8ca16170010e1f2b4f5b87407509770011561c3e569eb7137a3e70010e1f2b4f5b88f8d416170011561c3e56c8d3d6e23e70010e1f2b4f5b88f8e817070010e21034f5888f8e816170010e1f2b8c69eb70d40977000f95a7a3e3505843500f70011c21c41169eb70e816170011921c3e547c7408f84d70010e1f2b7069eb711f1d070010e1f2bb969ebd96e1d07
  | 7, 3, 10 => 0x11922ac387cad3d1f11f70010e1f2b4f5b8a4d1a1d070010e1f2b4f5b88f9021d070010e1f2b5569e8f8e816170010e1f2adc47c7402684670010e1a7adc47c740a38277870f95a7b275b8740b08c480010e1a7a3e2c2310350277000e31a7adc47c7401380f7001171f2b8c69eb71171d070010e1f2b4f5b88f8b08cf7000f956e23e3505842680f70011461c3e569eb711f16170010e1f2b4f5b88f8ec16170010e1f2b4f624740b089770010e1f2b4f5b884cb08977
  | 7, 3, 11 => 0x10e1f2bb95b8740b08a170010e1f2b4f664860e816170011a9f2b435b88f8e80ea70010e20a34f5b8a4d139d070010e1f2b4f5b89511f1d070010e1f2bb9678740b086a70010e1f2bd4772af8e81617870f95a7adc47c740b08e680010e1f2b4f5b89cd1f1d070010e1f2b4f5b88f8e815670010e1f2b9d718b711f19470010e1f2b4f3505844b86a70010e16e23e2c23102682770010e1f2b9469eb711f16170010e1f2b4f5b88f8850a570010e1f2adc47c3102683e7
  | 7, 3, 12 => 0x10e1f2bb269eb70e81617000f95a7ade47c740b080c70010e1a7adc47c740b082770010e1f2b4f5b88f8b08ca70010e1f2b4f5b88f4e816170010e1a7adc47c7409102770010e1f2b4f6328f8c696170010e1f2b4f5b88f8e813070010e1c634f5b87404b82770010e1f2adc3505844b84d70010e1f2b4f5b88f8e803e700112df2b4f5b88f8e816170010e1f2b5c5b88f8b08c47000f95dcadc3a05840780d7000d3d1f1d02c21a81380f7001171f2b4f45c740b086a7
  | 7, 3, 13 => 0x10e1f2b4f50e8f8e806a70010e5a7adc47c740b082670010e1f2bb95b8740b085270010e1f2b9d47c650b086a70010e1f2b4f5b88f8e80fd70010e1f2b8c69eb713c1d070010e1a7adc47c5841380570010e1f2bb95b8650c696170010e1f2b4f47c740bb86a70010e2033e5718d3d6e23e7001121f2b4f5b88f8a60c470010e1f2b4f5b88f8e81627000b711f1d02c21341380f7001171f2adc45c740b084d7000f956e23e3a01341f00f70010e1f2b4f5b88f8e81417
  | 7, 3, 14 => 0x11561c3e5772cf16e16170010e1a79d02c225c3502770010e1f2adc47c740b081278ab0e1f2b4f5b88f88f8c480010e2143e55b88f8e80ea70010e1f2ba35b88f8e80ea70010e1f2b4f5b88f8d096170010e1f2adc47c740bb84d70010e1f2b4f5b88f88f80a7870f95a7ae75b88f8e816180010e1f2b4f5b88e4e80ea70010e1f2b4f5b88f8b08047870f95a7adc4fc8f8e80ea80010e1f2b4f5b88f88f8c470010e1f2b4f5b88f8e813970010e1f2b4f5b88f8e09617
  | 7, 3, 15 => 0x10e1f2b4f5b88f8f68ea70010e1f2b4f5b88f8cc11f70010e1f2b4f5b88f8e016170010e2033e569e8f8b086a70010e1f2bd3772b70e816170010e1f2adc3a025c2683e70010e1f2b70678b711f1d070010e20a34f5b88e4e81617001155a7adc47c5841380f70011722abe569eb711716170010e1f2b5a69eb70e816170010e209b4f5b88f8e811f70010e1f2b4f588af11f1d070010e200b4f5b88f8d416170010e1f2adc50e8f8e804d70010e1f2bd461aadd1f1617
  | 7, 4, 0 => 0x11561c3e569eb7143a3e7870f95a7adc47c7d8e80af8870f95bfb4f5b88f8e803a80010e1f2b4f5b88f8ca96170010e1f2adc4f0740b084d70010e2033e55b88f8b084d7001155f2b4f5b8a4d1f1c370010e1f2b8c69eb711f1de70010e1f2b4f5b88f8e812b70011aa1c3e5772b70e811f70011561c3e569eb711f17770010e1f2bc169eb711f1d07000f95a7adc47c7408f80f70010e1f2b4f5b88f8e80ff70010e16e1d02c225c2682770010e1f2b4f4f0740b086a7
  | 7, 4, 1 => 0x10e1f2b5b5b8740b082f70010e1f2b4f5eeb711f1d070010e1f2bb969ecc8e81617001121f2b4f5b8740a60977870f95a7adc47c740be16180010e1a7adc47c7409f81a70011561c34f5b85844b8277870f95a7adc50e8f8e807d80010e1f2bb95b8740e416170010e1f2b8c69e8f86206a70010e1f2bc769eb70e813870010e1f2bc769eb711f1d070010e1f2b4f5b88f8e80ee7000f95a7adc47c770b080f70010e1f2b4f5b88f8e808270010e1f2b4f5b8a4d1f1b37
  | 7, 4, 2 => 0x10e1f2bb969eb70fb1d070010e1f2bb95b89d1109d070011561c3e569eb713c16170010e1f2b4f5b87408f89770010e1f2bb96b6b70e816178710a5a7adc47c740b08ea80010e1f2b4f47c6acb086a7870f95a7adc47c6a08f8ea80010e1f2b4f5b89991f0c470010e1f2bb969eb70db96170010e1f2bb969eb70dd96170010e1f2b4f5b8740b085570010e1f2b9669eb711f16170010e1f2bb9722b70e816170011421c34f5b88f8b082770010e1f2b8c5b88f86204d7
  | 7, 4, 3 => 0x10e1a7b0d5b88f8b08277000f95c62dc47c7402680f70010e1f2b8c5b88f8ce1347870f95a7adc47c690b08ea80010e1f2b8c69eb711f1d070011c1edb4f5b88f8e596170010e1f2b4f5b87409a89770010e1f2b4f47c7408f87070010e1f2b4f47c740a386a70010e1f2b4f5b8770b089770010e1f2b4f5b88f8ce14c70010e1f2b4f5b8740b08b57000f95c634f47c7403500f70010e1f2b4f47c7408f866700113a1c3e5718d3d6e23e70010e1f2b4f496740b086a7
  | 7, 4, 4 => 0x10e1f2b4f5b89851f1d070010e1f2bd169e8f8b08c478c70e1f2bb969eb70e816180011c1edb4f5b88f8e815c70011a9f2b435b88f8e811f70010e1f2b4f5b88f8e816570010e1f2bb95b8740b08d370010e1f2b8a69eb711f1d07870f95d734f5b8740b08ea80010e1f2b8c69eb711f00570010e1f2adc47c740a384d70010e1f2b4f5b88f9030c470010e1f2b4f5b88f8b088c70010e209b4f5b889ce81617000f95a7adc4cc8f8e800f70010e1f2a3e2c23103504d7
  | 7, 4, 5 => 0x10e1f2b4f5b8a4d1f0c47000f951f1d02c21a82680f70010e1f2bb969ec08e811f70010e1f2bd464eb70e81617870f95bfb4f5b88f8e80ea80010e20c3e569eb711f16170010e1f2b4f56e9891f1d07001155f2b8c69eb711f00f70010e1f2b4f63eb711f15270010e1f2bb95b8740c916170010e1f2b4f5b88f8e807c70010e1a7ae147c740b082770010e1f2b4f47c740b086a70010e1f2bb95b8884d41617870f95ec3b969eb70e816180010e1f2b8c69e7404b86a7
  | 7, 4, 6 => 0xf95a7adc47c5840780970010e1f2b4f5b88e4e811f70010e1f2b4f5b88f8e80e670010e1f2b4f5b8998e809770010e1f2adc47c740b084d70010e1f2b4f5b88f8e80ec70010e1f2b4f5b88f8e812e70010e1f2b8c5b87404b84d70010e1f2b4f5ae8f8e596170010e1f2b4f47c5843500570010e1f2b4f5b88e8e816170010e1f2b4f5b8a4d1f00a70010e1f2b4f5b8740b08177000f95a7adc47c818e800f70011561c3e569eb711f1477870f95a7adc47c72cb08ea8
  | 7, 4, 7 => 0x10e1f2b4f47c740bb85e70010e1f2b4f5ae8f8e815c70010e1f2baa69eb70e816170010e1f2adc450740b084d7870f95a7adc47c740ae0ea80010e1f2b4f5b89bd0c1d070010e2143e55b88f8e811f70010e1f2adc47c5842680570010e1f2b4f5948f8d416170010e1f2adc47c740a684d70010e209b4f5b8a4d1f1d070010e1f2ba35b88f8e811f70010e1f2b4f5b88f8ce03870010e19e2dc47c740b081070010e1f2b4f5b8a00e81617000f95e8b4f47c740b080f7
  | 7, 4, 8 => 0x1171f2b4f6648b8e816170010e1f2b4f5b86b0b089770010e1f29d02c225c3504d70010e1f2b4f6208f8e816170011561c3e569eb711f16170011aa1c3e5772b71499d070010e1f2bbf69eb711f1d070011561c3e5718d3d6e09770010e1f2b4f5b88f9079617000f95a7adc5268f8e800f70010e1f2b4f5b8a111f1d07870f95dcba569eb70e811f8000f99a7adc47c740b080e7001155f2b4f47c5843500f70010e1f2b7669eb711f1a870010e1f2b4f5b895d1f1d07
  | 7, 4, 9 => 0x870f95a7adc47c740b08f980010e1f2b4f5b8740b08997000f95a7ad147c740b080270010e1f2b4f5b88f8e808770010e1f2b4f5b88f8d916170010e1f2b4f5b85846204370010e1f2bd169e740b089770010e1f2b4d5b88f8e81617000f95efb4f5b88f8b080f7871051a7adc44e740b089780010e1f2b4f5ecb711f1d07001155f2adc47c5842680f70010e1f2b4f5b8798e816170011421c3e5718d3d6e23e70010e1dcadc442740b082770010e1f2b4f5b8818e80977
  | 7, 4, 10 => 0x1191f2bb969eb44e816170010e1a7b1b5b88f8b082770011421c3e569e8f8b086a70010e1f2bb35b88f8b08c470010e1f2b8c69ec356e23e70010e1f2b5b69eb70cb1617001121fcbe569eb711f1d070010e1f2b4f5b8a4ce80977870f95a7adc5268f8d40ea80011561c3e569e5844b86a70010e1a7aca47c740b08277870f95a7adc47c740b08c280010e1f2b4f664a1d1f1d07000f95a7adc47c5848580f70010e1f2b4f6049891f1d07870f95ea3b95b8740b08ea8
  | 7, 4, 11 => 0x10e20f3fa7cad3d1f1d070011421c3e55b88f8b084d70010e1f2b4f5e28f8e816170010e1f2b4f5b89b4e811f70010e1f2bdf69eb70b089770011a9f2bd16868f8e816170010e1f2b4f5b8ac11f1d070010e1f2b4f5b8af11f1a87870f95dcb4f5b8740b085a8000f95a7adc3a05842180f70010e20a3e069eb70e816170011561c3e55b85844b84d70010e1f2ba35b89991f1d070010e1f2b4f670b70e81617870f95dcadc3a0650b08c480010e1bb34f5b88f8e80277
  | 7, 4, 12 => 0x10e1f2bc7772b71109d070010e1f2b4f5b88fce81617870f95a7b275b8740b08ea80010e1f2b8c702d3d6e23e70010e1f2b4f5b88f8e516170010e208c067cad3d6e1617000f95a7adc482740b080f7001191f2bcf69e8f8e816170010e1a92dc47c740b082770010e1f2b5b69eb70e808570010e1f2b4f6248f8c696170010e1a7b1f47c634b082770010e1f2bd457c8f8e816170010e1f2b4f5b88f8e817670010e209bb35b88f8e816170010e20134f5b88f8d41617
  | 7, 4, 13 => 0x10e1f2bb95b8740b084970010e1f2bb969eb70d016170010e1f2b4f5b88f8d896170010e214b4f5b88f8e80ea70010e1f2b4f5c8b70e816170010e1f2bbe772d3d6e1d070010e1f2b4f47c7408f80270010e1f2bb969eb71379d070010e1f2b4f5b8a3d1f1d070010e1f2b4f5b88f8e815770010e1f2bb96c8d3d6e1d070010e1f2bb9734d3d6e1617870f95a7adc47c7406208580010e1f2b4f61a8f8b086a70011a9f2b435b8a4d1f1d07000f95d9adc47c740b080f7
  | 7, 4, 14 => 0x10e1f2ba35b8a4d1f1d070010e1a7adc47c770b081e70010e1f2b4f47c634b085670010e1f2b4f5b8a4d1c9d070010e1f2b4f6248f8d21617870f95a7adc47c6a0b08a580010e1a7adc5788f8e802770010e1f2adc47c740b083470010e1f2b4f5b88f8d20ea7870f95a7adc47c740b08f380011921c3e5772d3ce811f70010e1f2adc492740b084370010e1a7adc47c6fcb082770010e1f2b0d5b88f8b084d70010e1fd3e569eb711f1a870010e1f2b4f5b88f8ec9617
  | 7, 4, 15 => 0x10e1f2b4f61abd96e23e70010e20f3e569e8f8e814570010e1f2adc47c740b083170010e1f2b4f5b88f8dd94770010e1f2b695b88f8e816170010e1f2b4f5b88f8e496170010e1f2b4f47c790b08607870f95b034f5b88f8e811f80010e1f2b4f5b8964e80db70010e1f2b4f5b88f8e812870010e2143e55b8a4d1f1d070010e1f2bb9718b71109d070010e1f2bae69eb70e80ea7000f95dcb4f5b86a0b080f70011c1edb4a5b88f8e816170010e1f2bb35b8740b08977
  | 7, 5, 0 => 0x10e1f2b975b88f8d416170010e1f2b4f5b88f90a10470010e1f2bb9442740b086a70010e1f2adc47c780b084d70010e1fbb4f5b88f8e816170010e1a7adc47c7707502770010e1f2b4f5b88f8e80ab7870f95c62dc47c7409a0ea88ab0e1f2b4f5b88f88f8ea80010e1f2b8c69eb291f1d070010e1f2b4f5b88f8e58ea70010e1f2b4f5b83104b88570010e1fd34f5b88f8e802770010e1f2b505b88f8e816170010e1dcb4f5b85846202770010e1f2b4f5b8928e81617
  | 7, 5, 1 => 0x10e1f2b4f5b88f8dd961700117207be569eb70e816170010e1f2b4f5b88d0d416170010e1f2b4a5ae8f8e816170010f61c3e569eb711f16170010e1f2adc3a05b42684370010e1f2b4f66cc9d6e1d070010e1f2b705b8add1f1d07870f95dcb4f5b87408f8c48870f95a52dc47c740b08ea80010e1f2b4f6648f8e816170010e1f2bb969eb091f1d070010e1f2b4f6088f8e81617870f95a7adc546740b08ea80010e2153e35b88f8e816170010e1f2b8c69ec6d6e23e7
  | 7, 5, 2 => 0x10e1f2adc47c740b08a370010e1f2b4f5b88f90a152700119e1c3e569eb711f1527000f95a7adc3a025c4280f70010e1f2b4f5b88f8fb1d070010e208be569eb70e816170010e1f2b4f5b88f9061d070010e213be569eb711f16170010e206b4f5b88f8e816170010e1f2b4f5b8a4ce810270010e1f2b4f5b88f8e817d7000ee5a7adc3a05841380f7870f95a7adc47c740a90ea80010e1f2b4f5b88f8db96170011921c3e569e9891f1d070010e1f2b4f5b89d51f1d07
  | 7, 5, 3 => 0x870f95a7adc47c670b08ea80011b9f2bad69eb70e816170010e1f2bb973ab70ca16170010e1f2b7669e8f8e806a70010e1f2b4f6368f8b086a70010e1f2bb969eb70e81777870f95a7adc47c740bb85a80010e20a34f5b889cd416170010e1f2b4f5b88f89d8c470010e1f2bcc772b70e816170010e215be569eb711f1d070010e1f2b4f5b88f8e696170010e1f2b4f63eaf51f16170010e1f2b4f5b8740bd08570010e1f2b8c69ec7d1f18d70010e1f2b7a69eb711f1d07
  | 7, 5, 4 => 0x10e1f2bc7772d3d6e0c470010e1f2b4f5b88f8e817b70011721c3e5766b70e816170010e1f2b4f5b88f8d412c70010e1f2b685b88f8e816170011561c3e5772b711096170010e1f2b4f650b711f1d070010e1f2b4f5b88d0e815670010e1f2aca47c740b084d70010e1f2b4f5b88f8e807d70010e1f2bb969eb71439d0787104da7adc47c740b08978870f95a7adc47c740b08c780010e1f2bc75b89c51f1d070010e1f2b4f5b88f8b08be70010e1f2bb970cb70e81617
  | 7, 5, 5 => 0x10e214b4f5b88f8e811f70010e216b7369eb711f1d078b70e1f2bb969eb70e816180010e2033e5772d3d6e1617870f95a7adc47c740b08a88000f95a7adc47c7409d80f70010e1f2b4f5b88f8ee96170010e1a7adc468740b082770010e1f2bb9646b70e816170010e1f2bd46908f8e816170010e1f2b4f58a8f8e816170010e1f2bd4772b70e80ea70010e1f2ba769eb70e816170010e1f2b765b88f8e804d70010e1f2b8c69eb711f1bf70010e1f2b1b5b88f8b084d7
  | 7, 5, 6 => 0x10e1f2b4f5b88f8d51617001155f2b4f5b88f90896170010e1f2b4f47c6fcb086a7000f95e3bb969eb70e800f70011561c3e56ecd3d6e23e70010e1f2b4f5a08f8e816170010e1f2b8c5b89c51f1d070010e1f2b4f5b89a8e816170010e1f2adc47c86ce816170010e1f2bb969eaf8e811f70010e1f2b4f6048f8e811f70010e1f2b4f5b88f8e803c7870f95a7adc4c48f8e80c480011521c3e569eb711f16170011561c3e569eb291f16170010e1f2b1f47c634b084d7
  | 7, 5, 7 => 0x10e1f2b4f5b8aa11f16170010e1f2b4f6028f8e811f7870f95b034f5b8a4d1f1d080010e1f2b4f5b88f8fb91f70010e209b4f5b8ab11f16170010e1f2adc47c6fcb084d70010e1f2b4f5b8a091f1d070010e1f2b4f5948f8e810a70010e1f2b4f64eb70e80ea70010e1f2b4f5788f8e806a70011561c3e569eb711f15470010e1a7adc47c7409602770010e1f2b4f5b88f90a18970010e1f2b4f5b88f8d211f70010e1f2b7969eb711f1d070010e1f2bb9718d3d6e0c47
  | 7, 5, 8 => 0x8ab0e1f2b4f5b8a4d1f0ea8000f95dcb8c69eb70e800f70010e1f2b4f666860b08c470010e1f2b5b69eb70e80ea70010e1f2b4f5ae8f8e811e7000f95a7adc5588f8b080f7870f95c634f5b88f8e80a580010e1f2adc5788f8e804d70010e1f2b4f5b88f8d412970010e1f2b7469eb711f1d07870f95a7adc47c740b08fc80010e1f2bae69eb70e811f70010e1f2bb969eb71049d070010e21533c5b88f8e80ea70010e1f2b4f5b8a4ce811570010e1f2b4f5b87409d8977
  | 7, 5, 9 => 0x10e1f2b4f5b88f8e808870011561c3e569eb715e23e70010e1f2bb95b85846204d70010e1f2b4f5b893ce81617870f95dcb4f5b8a4ce80c480010e1f2b4f5b88f8b081f70010e1a7adc47c7708f82770010e1fd3e569e8f8e806a7870f95a7adc47c740b08af8870f95a7b1247c740b08c480010e1f2b4f5b88f8e591f70010e1f2bb93a05843506570010e1f2bb969ec3d6e16170010e1f2bb969eb70e81477000f95a7adc5368f8b080f70010e1f2bb969e5846206a7
  | 7, 5, 10 => 0x10e1f2b4f68cb711f1527000f95a7adc47c3a80780a7000f95dcb4f3a05843500f7000f95a7adc47c3a86200f70010e1f2b4f5b8974d416170010e1f2b4f5b8ab0b08977000f95a7b33430740b080f7001191f2b4f5a28f8e816178830e1f2b4f5b88f8e811f80011561c3e569eb711b1617870f95ceb605b88f8e816180010e1f2ab747c740b082b7001155a7adc47c70cb08277001171f2b4f5b8a1d171d070010e1fd3e55b88f8e804d70010e1f2b4f5b89d11f0c47
  | 7, 5, 11 => 0x10e1f2b4f5b877cb08437000f95a7adc47c5845d80f7000f95dcadc3a05842680f70010e1f2b8c69eb711a1d070010e1f2b8e5b88f8e816170010e1f2b4f5b8a6cb089770010e1f2bb969eb70e81617870f95a7adc47c740b085a8870f95dcb4f5b8944e816180010e1f2b4f5b8740878977870f95a7adc47c7408f8ac80010e20f3e569e8f8b08c470010e1f2bd456e8f8b08c47870f95a7adc47c6b8b08ea80010e1a7adc47c6ccb082770010e1f2b4f5b8740b082f7
  | 7, 5, 12 => 0x10e1f2b4f5b88f8fa1d070010e1f2bbe69eb711f1d070010e1f2b4f5b89bd1f1d070010e1f2b6469eb711f1d070010e1f2b9a69eb711f16170011561c3e569eb711f11d70010e1f2b4f624a8ce816170010e1f2b4a5b88f8e80ea70010e214bd169e8f8e816170010e1f2b4f5b8a8ce80ea70010e1f2adc45e740b084d70011561c3fa7cad3d6e23e70010e1f2b7069eb711f0c47000f95a7adc4e88f8e800f70010e1f2bb969eb70b080570010e1f2b4f5948f8e813f7
  | 7, 5, 13 => 0x10e1f2b7069eb711f19870010e214b4f5b8a4d1f1d070010e1f2bd4772b70e811f70010e1f2b4f5b83a86209770010e1f2b4f5b88f8d016178ab0e1f2b4f5b88f8b08a58001079f2b4f47c740b080f70010e1f2b4f5b8740bc89770010e1f2b4f5b88f90995270010e1f2b4f5b8740b086470010f9f2b4f5b88f8b080f7000f95ea2b747c740b080f7870f95dcadc3a0650b08ea80010e20a38c69eb71139d070010e21034f5888f8b08c47870f95a7adc4b08f8e81618
  | 7, 5, 14 => 0x10e1a7ae047c740b082770010e1fb34f5888f8e816170010e1f2b4f5b88f8ce0ea70010e1f2b4f5b85845d8977870f95dcb4f5b8740b081880011c1edb4f5ae8f8e81617000f95b834f5b88f8e800f70010e1f2b4f668b711f1d070010e209b4f5b88f8d416170011921c3e569e8f8e811f70010e1f2b6e5b88f8e816178ab0e1f2b4f5b88f8a90ee80010e1f2bb9682b70e816170010e1f2b4f5b89e51f1d070010e1f2b4f468740b086a7001155f2bb969eb70b080f7
  | 7, 5, 15 => 0x10e1f2bd456e740b089770011aa1c3e5772b70d416170010e1f2b4f5b8740b08447000f95a7adc3a03a84b80f70010e1f2b4f5b8740b082170010e1f2b4f5b88f8ab0c47000f95a7adc47c6a0b080f70011aa133e55b88f8e816170010e20a34f44e740b086a70010e1f2b4f5b8a4d1f1a47001081a7ac447c740b080f7870f95a7adc47c7407508580010e1f2adc468740b084d70010e1f2b4f5b89d0e809770010e1a7adc47c76cb082770010e1f2bd175cd3ce81617
  | 7, 6, 0 => 0x10e1f2ba35b8a6d1f16170010e1f2b7869eb711f1d070010e1f2b4f5b88f8980c470010e1f2bd16fed3d1f1d070010e1f2bb96248f8e816170010e20a2dc44e740b084d70010e1f2b4f5b88f86203e70010e1f2b4f64eb70e811f700116a1c3e5772b70e816170010e1f2b4f47c7409606a70010e1f2b9b69eb711f16170010e1f2bae69eb71499d070010e1f2b4f5b88f8e804670010e20f3e569e740b08977000f95a7adc47c5846780f70010fa1c3e569eb70b08977
  | 7, 6, 1 => 0xf95a7adc47c740ab00f70011561c3e569eb714423e7870f95a7ad747c740b08ea800115602be569eb711f16170010e1f234f5b88f8e816170010e1f2b4f47c5dc6206a70010e1f2adc47c7409604d70010e1f2b8c68ab711f1d070010e1f2b4f5b8aa8c296170011561c3e569eb711a16170011421c3e5772d3d6e16170010e1f2b7069eb70e809770010e1f2b4f47c740b081470010e1a7adc47c5841380a70010e1a7adc47c5846202770010e21533c5b88f8e811f7
  | 7, 6, 2 => 0x11561c41469eb711396170010e1f2b4f59a8f8e811f70010e1f2ba3666860e81617870f95a7adc47c7408f8c48870f95a7adc47c740b089e80010e1f2b8c69eb711f1b370010e1a7adc486740b082770010e1a7adc5268f8ee02770010e1f2b4f5b86a0b089770010e1f2b3c5b8740b082f70010e1f2b4f5b8a4d1f1cb70010e21034f588740b08977001155f2b8c69eb711f1c370010e1f2b5b69eb70e811f70010e1c634f5b88f8ce02770010e2103e169e8f8e81617
  | 7, 6, 3 => 0x10e1ffb4f5b88f8d413f70011aa1c3b95b8740b082770010e1f2ba76ecd3d6e1d070011561c3e5704d3d6e23e70010e1f2b5e69eb711f16170010e1f2b9d69ec491f1617000d3d6e23e3a05841380f70010e1f2b5b69eb70e81357001171f2b4f5b88b8e816170010e1f2b4f47c78cb086a70010e1f2bbd69eb711f1d07000f95a7adc47c7409800f70010e1f6be569eb711f16170010e1f2b4f5b8584678977000f95a7adc47c7401f00f70010e1f2bb9678b70e81617
  | 7, 6, 4 => 0x10e1f2b4f5b8740ab0977000f95a7adc47c47c6200f70010e1f2b4f5b88f87f8c470010e1f2b4f5b88f8e81777001155f2b4f47c70cb086a70010e1f2b4f6668d0e816170010e1f2b4f47c740b906a70010e1f2b4f5b88f8e80407000f95a7a3e3a05dc3500f70010e1f2b4f5b88f8cd16170010e1f2b4f5b88f8e810c70011561c3e569eb711f12c78830e1f2b4f5b8a4d1f1d080010e1f2b4f5b88f8e816370010e1f2bb969ec356e16170010e1f2b4f5b88f8e80fc7
  | 7, 6, 5 => 0x1155f2adc47c70cb084d70010e1f2b4f5b88f8e80af7870f95dcb4f5b87408f8ea80010e1f2ba669eb70e816170010e1f2b4f5b8a1d1f1d070010e1f2b4f5b88f8e80b270010e1a7adc47c740b089370011a9f2b435b88f8d416170010e216be569eb711f19c70010e1f2b4f5b88f8dc16170010e1f2b4f47c6ccb086a70010e1f2adc47c784b084170010e1f2b9d5b88f8ca16170010e1f2bb969eb70e802d7000f95a7adc47c47c0780a78710d5f2bd4772b70e81618
  | 7, 6, 6 => 0x10e1f2b4f5b8970e816170010e1f2adc3a03a82684370010e1f2b4f5b8aa8c196170010e1f2b4a5b88f8e811f70010e1f2b605b88f8b08b870010e1f2b4f5b8a8ce811f70010e1f2bb969eb70e813d70010e1f2b4f5b8ab91f16170010e1f2b4f5b8740a089770010e1f2adc47c6ccb084d70011561c34f5b88f8a902770010e1a7adc3a05844b82770010e1f2b4f5b87409809770010e21441e7ca8f8e816170010e1f2bc769eb711f0c470010e1f2b4f5b87404b83e7
  | 7, 6, 7 => 0x870f95a7adc4ac740b08ea80010e1f2b4f5b88f8b08cc70010e1f2b985b88f8c91617000f95a7adc47c654b080f70010e1f2b4f57c8f8e811f70010e1f2b4f5b88f8e815170010e1f2b4f5b88f8d70ea70010e1f2b4f5b847c6209770010e1f2b4f5b88e4d416170010e1f2bc8772d3d6e16170010e1f2b4f5b89e0e816170010e2033e569eb711f1617000f95a7adc47c7407f80f70010e1f2bd4772b71499d070010e1f2b4f3a05dc4b86a70010e1f2b4f5b88f8b08597
  | 7, 6, 8 => 0x10e1f2b4f5b88f9049d070010e1f2b8c69eb711f00a70010e1f2b4f5b88f8e816070010e1f2b4f5b88f8ce11f70011561c3e569eb7144a3e70010e1f2b8c69eb711f0c470011a9a1adc47c740b082770010e1f2b8c69eb711f0b970011561c3e569eb711f16470011aa1c3e578eee56e1d07870f95a7adc47c740b085c80010e208bfa7cad3d6e1d070010e1f2b4f5b89f51f1d070010e2143e55b88f8d41617000f95e3b4f5b88f8e800f70010e1f2ba35b88f8d41617
  | 7, 6, 9 => 0x10e1f2b4f5888f8d411f70010e1f2b4f5b88f8ef16170010e21533c5b8a4d1f1d070010e1f2b4f5b88f8d59617870f95a7adc4c48f8e80ea80010e1f2b4f5b88f8eb16170010e1f2bb9624740ca16170010e209b8c69eb711f1d070010e1f2b4f64eb71499d070010e1f3be55b88f8e816170010e1f2bb95b8740ca0ea7000f95a7adc3a047c4b80f70010e1f2b4f5b89611f1d070010e1f2b4f658b70e816170010e1f2b4f5b87407f89770010e1ffb4f5b88f8e80f67
  | 7, 6, 10 => 0x10e1ff34f5b88f8e813f70010e1f2b4f47c5843500a70010e20fb4f5888f8e816170010e1f2b4f47c5846206a70010e1f2b4f5b68f8e816170010e1a7adc472740b08277000f95c634f5b88f8e800f70010e1f2bb969eb28e816170011c1edb4f5b88f8e80ea70010e1f2bca772b70e816170010e1f2bc769eb70e80977001191f2b4f636b451f16170010e1f2b4f5b892ce816170010e1f2b4f5b88f8b08ba7000f95a8adc47c740b080d70010e1f2b4f63e8f8b08d67
  | 7, 6, 11 => 0x10e1f2adc47c5842680a70010e209b4f47c740b086a70010e1f2b4f6648d0e816170010e1f2b8c69e8f8ce06a70010e1f2adc47c5846204d70010e1f2b4f59e8f8e811f7870f95a7adc47c740b087e80010e2142dc47c740b082770010e1f2bb96ecd3d6e1d070010e1f2bb969ec6d6e16170010e1f2b5b69eb71499d070010e1d1adc47c740b082770010e1f2b4f61eb711f16170011aa1c3e5772e316e1d070010e1f2b4f5b88f8e814770010e1f2b4f5b88f86207c7
  | 7, 6, 12 => 0x870f95c634f5b88f8d40ea80011421c3e569eb711f1517000f95a7adc47c7403e00f70010e1f2b4f5b8a8d031d070010e209adc47c740b084d70010e1f2b8c5b88f8ce04d7000f95a7a3e3a05843500f700113a1c3e569eb711f16170010e1f2b4f5b88f8f59d070010e1f2bb969ec7cc696170010e1f2b4f5b8abd191617870f95a7adc47c740b08ae80011920e3e569e8f8e816170010e20434f5b88f8d40ea70010e1f2b6169eb711f1d07000f95a7adc47c740b280f7
  | 7, 6, 13 => 0x10e1f2bd569eaf11f1d07870f95a7b1247c740b08ea80010e1f2b4f5b88f8e616170010e20a34f5b889cdb96170010e1f2b4f5f08f8e81617870f95a7adc47c84cb08ea8000f95a7adc5268f80780a70010e1f2b4f5b88f8e814b70010e1f2b4f5b88f8e816170010e1f2bb95b8740b084170010e1a7ac447c7408f8277000f95a7adc5268f86200f70010e1f2b4f5b88f8e812270010e1f2b8c69eb70e809770010e1f2b4f5b89dce816170011aa1c3e5772740b086a7
  | 7, 6, 14 => 0x10e1f2b4f5b88f8e808470010e1f2b4f5b88f90016170010e1f2b4f5b88f8e803b70010e1f2b4f5b88a0e816170010e1f2bb969eb70df96170010e1f2b4f5ecb711f0c470010e1f2b4f5b88f8b080570010e1f2adc47c7409a03870010e1f2b4f5b88f8d213b70010e1f2b4f5b88f8e814d70010e1f0b4f5b88f8d41617870f95dcb4f5b8a4ce80ea80010e1f2b4f5b8abcc28ea7000f956e23e3a05842680f7000f95a7adc47c740a600770010e1f2b4f5ae8f8e80ea7
  | 7, 6, 15 => 0x10e1f2b4f5b8a4d119d07001155f2b4f5b88f8b080f70010e1f2adc3a047c2684370011a9f2b8c686b711f1d070010e1f2b4f5b87404b87c70011561c3e569e8f8a906a70011561c3e569eb711d96170010e1f2b4f3a05844b86a70010e20abe569eb711f1d070010e1f2bb969eb715e1d070010e1f2b8869eb711f1d070010e1f2b4f5b88f90319c70010e1f2b4f5b88f8e80eb70010e1f2b4a5b8a4d1f1d070010e1f2b4f5b8a8d499d070011561c41369eb711f1617
  | 7, 7, 0 => 0x10e1ffadc47c7409f84d70010e1a7adc47c6a07502770010e1f2b4f5b8a4d1f19c70010e1f2bdf69eb711f1527870f95b034f5b88f8d416180011aa1c3e56e0b711f1d07001115f2b4f5b88f8e814c70010e1ffb4f47c7409f86a70011561c3e55b88f8a904d70010e1f2adc3a05844b84d7000f95a7af65b88f8e800f70010e1f2bb95b89c4e816170011561f3e569eb711f16170011aa2ac387caee56e16170010e1f2b4f5b8a4c620977870f95dcb4f5b8740b08c98
  | 7, 7, 1 => 0x10e1f2bb55b88f8e81617870f95dcb4f5b8740b08a580011561c3e569eb70b089770010e2143e5718b711f1d070010e1f2bd4772b10e816170010e1f2ba3718b711f1d070010e1f2b4f47c740b886a70010e1f2bb96eccf16e1d078850e1f2b4f5b88f8e81618000f95a7adc5267404b80f70010e1f2b4f62eb711f16170011a9f2b4347c740b086a70010e1f2adc48e8f8e804d70010e1f2b8c69eb711c9d070010e21aba569eb70e816170010e1fd3e5772d3d6e1d07
  | 7, 7, 2 => 0x11561c3ff69eb711f13f70010e1f2b4f5b8a411f1d070011221c3e569eb291f1d0700116e1c41469eb70e81617870f95dcb4f5b86a0b08c480010e1f2b4f5b8958e80ea70010e1f2bb9684b70e816170010e1f2bb95b8740b080170010e1f2b7669eb711f19a70010e214b4f5b88f8df16170011421c3e569eb711f16170010e1f2b4f5ecb70e809770010e1f2b4f5b89f91f1a870010e1f2b4f5b89551f1d070010e1a7ac447c740b081370010e1f2bb95b8740ca11f7
  | 7, 7, 3 => 0x10e1f2b4f61ab711f16170010e1f2adc472740b084d70010e1f2b4f5e08f8e811f70010e1f2bd4772b70e813b70011aa2abe5686b711f16170010e2143e547c740b086a70010e1f2ba347c740b086a70010e1f2b4f584a4d1f1d070010e1fb34f5b88f8e811b70010e1f2b4f5b88f8f81d070010e1f2b4f5b88f8e116170010e1f2b4f5b89191f1d070010e1f2b4f5b88f0e816170010e1f2b4f472740b086a70011c1edb4f5b88f8e811f70010e1f2bb95b8650b090a7
  | 7, 7, 4 => 0x10e1f2bd456e8f8d21617870f95a7adc47c7408f8ea80010e1f2b4f5b88f90710870010e1f2b4f642b711f16178c90e208be569eb70e816180010e1f2b4f5b88f8d811f70010e1f2bb95b8740b084370010e1f2b4f47c740b986a70010e1a7adc4fc8f8e802770010e1f2b4f5b88f8e802d7890f95a7adc47c740a60ea80011921c3e569e8f8e813b70010e1f4be569e8f8e81617001191f2b4f5a28d0e816170010e20434f5b88f8d411f70010e21a3b969eb70e81617
  | 7, 7, 5 => 0x8990e1f2b4f5b88f8e811f80010e1f2ac447c7408f84d70010e1f2b4f5b8a0d1f1d070011561c4287cab711f1617870f95a7adc47c770b08ea80010e1f2b4f5b88f8e813d70010e1a7adc47c740b482770011561c3e5746b711f16170010e214b4f5b88f8d41617000f95a7adc484740b080b70010e1f2b8169eb711f16170010e1f2b4f5b8abcc291f70011561c3e569eb711c96170010e1f2b4f5b88f8e807e70010e1f2b4f5c28f8e816170010e1f2b4f5ae8f8e811f7
  | 7, 7, 6 => 0x10e1f2bc769eb70e811570010e1f2bb969eb70e812c70010e1f2b4f5b88f8be8c478810e1f2b4f5b88f8e816180010e1f2adc5267402684370010e1f2bc869eb711f16178ab0e1f2bb974ad3d6e16180010e1febe569eb711f1d070010e1f2b4f5b88f8d49617870f95dcb8c69eb70e803880010e1a7adc47c8508502770011a61c3e5772b70e816170010e1f2b4f5b8a4d151d070010e1f2b4f6648f8b08c47000f95a1adc47c740b080170010e1a7adc47c740b581c7
  | 7, 7, 7 => 0x870f95a7adc47c7409d8c480010e1f2b4f5b88f8e812d70010e1f2bae69eb70d416170010e1f2b4f5b8740b684370010e1f2adc442740b082f70010e1f2bb95b8818e819470010e1f2b4f6248f8e80ea70010e1f2b4f47c740b086970010e1f2b4f5b88f9098ea70011921c3e569e8d0e811f70010e1f2b4f5b88f8b087a70010e209b4f6648f8e816170010e1f2b4f5b88f8fb0c47001175f2b4f5b8a191f1d070010e208be569eb70b08c470010e1f2b4f5b88f8f01617
  | 7, 7, 8 => 0x1045f2b4f5b8740b080f70010e1f2b4f5ccb711f16170010e1f2b4f47c6a07506a70010e1f2ba769eb70b08c470010e1f2b4f5b88f8fc16170010e1a7adc47c6a08f82770010e1f2bb95b8740c116170010e1f2b4f5b88f8bd8c47000f95a7adc47c6dcb080f7000f95a7adc47c6ecb080f70010e1f2b4f5b88f8d196170010e1f2bb95b8884e81617000f95a7b3247c740b080f70010e1f2b8c69eb711f1a570010e1f2b4f47c740ba06a70011561c3e569eb111f11f7
  | 7, 7, 9 => 0x10e1a7adc47c690b082770010e1f2b4f5b88f8e801d70010e1a7adc47c740b084a70010e1f2adc47c6a07504d70010e1f2b4f5948f8e816170010e1f2b4f5e8b711f1d070011561c3e57a4d3d1f16170010e1a7adc47c770d41617870f95c636069eb711f1d080010e1f2bb95b8a4ce819470010e1f2b7f69eb711f1a87870f95e3bb969eb70e80c48870f95a7adc4cc8f8e80ea80010e1f2b7269eb711f1d070010e1f2b4f58e8f8e81617000f95a7adc47c7d8e800f7
  | 7, 7, 10 => 0x10e1f2b4f5b86ecb08977000f95d3b4f5b8740b080f78830e1f2b4f5b88f8d416188ab0e1f2b8c69eb711f0ea80010e1f2b4f5b88f8d415c70010e1f2bb969eb70d996170011a5f2b435b88f8e8161700114a1c3e569eb711f16170010e1f2b4f664740b08977870f95a7af65b88f8e805d80010e1f2b7669eb711f1d070010e1f2b4f6048f88f8c470010e1f2b4f636b711f16170011c1edb4f5b8a4d1f1d070010e2033fa7cad3d6e23e7001155f2bb969eb70e19617
  | 7, 7, 11 => 0x10e20434f5b8a4d1f1a870010e1f2b4f5b8ac9519d07870f95e8b4f47c740b08ea80010e1f2b4f5b87408a87c7870f95dcb8c69eb70e80c480010e1f2b4f63e8f8c6961700114e1c3e569eb711f16170011561c3e269eb711f16170010e1f2b4f5b8740b087870010e1f2b4f5b87d8e809770010e209b4f5b8860e816170010e1f2b4f5b88f8e815470010e1f2b4f5b88f8f99d07870f95a7adc47c818e80ea80010e1d734f5b8740b082770010e1f2b4f5b86dcb08977
  | 7, 7, 12 => 0x11921c3e56e0d3d1f1d070011561c3e569eb651f16170010e1f2b4f5aea4d1f1d070010e16e23e3a03a8268277870f95a7adc5268f8e80ea80010e1a7adc47c72cb08277870f95a7adc47c740b08ad80010e1bfb4f5b88f8e80277000f95a7b0247c7408f80f70010e1f2bb9654b70e816170010e1f2b4f6048f8e80ff7870f95a7adc4e88f8e808080010e1f2b4f5b8a4d189d070010e1f2b4f5b8a4c8a8c470010e1a7a3e3a03a83502770010e1f2b525b88f8e81617
  | 7, 7, 13 => 0x10e1f2b4f5b8af11f1d070010e1f2b4f5b88f8e812470010e1f2b4f5b8ab91a1617000f95a7adc5267408a80f70010e1f2bd464eadce816170010e1a7adc47c740ae02770010e1f2b4f5b8aed1f1d07870f95dcb4f5b8740b08e180010e1f2adc47c77cb084d70010e1f2b5869eb711f1d07870f95a7aed47c740b08ea80010e1f2b4f5b8abd4998570010e1f2b4f5b88f8df96170010e1f2bd4772b70d416170010e20d34f5b88f8e816170010e1f2b4f4fc8f8e806a7
  | 7, 7, 14 => 0x1121f2b4f5b88f90994c7001191f2b4f5a28f8b08c470010e1f2b4f47c8508506a70010e1f2b4f5b88f8b08da70011561c34f5b88f87502770010e1f2b4f5b88f8e803f70010e1f2b4f59ca4d1f1d070010e1f2b4f5b88d8e816170010e1f2b4f6047408f89770010f1f2b4f5b8740b089478710d5f2bb969eb70e811f88ab0e1f2b6069eb711f16180010e1f2b4f5b893cb08c470010e1f2adc4fc8f8e804d70010e1f2b4f63e8f8d21617870f95efb4f5b88f8b08ea8
  | 7, 7, 15 => 0x10e1fd3e569eb711f1d07870f95a7adc3a05847504380010e21533c5b88f8d416170000021c3e5702d3d6e23e60010e2144117cab70e816170010e1f2bb95b8740b086570011561c3e569eb713f23e70010e1f2b4f64eb70d416170010e1f2adc47c8508504d70010e1f2b4f6248f8e811f70010e1f2bb969eb70b080a70010e1f2b4f5b88f90991f70010e1f2bb969eb70b08c470011c21c4285b88f8e816170010e214b8c69eb711f1d070010e1f2b4f5b85846202f7
  | 7, 8, 0 => 0x11921c3e569e8f8e81307870f95b834f5b88f8e80c480010e1f2b4f5eab711f1d070010e1f2b4f5b88f8dd16170011561c3e5702d3d6e23e70010e1fb34f5b88f8e813f70010e209bb969eb70e816170010e1f2b4f6248f8b090a70010e1f2bb9718d3d6e19c70010e2163e569eb711f1d070010e1f2b8c69eb711f1a470010e1a7adc5268f8d402770010e1f2b4f5b88f8e811d70010e1f2b4f5b88f8ee0ea78ab0e1f2bb969eb70b08c480010e1ea3b95b8740b08277
  | 7, 8, 1 => 0x11adf2b7e69eb711f1d070010e1f2b4f5b88bce816170010e20234f5b88f8d41617000f95dcb4f5b8740b080f70010e1f2b4f5b88f8bf9617870f95d9adc47c740b08ea80010e1f2bae718d3d6e1d070010e214b4f47c740b086a70010e1f2b4f47c6a08f86a70010e1f2b4f5b8ae91f1d070010e1f2b5b69eb70d41617000f95a7adc3a05841780f70010e1f2bc7772d3d611d070010e1f2b4f5b89bd1f0c47870f95a7adc47c740b08a580010e1f2b6469eb711f0c47
  | 7, 8, 2 => 0x1191f2b4f5a2740b089770010e1c634f5b88f8ee02770010e1f2b4f5b89691f1d07870f95c634f5b88f8e81048000f95a7adc4de8f8e800f70010e1f2b8c69eb711f1cb70010e1a7b275b8740b08277000f95b234f5b88f8e800f7000f95cd34f5b88f8b080f70010e1f2b4f47c690b086a70010e1f2b8f5b88f8e816170011961c3e569e8f8e811f70010e214adc47c740b084d70010e1f2adc47c6a08f84d70010e1f2b4f5b88f8bf0bb70011921c3e569e8f88f8c47
  | 7, 8, 3 => 0x10e1f2b8c5b88f8d413470011921c3e569e8f8e80ff70011561c3e5772d3d6e15270011c1a7adc47c740b082a70010e1f2b975b88f8e81617870f95dcb4f5b86a0b08ea80010e1fe3e569eb711f1d0700113e1c3e569eb711f16170011561c3e569eb7145a3e70010e21a34f5b88f8e81617870f95a7adc47c740ab0c480010e1f2adc47c690b084d7000f6da7adc47c740b080070010e1f2b4f5b8aa4d416170010e1f2b4f5b88f90a19c70010e1f2bae69e740b086a7
  | 7, 8, 4 => 0x10e1f2b4f5b88f8f396170010e1f2b4f5b8a8cd416170010e1f2b6b69eb711f1d070010e1f2b4f5b8900e816170010e1f2b4f5b88d0e816170010e1f2b8d69e8f8e806a70010e1f2bd478eee56e1d070010e1f2bae5b8740b084d70010e1a7a3e3a047c3502770010e1f2b4f5b88f8e814578830e1f2b8c69eb711f1d080010e1f2bd4772c7ce816170010e1adb4f5b8740b082770010e1f2b4f5b88f8b08bc7001191f2b4f47c7408f80f70011561c42969eb711f1617
  | 7, 8, 5 => 0x10e1f2b6a69eb71499d070010e1f2a3e3a03a83504d70011561c3e5698b711f16170010e1f2b4f5b89bce809770010e1f2b4f5b88f8d415270010e16e23e3a047c2682770010e1f2b6469eb70e809770010e1f2b9a69eb70b089770010e218be569eb70e816170010e1a7a3e3b85843502770010e1f2b4f47c72cb086a70010e1ffbb969eb70e813f70010e1f2b4a5b88f8d416170010e1f2b665b88f8e816170010e1f2b7f69e8f8e806a70010e1f2b4f5b8a211f1d07
  | 7, 8, 6 => 0x10e1f2bd169e8f8e80ea70010e1f2b4f47c740ae06a70011a9f2bb9686b70e816170011561c3e575cd3d6e16170010e1f2b4f5b8740b089670010e1f2b4f5968f8e811f70011561c3e5760d3d6e16170010e16e23e3b85842682770010e1f2b8269eb711f1d070010e1f2b4f5b89ed1f1d070010e1f2bb9678b70b08c470010e1f2adc47c72cb084d70010e1f2b7f5b88f8e804d70010e1f2b4f6248f9031d070010e20a34f5b889ce816178710c1f2bb969eb70e81618
  | 7, 8, 7 => 0x10e1f2b4f5b88f8e80de70010e1f2bb96e0b711f1d070011561c3e569e8f87506a70010e1f2b4f5b88f8db16170010e1f2adc47c740ae04d70010e1f2b4f5b89bce811170010e1c62dc47c7409a02770011561c34f5b88f88f82770010e1f2b4f5b88f8d403870010e1f2bd4772e316e1d070010e1f2b4f5b88f8e812c70011921c3e569e7408f8977000d3d6e23e2c209c0780a70010e1f2b4f5b8a151f1d07000d3d6e23e2c23101380f7001171f2b4f5b88b8b08c47
  | 7, 8, 8 => 0x10e1f2bd069eb711f1617870f95a7adc47c7a8b08ea80010e1f2b4f5b89c91f1d070010e1f2b4f5b8a1d1f0c470010e1a52dc47c740b08277000f95dcb3c5b8740b080f70010e1f2b4f5da8f8e80ea78ab0e1f2b4f5b88f8b090480010e1a7adc546740b082770011561c3e56fed3d6e23e70010e1f2b4f624a4d1f1d070010e1f2b4f5b8a4d1f2137000f95a7adc3505844b80f70011a9f2b9a686b711f16170010e1f2b4f5b88f8bb8c4700117209b4f5b88b8e81617
  | 7, 8, 9 => 0x10e1f2bd4772740b086a70010e1f2b4f5b88f8ee11f70010e2143e5772b70e816170010e1a7adc2c23104b82770010e1f2b4f6328f8c596170010e1f2b4f5b88f8f196170010e1f2bdf69eb711f0ea70010e1f2b9d68cb711f16170010e1f2bb9746b70e816170010e1a7adc47c740a902770010e1f2bc5766b711f1d0700119a1c3e569eb711f16170010e1f2b7d69eb711f1d070010e1f2b9d60cb711f1617870f95c63645b88f8e80ea80011561c3e55b88f87504d7
  | 7, 8, 10 => 0xf95a7adc50e8f8e800f7001155f2b4f5b88f8e196170010e1a7adc47c670b08277870f95a7adc47c7409d8ea80010e21538c678b711f1d070010e1f2b4f5b88f8e817270010e1f2b4f5b89e0b08c47000f95ceadc47c650b080f70010e1f2b8c69ec9d6e1d07000f95a7adc47c740bb80f70010e1f2bb55b88d0e81617870f95b02dc47c740b08b880010e1f2b4f5268f8d406a78ab1061c3e569eb711f16180011561c3e569eb711f15c70010e209b4f5b8a1d1f1d07
  | 7, 8, 11 => 0xf95a7adc47c740b380870010e1f2b8c6b6d3d6e1d070010e1f2b4f5b87407504370010e1f2bb969eb10e811f70010e1f2b4f5b8a251f1d07000d3d6e1d02c225c1380f70010e1f2b4f5b88f8e816470010e1f2b4f5b88f8e812970010e1f2b8c69eb711f0d170011721c3e569eb71379d07870f95dcb4f5b8740b083580010e1f2b4f5b88f8d996170010e1f2b4f5b87a0b088a70010e1f2b6269eb711f1d070010e1a7adc47c7401c02770010e1f2adc5268f8d404d7
  | 7, 8, 12 => 0x10e1f2b275b8740b084d70010e1f2b4f5b8a391f1d070010e1f2b4f5b8a1ce809770010e1a7a9347c7403502770010e1f2b4f5b88f8b085770010e1f2bb35b88f8e80ea70010e1f2b9d5b8650b08977001121f2b4f5b88f8e80f070010e21533c47c740b086a70010e1f2b4f5b8740bb89770011561c3e57a8ee56e1617000f95a7adc4f0740b080f70010e1f2b4f64e740b086a7001019f2b4f5b88f8b080f70010e1f2b4f5b88f8b20057870f95e3bb969eb70e80ea8
  | 7, 8, 13 => 0x10e2152dc47c740b08527870f95dcb8c69eb70e80ea80010e1f2adc350584268437870f95a7adc47c740b08e180010e1f2b4f5b88f8a38c470010e16e29347c7402682770010e1f2b4f5b8974e816170010e1f2b4f5b88f8e81687870f95a7adc5588f8b08ea8000f95c634f5b88f80780a7000f95c634f5b88f86200f70010e1f634f5b8740b089270010e1f2b5b69e740b086a70010e1f2bc769eb71119d070010e1f934f5b88f8e81617001121f2b7e69eb711f1d07
  | 7, 8, 14 => 0x10e1f2b4f5b88f8e812070011561c42a678b711f16170010e1f2b8c694b711f1d070010e1f2bb969eb70d40ea70010e1f2adc47c7409184d70010e1f2b4f638b711f16170010e1f2b8c69eb71519d070011561c3e569ec9d6e16170010e1f2bc769eb711f19c70010e1f2a3e3a047c3504d70010e1f2b4f5b88f8ed96170010e1f2b5b5b8740b084d70010e1f2b4f5c08f8e81617870f95a7adc5368f8b08ea80010e2033e569eb70b089770010e1f2bb95b887ce81617
  | 7, 8, 15 => 0x10e1f2b4f5b88f8b08b970010e1ffb7369eb711f1d070010e1f2b8c69eb70620977000f95a7adc47c748b080a7000f95a7adc47c740a380f70011c20f3db69e8f8e816170010e1f2bbd746b711f1d070010e1f2bb169eb70e816170011561c34f5b8a4d1f0277000f95a7a3e2c21a80780a70010e1f2b4f5b88f8b08bf7000f95a7a3e2c23103500f70010e1f2b4f5b88f90310a70010e1f2bd169e8f8e811f70010e1f2b4f5889891f1d070010e1f2b4f64ebd96e1d07
  | 7, 9, 0 => 0xf956e23e2c23102680f700115e1c3e569eb711f15270010e1f2b8c47c7409a06a70011561c3e569e8f88f86a700115a1c34f5b88f8b08277001191f2b4f6608f8e816170011561c3e56b6d3d6e16170010e1f2b4f5f48f8e811f70010e2193e55b88f8e81617870f95a7adc47c7408108580010e1f2b4f5b88f8b080a70010e1f2bb96e0b70e811f70010e1f2b8a694b711f1d070010e1f2b4f5b88f8b08c470010e1f2b4f5fa8f8e816170010e1f2b4f5b89651f1a87
  | 7, 9, 1 => 0x10e1f2b4f5b896ce811f7870f95a7b0d5b88f8b085980011561c3e55b88f88f84d70010e1f2b4a47c740b086a70010e16e1d02c21342182770010e209b4f5b88f8e816170010e1f2b915b88f8ca16170010e1f2b8c69eb711f19c70010e1f2ba35b88b8e816170010e1f2b4f5b8a351f1d070010e1f2b4f546740b086a70010e1f2adc3a01342183e78d51921c3e569e8f8e811f80010e1f2bb95b86a0ca16170010e1f2b4f5b88f8f50dd7000f956e23e2c21340780a7
  | 7, 9, 2 => 0xf95c634f5b87404b80f7001115f2b4f5b88f8e811c70010e1f2bdf69eb711f11f70011c1edb4f5b88f8d416170010e1f2b4f47c740a906a7001155f2b4f5b88f8b08c970010e1f2b4f5b88ece81617870f95dcb6069eb70e816180010e1f2b4f5b88f8cc16170010e1f2bc769eb091f1d078790e1f2b4f5b88f8e811f80010e1f2b4f5b88f8e80b370010e1f2b8969eb711f1d07870f95a7adc4e88f8e80ea80010e1f2b4f5b890ce816170010e1f2b4f5b8a4d1f1dc7
  | 7, 9, 3 => 0xf95a7adc47c5840780570010e1f2adc47c740a904d70010e1f2b4f5b88f8d408570010e1f2b4f5b88f8d11617001141f2b4f5b88f8d39617871079f2b4f47c740b08ea80011aa1c3e5772b70e816170010e1dcb4f5b87407502770010e1f2b4f5b8740a389770010edf2b4f47c740b086870010e1f2b4f5b88f8de9617000f95a7adc47c740b080f70010e1f2adc546740b084d70010e1f2b4f2c23104b86a70010e1f2b4f5b88f8e813170011aa1c3e55b8740b082f7
  | 7, 9, 4 => 0x10e1f2bb969eb713f1d070010e1f2b4f5b88f8f50ea70010e1f2b4f5b8a5d1f16170010e1f2b4f5b8740b089870011561c3e5718b711f13470010e2144067cab711f16170010e1a7adc4b28f8e802770010e1f2b4f5b89bce811570010f9f2b4f5b88f8b080570010e1f2b4f47c670b086a78c91421c3e569eb711f16180010e1f2b4f5988f8e816178ab0e1f2bb969eb70b08ea80010e1f2adc2c23104b84d70010e1f2b4f5b8a311f1d070010e1f2adc47c740b084c7
  | 7, 9, 5 => 0x870f95a7adc47c6a0b08ea80010e1f2b4f5b88f90090670010e1f2adc4908f8e816170010e1f2b4f5b88f8b086170010e1f2adc47c670b084d70010e1f2b8c69eb091f1d070011561c3e5694b711f1617000f95a79d02c225c3500f70010e1f2b4f5b87408f84370011561c3e569eb715196170010e1dcadc3a0650b082770010e1f2b4f5b8614b087570010e1f2b4f5b8acd49a3e7870f95b834f5b88f8e80ea80010e1f2b4f47c7403503870010e1fab4f5b88f8e811f7
  | 7, 9, 6 => 0x10e1f2b4f5b85844b80570010e1f2bb969eb710a10a70010e1f2b4f5d0b711f16170011a62abe569eb711f1617000f956e1d02c225c2680f70010e1a7adc47c6a0b08bb70010e1f2b4f47c7408f8dd70010e1f2b4f5b89411f16170010e1f2bb9680b70e816170010e1f2b4f5ae8f8d416170010e1f2bb969eb71611d070011561c3e569eb711f15270010e1f2b4f5b8740b089770010e1f2adc47c74026838700116df2b4f5b88b8e816170010e1f2adc3a061cb084d7
  | 7, 9, 7 => 0x10e1a7adc432740b082770010e203b4f5b88f8d416170010e21b3e569e8f8e816170010e1f2b4f5b88f8b08cd70011561c3e569eb711f15d70010e1f2b4f610b711f1d070010e1f2b4f5b891d1f1d070010e1f2bb96c0b70e816170010e1a7adc47c7404282770010e1f2b4f5b87404b88470010e1f2b4f640b711f1d070010e1ffb4f5b88f8e813f70010e1f42dc47c740b084970010e1f2b4f5b89b11f1d070010e1a7adc47c584678bb70010e1f2bb35b88f8e811f7
  | 7, 9, 8 => 0x10e214bb969eb70e816170010e1f2bb969eb70d411f70010e1f2bd169ea4d1f1d07870f95a7adc47c740980ea8001141f2b4f5b88f8b080f7870f95a7adc47c7407503e80010e1f2b4f5b88f8e817170010e1f2bb869eb70e81617001155f2b4f5b85844b80f70011a9f2b435b88f8e816170010e1f2b4f5b88f8e815570010e1f2a9347c7403504d70010e1f2bb669eb70e81617870f95a7adc47c740ab0ea80010e1f2b4f63e8f8c692c70011561c3e569eb711f0387
  | 7, 9, 9 => 0x10e1f2b4f47c740b082c7870f95a7adc47c740b085b80010e1f2b4f5b88e4e816170011561c3e570ed3d6e23e70010e1f2adc47c740b684d70010e1f2b4f5b8ab11f0ea70011561c3e569ea4d1f06a70010e1f2b4f5b88f8e816c70010e1f2b8c67eb711f1d070010e1f2b4f5948f8d996170010e1f2bc7772b70e819470010e1a7adc55e614b082770010e1f2b8c5b87402684370010e1f2b4f5b8a911f16170010e1f2b4f5b88f8ea16170010e1a7ad747c740b08277
  | 7, 9, 10 => 0x10e1f29d02c21a82684370010e1f2b4f5b88f8e815e70010e1f2bdf69eb7149a3e70011421c3e569eb70b089770010e1f2b4f47c5dc8706a70011561c3e55b8a4d1f04d70010e2143e55b88f8e81617000f95a7b0d5b88f8b080f7870f95a7adc47c740b08ed80010e1f2b4f5b8a6d1f0ea70010e1f2ba35b88f8e816170010e1f2bb969eb70d216170010e1f2b4f5b88f8f89d070010e214b9a69eb711f1617870f95a7adc47c740b08e980010e1f2b4f5b88f8fd1d07
  | 7, 9, 11 => 0x11c1edb8c69eb711f1d070010e1f2bb969eb70e596170010e2153a7678b70e816170010e1f2b4f5b8740b089570010e1f2bb96fed3d6e1d070010e1f2b4f5888f8e811f70010e1f2bae734d3d6e16170010e1f2bb969e7407506a70010e1f2b4f666860e80ea70010e1f2b4f5b88f8e817370010e1dcb4f5b87408f82770010e1f2bb9718b70e819470010e1f2bb35b889ce816170010e1f2b4f5b88f8f696170010e1f2b4f5b8a4cf79d070010e1f2b4f47c740b08237
  | 7, 9, 12 => 0x10e20b4117cad3d6e1d070010e1f2b4f662b71499d070010e1f2b4f5b88f9019a87000f95a7adc47c6a4b080f70010e1f2b4f5b88f8750bb70010e1f2b4f4b28f8e806a70010e1f2bb95b87407504d70010e1f2b4f5b8a4ce804370010e1f2bb95b8884b08c470010e1f2b4f5b89891f1a870010e1f2bb968eb70e816170010e1dcb4f5b8770b082770010e1f2b4f61ab70b08977870f95e3b4f5b88f8e80ea80010e1f2b4f47c740b086b7870f95dcb4f5b8740b09048
  | 7, 9, 13 => 0x10e20438c69eb711f1a870010fa1c3e569eb711f0ea70010e1f2bd456e8f8e80ea70010e1f2bd269e8f8e81617870f95d3b4f5b8740b08c480010e1f2adc4b28f8e804d78830e1f2bb969eb70e816180010e1f2b4f6228f8e816170010e1f2bb969eb70e815c70011561c3e55b85842684370010e1f2b9a6fed3d6e23e70010e1f2bb93a0650b086a7870fb9f2bb969eb70e816180010e1f2b4f5b88f8d40dd70010e1f2b4f5b89911f1d070010e1f2b8c5b88f8e80fb7
  | 7, 9, 14 => 0x10e1f2b4f5b88f8ff91f70011561c3e5772d3d6e0ea7000f95dcadc442740b080f70010e1f2adc47c740b703e70010e1f2b4f6648f8e812f70010e1f2b4f5b89b4e816170010e1f2b6c69eb711f1d070011c1edb4f47c740b086a70010e1f2b4f5948f8b08c470010e2113e569eb711f1617870f95a7adc47c740b085d8870f95a7aeb5b88f8e816180010e1f2adc47c740a004d70010e1f2bb35b8a4d1f1d070010e20f3e569e8f8e80ea70000021c3e5772b70d21616
  | 7, 9, 15 => 0x10e1f2b4f5b88f8e812570010e21034f5888f8e80ea70010e1f134f5b88f8e816170010e1a7adc4c48f8e802770011561c3e569eb712ca3e7870f95dcb4f5b8740b083880010e1f2b8c69eb715798570011c1edadc47c740b084d70010e1f2b4f47c7404286a70010e1f2b8c69eb5d1f1d070010e1ffbe569eb711f19c787103df2bb969eb70e81618870f95c634f5b88f8e80ea80010e1f2bce772b70e816170010e1f2b4f5b88f8e817470010e1f2b7669eb711f0c47
  | 7, 10, 0 => 0x10e1f2b4f5b88f8d296170010e2042dc47c6a0b084d7871071f2bb969eb70e81618000f95bb34f5b88f8e800f70010e1f2bc074ed3d6e1d07000f95a7b1b5b88f8b080f70010e1f2bb969eb71499a870010e1f2b4f5b88f8750cf70010e1a7adc47c7406e8277000f95a7aca47c740b080f70010e1f2adc47c7404284d70011561c3e5772b70ca16170010e1f2b4f6248f8d416170010e20434f47c6a0b086a70010e1f2b4f5b88f8d40ea70010e1f2b4f5b8a691f1617
  | 7, 10, 1 => 0x10e1f2adc55e614b084d70011921c3e569e9bd1f1d070010e1a7adc47c740b081170010e1f2b4f47c5848706a70010e1f2ad747c740b084d7000f95a7b1f47c634b080f70011561c3e569eb711f08570010e1f2b4f58e740b089770010e1f2b4f5b8ab11f11f70010e1f2b4f5b88f8b083670010e1f2b4f5b8a651f16170010e1f2b4f55e614b086a70010e1f2b4f5b88f8e812a70010e1f2b4f5b28f8e816170010e1f2b4f5b8ad11f18970011c22abdb69eb711f1617
  | 7, 10, 2 => 0x10e1a7b1247c740b082770010e1f2b4f636b70b089770010e1a7adc47c84cb082770010e1f2b8469eb711f1d070010e2153b9678b70e81617870f95a7adc49e740b08c480010e1a7adc47c7407502770010e1a7ae247c7408f82770010e205b4f5b88f8e816170010e1c634f5b88f8d402770010e1f2b4f594740b089770010e1f2b4f5b8af11f0c470010e1f2b4f5b8a6d1f11f7870f95b034f5b88f8e816180010e21034f47c740b08707870f95a7adc4fc8f8e807e8
  | 7, 10, 3 => 0x10e1f2b4f666860e811f7870f95aeb4f5b88f8e816180011561c3e569eb5d1f16170010e1f2b4f5b88f8b08a67001121f2b4f5b8a191f1d070010e1f2b4f5b88f8e81467000f95a7adc47c6fcb080f78ab0e1f2b4f5b88f8b08ea80010e1a7adc47c7708602770010e1f2bb9624b70e816170010e1f2b4f63e9891f1d070010e1ffb4f5948f8e813f70010e1dcb4f5b8a4ce802770010e1f2b4f5b88f8ef96170010e1f2b4f5b88f8e808370010e1f2b7669eb70e80977
  | 7, 10, 4 => 0x10e1f2b4f5b8b091f1d070010e1f2b4f5b88f88f8bb70010e1f2bb95b87408f84d7001155f2b4f634b711f16170010e1f2b8169eb711f1d070010e1f2b645b88f8e803870010e1fd3e569eb711f0c470010e1a7a3e3505843502778b30e1f2bb969eb70e81618870f95dcb4f5b8740b08c48000f95a7adc5788f8e800f70010e1f2b4f5b88f8e80e970010e1f2b4f63e634b089770010e1f2bb969e7408f86a70010e1f2b4f5b89f91f1d07870f95a7af65b88f8e80ea8
  | 7, 10, 5 => 0x10e1f2bd456e8f8e811f7000f95dcb4f5b85840780a70010e1f2b5869eb70e80977000f95dcb4f5b85846200f70010e1f2b4f5b86fcb08977870f95a7adc47c7408f90280010e1f2b4f5b88f90a10a70010e1f2b4f5ba8f8e81617870f95a7adc47c740b08a780010e16e23e3505842682770010e1ffbde69eb711f1d070011b21c3e568cb711f16170010e1f2b4f5b88f8b08bd70010e1f2b4f5b88f8e815b70010e1f2b4f5b88f8e816970010e1f2adc47c6a02683e7
  | 7, 10, 6 => 0x10e1f2b4f5b89a11f1d070010e1f2bb95b8abcca16170010e1f2b4f5b88cce816178c90e1f2b4f47c7408f8c480010e1f2bb9718b70e813470011561c3e5772d3d6e11f70010e1f2b4f5b8af0e809770010e1f2b4f666740b08a470010e1f2b4f5b8740920977000fe9f2b4f5b88f8e800f70010e1f2b4f5b8a6d3323e70010e1f2b9d5b88f8b08d370010e20f3e569e8f8e811f70010e201b4f5b88f8e816170010e1f2ba15b88f8e816170010fa1c3e569eb711f11f7
  | 7, 10, 7 => 0x10e1f2b4f5b08f8e816170010e16e23e3a01341f02770010e214b4f5b88f8e816170010e1f2b4f5b88f8d411f70010e1f2b4f4c48f8e806a70010e1f2bb969eb70e815270010e1f2bcb69e8f8e816170010e21034f5888f8e811f70010e1f2b4f6669990c1d070010e1f2b4f5b8a2d1f1d07870f95b1b4f5b88f8e816180010e1f2bb9694b70e816170010e1f2bda69eaf8e816170010e1f2b4f5b88f8c71617001121f2b4f5b88f8d414c70010e1f2bbc69eb711f1d07
  | 7, 10, 8 => 0x10e1f2adc47c7406e84d70010e1f2b8c69ec491f1d070010e1f2bb969eb70ce16170010e1f2b8c69eb711f21370010e1f2b4f5b88f8d216170010e1f2b4c5b88f8e816170010e1f2b4f5b8ab149a3e70010e1a7adc47c6a0b081870010e1f2adc4c48f8e804d70010e1f2b4f5b88f8e803770010e1f2b4f5b88d0b08c470010e1fd3e569eb70e809770010e1f2b4f47c7406e86a7870f95a7adc4cc8f8e808280010e1f2b4f5b88f88f8cf70010e1f2b4f5b88f8e805d7
  | 7, 10, 9 => 0x1121a7adc47c740a602770010e1a7adc47c768b082770010e1f2bae69eb70e816170010e1f2bb069eb70e816170010e1f2bd460c8f8e816170010e1f2b4f5b8a4d0e9d070010e1f2b4f5b8a6d49a3e70010e1f2b4f5b88f8e809170010e20a34f5b889cb08c470010e1f2b4f5b88f8fb96170010e1f2bb969eb70e803870010e1f2b4f5b8a351a1d070010e1f2b705b88f8e811a70010e1f2b4f5b8740b087f70010e1f2bb769eb70e816170010e1f2b4f66ab70e81617
  | 7, 10, 10 => 0x10e1f2b7f69eb711f1d070010e1f2b4f5b8abccf16170010e1f2b4f47c84cb086a70010e1f2bd169e8f8e813a70011561c3e569eb711f0dd70010e1f2b4f47c7407506a70010e1f2b8d69eb711f1d070010e1a7adc47c7408f82770010e1f2bc2772d3d6e1d070010e1f2b8c69e8f8d406a70011c208bdb69eb70e816170010e1f2b4f5b88f8960c470011561c3e569eb713123e7000f95a7adc468740b080f7870f95dcb3c5b8740b08c480010e9f2adc47c740b084b7
  | 7, 10, 11 => 0x10e1f2b4f6528f8e816170010e1f2b4f5be8f8e816170010e1f2b1247c740b084d70010e1f2bb969eb08e816170010e1f2adc47c84cb084d7870f95ceadc47c650b08c480010e1f2adc47c7407504d70010e1a7ae247c740b082270010e1f2b4f5b89991f1a870010e1f2b705b88f8e813470010e1a7adc47c770b082770010e1f2b8c5b88f8d404d7001051a7adc44e740b080f70010e1f2bb969ea4ce806a70010e1f2b4f5b88f8e596170010e1f2b4f666a4d0c1d07
  | 7, 10, 12 => 0x871045f2b4f5b8740b08ea80010e2143fa7cab711f1d070011a9f2adc47c740b085070010e1f2b4f5b879cb089770010e1f2b4f6669891f1d070010e1f2b4f5b88f8de16178830e1f2b4f5b88f8e81618870f95a7adc47c6dcb08ea80010e1f2b4f5b88f8e815c7870f95a7adc47c6ecb08ea88ab0e21abe5772d3d6e16180010e1f2b4f5b8a4d1f0bb7000f95a7adc47c7409600f70010e1f2bb95b8a4ce804d7870f95a7b3247c740b08ea80010e209b4f5b88f8db1617
  | 7, 10, 13 => 0x10e1f2b9f718d3d6e23e70010e1f2b4f5b88f8e80f770011921c3e569e8f8e814770010e1f2b4f5b88f9031a870010e1c634f47c7403502770010e1f2b4f5b8abcfb18570010e2164287cab711f1d070011561c3e569eb711f0ea70010e20f3e569ea4d1f1d070010e1f2a3e3505843504d70010fa1c3e569eb7149a3e70010e1f2bb35b8ab11f16170010e1f2bd456ea4d1f1d070010e1f2adc434740b084d7870f95a7adc47c7d8e80ea8870f95a7adc5268f8e81028
  | 7, 10, 14 => 0x10e1f2b9d5b8a8cca16170010e1f2adc3a05848b84d78710d5f2b4f5b8af8e816180010e1f2bd45b8740b082f70010e1a7adc4cc8f8e802770010e1f2b4f5b87409609770010e1c62dc47c7402682770010e1f2b4f5b88f8c316170010e1f2b7769eb711f1d070010e1f2bd169e8f8d416170010e1f2b4f636b711f12a70011561c3e5772d3d6e2937000f95a7adc47c70cb080570010e214b3c5b88f8e816170010e1f2b4f5928f8e816170011561c3e569ec491f1617
  | 7, 10, 15 => 0x10e1f2bae678b70e81617000f95a7adc47c6ccb080f70010e1f2bb967eb70e816170010e1f2b4f5b8a4d1f0cf70010e1f2b4b5b88f8e816170010e1f2b4f5b8a4d1f1a87870f95a7adc47c740be11f80010e1f2b4f5b88f90990a7882f95a7adc47c740b08e580010e21034f588a4d1f1d070010e1f2b4f5fc8f8e811f7870f95c634f5b88f8e809f80010e1f2bd4772b70e816170010e1f2b4f47c7408f80c7870f95d3b4f5b8740b08ea80010e2043df69eb711f1617
  | 7, 11, 0 => 0x10e1f2b9d6e0b711f1d0700111df2b4f5b88f8e814c70010e1f2bb969eb712c9d070010e1e8b4f47c740b082770010e1f2b4f5b8944b08b470010e1f2b4f5f28f8e811f70010e1f2b4f63cb711f1617870f95a7adc47c740b088080010e1a7adc47c818e802770010e11f1d02c21a82682770010e1f2b4f5b8b211f1d07870f95a7b0247c7408f8ea80011561c38c69eb711f02770010e1f2b4f5888f8e813b70010e1f2a3e3a01a82683e70010e1f2b8c5b89e0e81347
  | 7, 11, 1 => 0x10e1f2b4f5b86a0b08437001121f2b4f47c740a606a70010e1f2b4f5b89d8e816170010e1a7adc5268f8e80277001141f2b4f5b88f8e196170010e1f2b4f5b86ccb089770011561c34f47c5843502770010e1f2b4f5b8a491f1d070010e1f2b4f63eb511f16170010e1f2bd9772d3ce816170010e1f2b8c69eb711f1dc70010e21533c5b88f8e81617001155f2b4f5b870cb089770010e1f2b4f47c788e816170010e1f2b4f64eb70e816170010e1f2b6369eb711f1d07
  | 7, 11, 2 => 0x10e1f2bb969eb70e808570010e219be569eb70e816170010e1f2b4f5b88f8e816f70010e1f2b4f5b88f8e812370010e1f2b5969eb70e816170010e1efb4f5b88f8b08277001121f2adc47c740a604d70010e1ffb4f5b88f8d993f70011561c2dc47c5842682770010e1f8b4f5b88f8d416170010e1f2b4f47c7408f86a70011c1edbb969eb70e816170010e1f2b5b69eb70e816170011561c3e55b88f82683e70010e1f2b4f5b8a84d416170010e1f2b4f5b88f8b08d17
  | 7, 11, 3 => 0x10e1f2b8369eb711f1d070010e1f2b4f624abd1f16170010e1f2adc47c770b084d70010e2043b969eb70d416170010e20b3e569eb711f1d070011561c3e569eb711f15a70010e1f2b4f6248f8e812870010e20034f5b88f8e816170010e1f2b4f5b88f8b08d07000f95a7adc47c7409000f70010e1f2adc47c7402683d70010e209b4f5b88f8b08c470010e1f2adc47c7408f84d70010e1f2b4f47c740b092170010e1f2b4f47c770b086a70010e1f2bb35b88f8d41617
  | 7, 11, 4 => 0x10e1f2b8c5b88f8e813470010e1f2bb969eb5ce816170010e1f2b7e69eb711f19c70011561c3e569eb711f11f70010e1f2b4f5b88f8ef03870010e1f2b4f5b88f8e808970010e1a7adc3a0584218277870f95dcb4f5b8740b08ea80010e1f2b4f5b89ad1f1d070010e1f2b4f5b87402183e70011aa1c3e5772b70b08c470010e1f2b4f5b8aa4e81617001156243e569eb711f14c70010e20a3a569eb70e81617000f95a7adc47c5840780a7000f95a7adc47c5846200f7
  | 7, 11, 5 => 0x10e1f2b8c47c7403504d70010e1d9adc47c740b082770010e1f2b4f5b88f8e812f7870f95cd34f5b88f8b08ea80010e1f2b5769eb711f1d070010e1f2b4f5b8aa9499a870010e1f2b4a5b88f8e816170010e1f2b4f6648f8e80ea70010e1f2bc069eb711f1d070010e1f2b4f5b8a8ce81617870f95a7adc47c740b087980000021c3e5772d3d611d060010e1f2bc469eb711f1d0700104da7adc47c740b080f7000f95c634f5b88f8ce00f70010e1f2b4f5b897d1f1d07
  | 7, 11, 6 => 0x10e1f2b4f5de8f8e816178c90e1f2b4f47c7408f8ea80010e1f2adc4cc8f8e804d70010e1f2b4f5b88f8b086270010e1f2b4f5b88f8a900570010e1f2bd1718d3d1f1d070010e208be569eb70e80ea70010e1f2b4f5b85844b80a70010e1f2b4f5b85846209770011a9f2bb95b8740b080f70010e1f2b4f4cc8f8e806a70010e1f2b4f5b88f8e817e70010e1f2b4f5b88f8e81527870f95a7adc4de8f8e80ea80010e1f2b4f5b88f8db8ea70010e1f2b4f5b88f8dd8ea7
  | 7, 11, 7 => 0x1155f2b9969eb711f161700117e1c3e569eb711916170010e1f2b4f47c818e806a70010e1f2b7069eb111f1d070010e1f2b4f5b88f8e807270010e1f2b4f5b88f8e803870010e1f2b4f5b8740c396170011561c3e5718d3d1f06a70010e1f2bb96c0b70b08c470010e1f2b4f64ec356e16170010e1f2b4f5b88f8ce16170010e1f2b4f5b88f8e815d70010e209b4f5b8740b089770010e1ffb4f5b88f89f8c470010e1f2b8c69eb70ce0977870f95a7adc47c740b08f18
  | 7, 11, 8 => 0x10e1f2b4f5b86a04b8857001105f2b4f5b88f8e80e570010e1f2b4f63ea551f16170010e1f2b4f5b88f8e816670011561c3e5718b711f04d7870f95a7adc47c818e80ab80010e1f2ba3666b70e81617870f95dcb4f5b8740b08c080011a9f2b435b88f8b08c470010e1f2b4f47c7407f8dd70010e1dcb4f5b86a0b08277001155f2b4f5b88f8a900f70010e1f2ba769eb70e80ea7000f95a7adc3a05844b80f70010e1f2b4f604af11f1d070010e1fdbe569eb711f1617
  | 7, 11, 9 => 0x10e1f2adc47c794e816178a10e1f2bb969eb711f16180010e1f2b4f47c740b08b770010e1f2b4f5268f8e806a70011321c3e5772b70e816170010e1f2bd147c740b084d7870f95a7b0d5b88f8b08c48000ffda7adc47c7409f80f70010e1f2b4f5b8abd0f16170010e1f2bd456e8f8e813b70010e1f2bc269eb711f1d070010e1f2bdf718d3d6e23e70010e1f2adc47c818e804d70010e1f2b4f5b88f8e80e778c90e2143e55b88f8e816180011561c3e569eb713323e7
  | 7, 11, 10 => 0x10e1f2bdf69e8f8b086a70010e1f2ba35b88f8b08c47870f95dcb3c5b8740b08ea80010e1f2b4f666a6d0c16170010e1f2adc5268f8e804d70011561c3e569eb711f20670010e1f2b4f4988f8e816170011561c3e547c5843504d70011561c3e569eb70a909770010e1f2b4f5b88e4b08c470010e1f2b4f5848f8e816170010e1f2b4f5b88f8da96170010e1f2b4f5b88f8c00b170010e1f2b4f5b88f8e808070010e1f2b4f5b8a451f1d070010e1f2b8769eb711f1d07
  | 7, 11, 11 => 0x10e1a7adc3a025c4282770010e1f2b4f5b88f8cd96170010e1f2bbb772d3d6e1d078d518df2b4f5b88f8e816180010e1f2b4f5888f8e81307870f95afb4f5b88f8e816180011c2033db69eb711f16170010e1ffb4f5b87409f89770010e209b4f5b88e4e816170011561c3e57a2d3d1f16170010e1f2b4f64ab70e816170010e20a34f5b89f9139d070010e1f2b4f5b88f8d413b70010e1f2b8c69eb70e804370010e2143e55b88f8b08c470010e1f2bcd5b88f8e81617
  | 7, 11, 12 => 0x10e1f2b9169ec7d1f16170011561c3e569eb7149a3e70010e1f2bb969eb70e80dd7000f95a7adc472740b080f70010e1f2bb3718b711f1d070010e1f2bc7772d3d6e1a870011721c41369eb70e81617870f95a7adc47c740bb8ea8870f95a7adc47c740b08b080010e1f2b4f5b88f8dc96170010e1f2b4f5b88f8e811e70010e1f2b4f5b88f8ea96170010e1f2bdf5b88f8b084d70010e1f2adc47c740b089070010e1f2b4f5b88f8e816d70010e1f2bb969eb71311d07
  | 7, 11, 13 => 0x10e1f2b4f6648f8e811f70010e1a7adc47c75cb0827700119e1c3e569eb511f16170010e1a7adc4888f8e816170010e1f2bb95b8a78e816170010e1f2b4f5b88f8bb90e70010e1f2b4f5288f8e806a700115a1c3e569eb711f16170010e1f2b4f3a05843504370010e1f2b4f5888f88f8c470010a1f2adc47c740b080f70010e1dcb545b8740b082770010e1f2b4e5b88f8e816170011a9f2b435b8740b08977000f95d1adc47c740b080f7870f95a7adc50e8f8e80ea8
  | 7, 11, 14 => 0x10e1f2bb9718d3d6e1a870010e1f2baf69eb70e816170010e1f2b4f5b88f8d716170010e1f2b4f5b87407502f70010e1f2b4f5b88f8e814e70010e215376678b711f1d07870f95a7adc4f0740b08ea8001191f2b4f5a28f8e80ea70010e1f2bb347c740b086a70010e1f2b4f5b88f8db91f70010e1f2b4f5b88f8dd91f7871019f2b4f5b88f8b08ea80010e1a7adc47c7409d82770010e1f2b4f5b88e0e81617870f95a7adc47c6a0b08a980010e1f2adc3a0584268437
  | 7, 11, 15 => 0x10e1e3bb969eb70e802770010e1f2bb969eb70d316170010e1f2be3772b70e816170010e2143e55b8740b089770010e1f2b4f5b88f8f49d070010e1f2bb969ec48e816170010e1f2bb969eb710996170010e1f2bb95b8740d216170010e1f2ba35b8740b089770010e1f2bb969eb70e80ea7870f95a7adc47c740b08f48000f95a7ac447c7408f80f70010e1f2b4f5888f8e80ff70010e208be569eb70e811f7
  | 8, 0, 0 => 0x2383db69eb711f1d02c2e0021c3e569eb711f1d02c23760004387cad3da1a3e3a0584354000870f95a7adc47c740d40ea80010e1f2b4f5b89891f1d02c300021c3e5666b711f1d02c213600045f870f95a7adc47c740b0c000870d3d6e23e3a05acb082780000021c3e5772b70e81942c2e0021c3e5718d3d6e23e428742000000870f95a7adc4b28f8e83800870f95a7b1f5b8abd1f16180011aa1c3e569eb711f16118900021c3e569eccd1f1d02c21aa00045c870f95a7adc47c6a0b0c000870f95a7adc53a8f8e81618
  | 8, 0, 1 => 0x10e1f2ae35b88f8e816109b00021c3e5718d3d6e23e350586000455870f95a7b435b88f8b0c0007cad3d6e2d147c740b080f80010e1f2adc47c850e816109b000000438810d3d6e23e350585c004387cad81a7adc47c5846240008b90e1a7adc47c740b082780010e1f2b4f47c850e81610d500021c4017cad3d6e23e3a0586000455870f95a7b335b88f8b0c0000010e1f2b4f5b88f8e808570010e1a7adc47c740b082703d00021c3e5686b711f1d02c21360004387cad3d6e2d147c5846240008d4f95a7adc47c740b080f8
  | 8, 0, 2 => 0x11561c3e569eb711f2142c3000233c55870f95a7adc47c58600043885ef95a7adc47c740b0c0008990e1f2b4f5b88f8e816180011221c3e569eb711f1d023f00021c3e569ec9d6e2b73a0586238464870f95a7adc47c740b0cc55870f95a7adc47c740b08ea90010e1f2bb969eb71499d02c30000004387cad3d6e2af30a585c004387cad3d6e23e3a05849c4000870f95a7a3e3a05843505e80000021c3e569eb5d1f1d02c2e0021c3e5718d3d6e23e3a025e0004387cad3d6e23e3a05847540008d50e1f2b4f5b8740b08978
  | 8, 0, 3 => 0xf95a7adc47c740b080f01700021c3e55b88f8e816112e136000438840f95a7adc47c740a3c0008e10e1f2b4f5b88f8b08c480010e1f2b4f5b88f8e811f01f00021c3e569eb711f2143a042a000438718d3d6e23e3a058413c4387cad3d6e2b747c740b08c490010e1a7adc47c740b082703900021c3e569eb711f1d02dc58621c3e569ecf16e23e3a0584754c64870f95edb4f5b88f8e816190010e1f2b4f47c740b08970d500021c4237cad3d6e23e3a05860004387cad3d6e2d13a05844bc4387cad3d6e23e3a05848a9029
  | 8, 0, 4 => 0x10e1f2b4f5b8a791f1d02c300021c4147cad3d6e23e3a03aa0004707cad3d6e23e3a058407c0008ab0e1f2b4f5b88f8b089780010e1f2bdb69eb711f16118900021c35469eb711f1d02c209e0004387cad3d6e23e3a05848cc000870f95a7adc47c740c696180010e1f2b4f5b88f8e816118100021c3e569ecbd6e23e3a058600043a870f956e23e3a058426c000870f95dcb4f5b8740b093480000021c34f5b88f8d416104ee0021c3e569eb716223e3a05860004387cad3d6e23e3505848ac0000010e1f2bb969eb70e811f7
  | 8, 0, 5 => 0x10e1f2bb969ec7d6e1d02c300022e4387cad3d1f1d02c21aa0004387caf1dc634f5b88f8e84000870f95f1b4f5b88f8e816180010e1f2b4f5b88f8e816123900021c3e569eb711f1d034858600043869eb711f1d02c245413c0008710a9f2b4f5b88f8d41618000f95edb4f5b88f8e816101f00021c3e569eb711f1d03025860004387cad3d6e23e350584854000870f956e23e3a05842683e80010e2103e569eb711f1d02c300021c3e569eb711f1d035047e00043885af95a7adc47c740b0c0008b90e1f2b8c69eb711f1d08
  | 8, 0, 6 => 0x10e1a7adc47c770e816104f00021c3e569eb711f1d03965860004387caf6da7adc3a05844bc0008910e1f2b4f5b8a4d1f1d080010e1f2b4f5b88f8e816123f00021c3e57aae31a7adc47c7420004387cad3d6e23e300584624000870f95a7adc47c740ca16180011721c3e55b88f8e816109b10e1f2b4f5b8abd1f1d02c23aa4004387cad3d6e23e2c25306240000010e1f2b4f5b88f8e80dd7001121f2b4f5b88f8e816129900021c3e569eb715523e3a0586000000870f95a7adc4c48f8e838008e10e1f2b4f5b8740b08978
  | 8, 0, 7 => 0x21c3e569ec491f1d02c2e0021c3e569eb7149a3e3a003e000000870f95a7adc47c84cb0b8000010e1f2b4f5b88f8e80ea70010e1a7ae25b88f8e816104f0000004387cae31a7adc47c6a1c004387caee5ceb4f5b8740b0c0008b91561c3e569eb711f1618000f95a7adc47c740b094c01f00021c3ee7cad3d6e23e2c2312000438854d3d6e23e3a058413c0008710d5f2bb969eb70e816180010e1f2b4f5b88f9129d02c300022ac387cad3da32dc47c5860004387cad3d6e23e35058426c000870d3d6e23e3a0584850278
  | 8, 0, 8 => 0x21c3e569e8f8d41610d4e0021c3e5718b711f1d02c213600043869eb711f1d02c213413c000870f95a7adc3a0584a609780010e1f2b4f5b88f8e804d07d00021c3e5772d3d6e1d02c21aa0004387caee56e23e442740b0c000870f95a7b335b8860e816180011c21c3e569eb711c9d02c300021c3e5718d3d1f1d02c21aa000455870f95a7adc47c7407540000010e1f2bb969eb71499d070010e2013e569eb711f1d02c310e1f2b4f5b88f8e81c32c23aa4004387d0f956e23e3a058426c000870f95a7adc47c6a0b093f8
  | 8, 0, 9 => 0x10e20f3e569eb711f1d02c300021c3e569eb713c1d02c24d20004387cad3d6e23e430584624000870f95ea2dc56e8f8e816180010e1a7adc47c740b093f04f10e1f2b4f5b88f9139d02c23aa400438850f95edadc47c740b0c0000010e1c634f5b88f8e802770010e20a3e569eb711f1d023f0000004387cab711f1a82c2135c004387cae31a7adc47c7408ac000870f95a7adc5268f8e81a880010e1f2b4f5b88f8e81610a700021c3e569ecf16e23e3a03aa0004387fef95a7adc47c6a0b0c000870f95a7adc4cc8f8e81618
  | 8, 0, 10 => 0x10e1f2adc47c740b084d08f0000004387cab711f1d009a0f9c004387cad3d6e23e3a05847b40007cad3d6e23e430740b080f80010e1f2b8c69eb711f1d021500021c3ff69eb711f1d02c209e000438840d3d6e2c447c740b0c0000010e1a7a3e3a05843502770010e1f2b4f5b88f8e816113b00021c3e569e8f8e816122a1aa0004387cae31b9b4f5b88f8e84000870f95a7adc47c740b081588c90e1f2b4f5b88f8e816118920021c3e569eb711f2063a05860004387cad3d982dc47c740b0c0008ab0e1f2b8c69eb711f1618
  | 8, 0, 11 => 0x22ac3869eb711f16104ee0021c42a7cad3d1f1d02c21aa000444870f95a7adc47c740b0c000870d3d6e23e3a05841382280011561c3e569eb711f16122b00021c3e569e8f8e81612141aa0004387cad3d6e23e3a05848d44387cad3d6e23e3a0614b08ea90010e1a7adc48a8f8e816104f00021c3e5772d3d99adc3a05860004387cad3d6e23e3a05841340000010e16e23e3a05842682770010e1f2b4f5b8a4d1f1d02c300021c3e55b88f8e816122a136000438854f95c634f5b88f8e84000870f95c9b4f5b88f8e81618
  | 8, 0, 12 => 0x10e1f2b4f5b88f8e81770d500021c3e5772d3d6e23e2c23120004387fcf95a7adc47c740b0c0008710a9f2adc47c740b084d80000021c3e569eb711f1d023ee001f2b4f5b88f8e816101e02a0003e569eb711f1d02c231007c000870f95c634f5b88f8e804d80010e1f2adc47c740b090a09b000236455870f95a7adc47c5860004387cad3d6e2af47c740754000870f95dcb4f686b70e816180010e20a3e569eb71139d02c30000004487cad3d6e23e3a0531c004387cad3d6e23e3a0714b0c000870f95a7adc430740b08978
  | 8, 0, 13 => 0xf95dcb4f5b88f8e816101f00021c3e569ecf16e23e3a047e000438828f95a7adc5268f8e84000870f95a7adc3a05846209780011561c42a7cad3d6e23e2c300021c3e569e8f8e81610d41360004387f2f95a7adc47c740b0c0008ab0e1f2b4f5b88f8b090a8870f95a7adc56e8f8e81611d520021c3e5718d3d6e23e3a04fe0004387caee5a7adc428740b0c0000010e1f2b4f5b88f8ee16170010e1f2b9a69ed0d6e23e2c300021c3e569eb711f1d02c24d2000474870f95a7adc47c740b0c0008ab0e1f2b4f5b88f8e811f8
  | 8, 0, 14 => 0x10e1f2b4f5fcb711f1d02c300021c3e55b88f8e816127e1360004387cad3d6e23e3a05840640008ab0e1f2b4f5b8b511f1618870f95a7adc47c884e81611d52000004387cad3d6e26647c741c004387cad3d8fadc47c740b0c0000010e1f2b8c5b88f8e804d70010e1f2ba35b88f90c1d02c300021c3e569e8f8e816127e1aa0004387cad3d6e23e420740b0c000870f95a7adc47c740ce16180010e1a7adc47c740b082704100021c3ff7cae31a7adc47c742000000870f95c634f47c740353800870f95a7adc47c740e18ea8
  | 8, 0, 15 => 0x11561c3e569eb711f16127f00021c4357cad3d6e23e3a0586000000870f95a7adc47c818e838000010e1f2a3e3a05843504d70000022ac387cae31a7adc47cf0e1f2b4f604b711f1d02c23aa4004387cad3d6e23e3a0584304000870ffdf2b4f47c740b086a80010e1f2b4f5b88f9139d01d500021c40a7cad3d6e23e3a05860004387caf51a7adc47c584624000870f95a7adc47c6a0c916180010e1f2b4f5b88f91a1d02c300021c3e569eb711f1d02c20ae0004387caee5a7adc3a05844bc0008ab0e1f2b4f5b88f8b084d8
  | 8, 1, 0 => 0x11561c3ff7cad3d6e23e2c300021c3e569eb7157a3e3a047e000000870f95a7adc5268f8e83800870f95a7adc3a05844b88580000022ac387cad3d1f1610d4e0021c3e569eb711f2323a05860004387cad3d6e23e3a0584a540007caf51a7adc47c740b080f80010e1f2b9d69eb711f1d02c30000004387caf45a7a3e3a0585c004387cad3d9badc5268f8e84000870f95a7af95b88f8e816180010e20a34f5b88f9139d02c300021c3e569eb716b23e3a05860004387d8f95a7adc3a05844bc000870ffdf2adc47c740b084d8
  | 8, 1, 1 => 0x10e1f2b4f5b88f8d41a72c300021c3f07cad3d6e23e3a05860004387fef95a7adc47c7408540008ab0e1f2bdf69eb711f16180011721c3e5772d3d6e1d02c300021c3e57a8d3d6e1d02c225e000438826d3d6e23e45c740b0c0000010e1f2bdf69eb711f16170010e1f2b4f5b88f8e81851d500021e4387cad3d6e23e3a05860000008ab0e1f2adc47c58426b800870f95a7adc47c740b086a80011561c3e569eb7149a3e3a100021c3e5766d3d6e23e3a05860004387cad3d6e23e45c584624000870f95a7adc47c740b080d8
  | 8, 1, 2 => 0x11ae1c3e5718d3d6e23e3a110e2043e569eb711f1d02c23aa4004387caf1ddcb4f5b8740b0c0008e10e21534f5b88f8e816180000021c3e569eb70e8161086e0021c3e569eb711f1d038647e000470870f95a7adc47c72cb0c000870f95a7b165b88f8e816180010e1f2b4f5b88f8e81612270002324387cad3d68a3e3a05860004387cad3d6e23e3a05849dc000870f95a7adc47c6a0c59618000f95a7adc47c8b8e816101f00021c4137cad3d6e23e3a05860004387cad3d9e2dc5268f8e840008e30e1f2b4f5b88f8e81618
  | 8, 1, 3 => 0x871051f2b4f5b88f8e816112f20021c3e569eb711f2213a03aa0004387cad3d6e23e35058407c000870ffdf2b4f5b88f8e813f80011be1c3e569eb711f1d02c300021c3e5772e31a7adc3a05860004387cad3d99adc47c740b0c000870f95a7a3e3a05843506880010e1f2b4f5b88f9139d023f11921c3e569eb711f1d02c23aa4004387cad3d6e22e3a05844bc0000010e1f2bb35b88f8e816170011221c3e569eb711f1a82c30002384387cad3d6e23e3a05720004387cad3d6e2b747c74075446a870f95a7adc47c740b08c49
  | 8, 1, 4 => 0x10e1f2b4f5b8abce81852c300021c3e569eb711f22d3a058621c3e569eb711f1d02c23a813c800870f95a7b025b88f8e80ea80010e1f2b4f5b8a4d4323e3a100021c3e569eb715a29347c7420004387cad3d6e23e3a064cb0c000870f95c634f5b88f9119d080010e1f2b4f5b88f8b08ea18900021c3e569eb7157a9347c7420004387cad3d6e23e4027408fc0008910e1a7adc47c740b082780010e1f2b4f686b711f1d02c300021c40869eb711f1d035058621c3e56c0d3d6e23e3a05846248000010e1f2bb969eb70d41617
  | 8, 1, 5 => 0x10e1f2b4f5b88f8fe9d02c3000000438772d3d6e1d02c209dc003e569eb711f1d02c23a807c000870f95dcb4f5b8740b091580010e1a7adc47c740b082701f00022e4387cad3d6e22e3a05860004387cad3d6e23e3a0584044000870f95a7adc47c740b095380010e1f2b4f5b88f8d416119f00021c3e569eb711f1d030a47e0004387cad3d6e27447c740b0c000870f95be34f5b88f8e816180010e1f2b4f5c6b711f1d02c300021c3e569eb711f1d02c22520004387cad3d6e23e428740b0c0008cf0e1f2b4f5b88f8e81618
  | 8, 1, 6 => 0x10e1f2b4f5b88f8e816112f00021c3e5772d3d6e1d02c242a0004387cad3d6e23e3a071cb0c000870f95a7adc3a05847509780010e1f2b4f600b711f1d02c300021c3e569eb711f18d2c23120004387cad3d6e23e2c2310604000870d3d6e23e3a06a0b082780010e1f2b4f5b8b111f16118900021c3e569eb711f2373a05860004387cadc1a7adc47c740b0c000870f95a7adc5268f8e81c380010e1f2b4f5b88f8e81610bd0000004387cad3d6e1d012e215c0046a870f95dcadc47c740b0c0008bb0e1f2b4f5b88f8e81618
  | 8, 1, 7 => 0x21c3e578eee5a7adc3a0e0021c3e569eb711f1d02c255a0003e569eb711f1d031a58407c000870f95a1b3c5b88f8e816180010e1f2b4f5b8a4d1f2273a10001f2b4f5b8b111f1d02c203e0004387cad3d72adc47c740b0c0008750e1f2b4f5b88f8e816180010e2103e569eb711f16118900021dc387cad3d1f1d02c21aa000000870f95a7adc47c7409db800870f95ce34f5b88f8e816180010e1f2b4f5b88f8e816112500021c42a7caee5a7adc3a05860004387cad3d992dc47c740b0c000870f95a7adc56e8f8e811f8
  | 8, 1, 8 => 0x10e1f2b4f5b88f90a9d02c300021c3e5772d3d6e1d02c21360004387cad3d6e23e3a05acb0c000870f95a7adc47c884e811f800111e1c3e569eb711f1d02c30002103e569eb711f1d02c203e0004387cad3d6e23e3a0584984000870f95a7adc47c740b083e80010e1fb3e569eb711f1d02c300021c3e569eb711f1d02c24fa000470870f95a52dc47c740b0c000870f95a7ade5b88f8e816180010e1f2b4f5b88f8e816122300021c3e569eb7149a7147c742000438810f95a7adc47c7407540008910e1f2b8c69eb711f1d08
  | 8, 1, 9 => 0x10e1f2b4f604b711f1d023f00021c3e569eb711f2393a05860004387caf51a7ab747c740b0c000870f95a7b065b88f8e816180000021c3e5772e31a7adc3a0e0021c3e569eb711f16123e3120004387cad3d6e1d031a5844bc0008c90e1f2b4f5b88f8e80ea80010e1f2b8c69eb711f1d001f00021c3e569eb712f23e3a0586000448870f95a7a3e3a05843540000010e1f2b4f5b8ab11f16170010e1f2b4f5b88f8ca16118900021c3e569eb71621d02c225e0004387caf85a7adc47c740b0c000870f95a7a3e3a05dcb086a8
  | 8, 1, 10 => 0xf95a7adc47c740b091f01f00021c3e569eb711f1d02c23fe0004387cad3d1f1d02c21a807c000870f95a7adc47c838d41618000f95a7adc47c740ca16101f00021c3e569eb711f1d02c2382000438840f95a7adc3a05844bc0008b90e1f2b4f5b88f8e816180010e1f2b4f5b8a4d1f1d030b00021c3e55b88f8e816109a1260004387caee5a7adc3a05849fc000871051f2b4f5b88f8d416180011221c3e55b88f8e816109b00021c3e569ed196e23e3a05860004387cad3d6e23e3a05840f40000010e1f2b4f5b8a6d1f1617
  | 8, 1, 11 => 0x21c3e569eb713a23e3a0e000004387cad3d6e23e2c22edc00000870f95dcadc3a058426b800870f95e3b4f5b88f8e816180010e1f2adc47c740b084d01f00021c3e5718df9a7adc47c7420004387cad3d6e23e3a05848dc000870f95a7adc47c7407502780010e1f2b4f5b88f9099d02c300021c3ff7caee5a7adc3a05860004558910e1f2b4f5b88f8b0c0000010e1f2bb969e740b086a70010e1f2b8c69eb711f1d03510000004387cad3d6e23e1d4311c004387cad3d6e23e3a4740b0c0000010e1f2b4f666860e81617
  | 8, 1, 12 => 0x22ac387caee5a7adc2c2e0022ac387cad3d6e23e2c203e000000871079f2b4f47c740b0b8000010fa1c3e569eb711f16170010e1f2bd569eb711f1d02c30000004387caf515ba3e3a0585c004387cad3d6e1d02c247c4bc000870f95a7a3e3a06a0b086a8000001f2b4f5b88f8e80ea01ee0021c3e569eb715ba9347c7420004387cad3d6e23e3a0584814000870fa1f2b4f5b88f8e816180010e1f2b4f5b8740ca16112f00021c41469eb711f1d02c209e0004387cad3d7fadc47c740b0c000870f95a7adc47c740b088a8
  | 8, 1, 13 => 0x21c3e569eb70e80ea12ee000004387cad3d6e23e350585c00438810f95a7adc47c7408fc000870f95a7adc47c7ece816180000021c42069eb111f1d02c2e0021c3e569eb711f1f93a05860004387cad3d8fadc47c7409640000010e1f2b7069eb711f1d078d50e1f2b4f5b88f8e81611d520021c3e57a8d3d6e23e3485860004387cae31a7adc47c740b0c000870f95a7adc5148f8e816180010e1f2adc47c740d416109b00021c3e569eb711f1d02c20720004647cad3d6e2d147c740b0c000870f95a7adc47c740b08e58
  | 8, 1, 14 => 0x10e1f53e569e8f8e81610d500021c3e569eba56e23e3a058600043883ef95a7adc47c740b0c000870f95a7b3c5b88f8d416180010e1f2b4f644b711f1d02c30002324387cad3d6e23e3a047e000000870f95a7adc47c740ab3800870f95a7b025b8a4d1f1d080010e214be569eb711f1d02c300021c3e569eb7149a3e2c231221c3e569eb7168a3e3a0584754800870f95a7adc47c740b087c80011561c3e569eb711f1a82c300021c3e56a8d3d6e23e3a0586000000870f95a7adc47c58467b800870f95a7adc5268f9109d08
  | 8, 1, 15 => 0x10e1f2b4f5b8a9d1f1d02c300021c3e569eb711f2023a05860004387cad3d7b2dc47c740b0c0000010e1f2b4f5b88f88f8c470010e20a3e5718d3d6e23e3a100022ac3869eb711f1d02c209e000000870f95a7a3e3a05dc3538008d90e1f2b4f5b88f8e81618870f95a7adc47c89ce816112f2001f2b4f5b8a4d1f1d02c203e000000870d3d6e23e3a058413b8000010e1f2b4f5b88f8e813070010e1f2b4f5b88f8e816122b11aa1c3e569eb716223e3a05864004387cad3d6e23e3a058423c0000010e1f2b4f5b88f8e803e7
  | 8, 2, 0 => 0x10e20a3e569e8f8e81610d500021c3e569eb71499d02c225e000438854f95a7adc47c740b0c000870f95f034f5b88f8e816180010e1f2b4f5b88f8ee16104f00021c3e569eb711f1d02c250e0004387cad3d6e23e3a0584854000870f95a7adc47c770e816180010e1a7b3c5b88f8e816104f00021c3e569eb711f16126831221c3e5772d3d6e23e3a0584624800870f95a7adc47c7408f82780010e1f2b7369eb711f1d02c300021c3e569ebb96e23e3a05860004387cad3d6e2934f88f8e840008910e1ffbe569eb711f1d08
  | 8, 2, 1 => 0x10e1f2b4f5b8abd1f1a82c310e1f2bdb69eb711f1d02c23aa400438810f95a7adc5268f8e84000870f95a7af25b88f8e816180000021c3e578ed3d6e23e3a0e0021c3e569eb711f1d02c21d6000438828f956e23e3a058426c0007cad3d6e23e3a05849a00f80011c21c3e569eb5d1f1d02c300021c3e569eb711f1d02c21420004387cad3d712dc47c740b0c4387cad3d6e23e428740b08a598e10e1f2b4f5b88f8e81611d52000003e569eb711f1d023e03dc00000870f95a7adc47c7407fb8008c90e1f2bd469e8f8e81618
  | 8, 2, 2 => 0x10e1f2b4f5b88f8e816127f0001f2b4f63eb711f1d02c203e0004387cad3d6e23e422740b0c0008c90e1f2b4f5b8a4d1f1d08870f95ea34f5b88f8e81611892002354387cad3d6e23e3a03aa000000870f95c634f5b88f8e83800870f95a7adc47c740b081380011261c3e569eb711f1d02c300021c3e569eb70e816126825e000455871051f2b4f5b88f8b0c00087105df2b4f5b88f8e816180000021c3e569eb70e811f12ee0021c3e569eb711f1d02c21360004387cad3d8fadc47c584624000870f95a7adc5a88f8e81618
  | 8, 2, 3 => 0x10e2153e5678b711f1d02c30000004387cad3d6e29347c311c004387fef95a7adc47c740b0c000870f95c634f678b711f1d080010e1f2b4f5b8b451f1d01d50000004387cad3d6e23e3a01f1c00000870f95a7a3e3a0584353c387cad3d6e23e3a0584a60ea90010e1f2b9d69eb711f16118900022bc55870f95a7adc47c58600043869eb7157a3e3a058413c000870f95a7adc47c70cd416180010e1f2bae69eb711f1d02c311921c3e569eb711f1d02c21aa4003e569eb711f1d02c203c0640008ab0e1f2b8c69eb711f1d08
  | 8, 2, 4 => 0x10e1a7adc47c740e196104f00021c3e569ecf11f1d02c21aa000438808f95a7adc47c740b0c000870f95a7adc47c89cd416180010e1f2bdf69eb711f1d02c300021c3e569eb7122a3e3a0586220c387cad3d6e23e3a05847548008ab0e1f2adc47c740b084d80010e1f2b9069eb711f1d02c310e1f2b4f5b88f8f71d02c23aa4003e573ad3d6e23e3a058407c000870f95a7adc47c5846206a80010e1f2b4f5b8a4d1f1d004f0000004387cab711f1d02c2135c004387cad3d8fadc3a05844bc0008ab0e1f2b4f47c740b086a8
  | 8, 2, 5 => 0x10e1f2b4f5b88f8e81612b300021c3e569eb711f1d02c214a0004387cae75a7adc3a05844bc000870f95a7adc47c650c696180011221c3e5772d3d6e1d02c310e1f2b4f5b8abd1f1d02c21d6400000870f95a7af65b88f8e83800870f959e2dc47c740b084d8000f95a7adc47c740b086a01f000000455870f95a7adc47c585c003e569eb711f1d02c203c06c000870f95a7adc47c740b082280010e1f2b4f5b88f8e81611430002234387cad3d6e23e3a05860000007cad3d6e29347c74007b800870f95a7adc47c7d8e81618
  | 8, 2, 6 => 0x870f95a7adc47c860e81611d520021c3e569eb711f22b3a058600043c870f95a7adc3a05844bc000870f95a7adc47c6a0c296180010e1f2b4f5b88f8e811f20d00021c3e57a6d3d6e23e3a05860004387cad3d8123e3a05848fc000870f95dcb4f5b8740b080f80011c21c3e569eb711f1d01d500021c3e569eb70e816112e1aa00043869eb711f2273a058413c0008ab0e1f2b4f678b711f16180010e1f2b8c69eb715e23e3a10000004387cad3d6e2933a025dc004387caf51dcadc47c740b0c000870f95a7adc52a8f8e81618
  | 8, 2, 7 => 0x10e1f2b9169eb711f1d02c300021c3e569eabd1f1d02c21aa0004387cad3da1adc47c584624000870f95dcb4f5b8740d416180010e1f2b4f5b88f8e81c82c300021c3e569eb711f1d03185860004387cad3d93adc47c740b0c000870f95a7adc526740b091580010e1f2b4f5b88f8e816104100021c3e57b6d3d6e23e3a03aa000438828f95a7adc47c6dcb0c0008e10e20a34f5b88f8e816180010e1f2b4f666b711f1611890002354387cad3d6e23e3a047e0004387cae31a7adc55e8f8e84000870f95a7a3e3a0584350668
  | 8, 2, 8 => 0x10e20cbe569eb711f1d02c30001f2b4f686b711f1d02c203e0004387cad3d6e23e428584624000870f95a7adc47c740b08b680010e1f2b8c69eb711f1d038700021c3e569eb711f1d02c21a20004387cab7157a3e3a058426c000870f95a7adc56e8f8d41618870f95a7adc47c740b08ea18920021c34f5b88f8e81852c209e0004387cad3d6e27447c884e840008d70e1f2b4f5b88f8e816180010e1f2b4f5b8b451f1d023f00021c3e56b6d3d6e23e3a058600043880af95a7adc47c740b0c0007cad3d99adc47c740b080f8
  | 8, 2, 9 => 0x10e1f2b4f5b88f8e816126510e1f2bb969eb711f1d02c23aa4003e569eb711f2143a058407c000870f95a7a3e3a070cb086a80010e1f2b4f5b88f8e816120f00021c42a7cad3d6e23e37e5860004387cad3d99adc3a05844bc0008ab0e1f2b4f5b8abd1f16180010e1f2b4f5b88f8e81611a700021c3e569eb711f2132c2532000438828f95a7adc430740b0c0008c90e2103e569e8f8e816180010e1f2b4f5b88f8e814c1d510e1f2b9d69eb711f1d02c20d64004387cad3d6e23e35060cb0c000870f95a7adc47c740b08b88
  | 8, 2, 10 => 0x10e1f2b4f5b89bd1f1d02c30000004387cad3d6e23e36e585c00000870f95a7adc47c6ecb0b800870f95b234f5b88f8e816180010e1f2b4f686b70e816112f00021c3e569eb7151a3e3a05860004387cad3d6e23e3dc7407540007cad3d6e23e3a05840780880000021c3e569ecc91f1d02c2e0021c3e5772d3d6e1d033c58621c3e569eb712ca3e3a0584754800870d3d6e2b747c740b082780010e1f2adc47c740e196109b00021c3e569eb711f1d03245860004387cae31a7adc47c89ce84000870f95a7adc47c884d41618
  | 8, 2, 11 => 0x10e1f2b4f47c89ce81610d500021c3e57bcd3d6e23e3a05860004387cad3d6e2143a05844bc000870ffdf2b4f5948f8e816180011921c3e569e8f8e816123f00021c3e569ec096e23e3505860004387cad3d6e23e2c23104bc000870f95a7adc47c88ce816180000021c3e569eb711f1f63a0e00000438822f95a7adc3a0585e1c3e569eb711f1d031a584624800870f956e23e3c2740b084d80010e1f2adc47c740b084d08310e1f2b4f5b88f8e81611d438e61c3e569eb716223e3a05846248008830e1f2b4f5b88f8e80ea8
  | 8, 2, 12 => 0x10ee1c3e569eb711f1d02c300021c4147caee5a7adc3a05860004387caf6da7adc47c7408fc000870f95c634f5b88f8e8185800118e1c3e569eb711f1d02c300021c3e569eb711f1d02f45860003e569eb711f1d02c225c07c0000010e1f2ba769eb70e816170010e1f2adc47c89ce816109b00021c34f5b88f9109d02c209e00046a870f95a7adc5268f8e84000870f95a7adc47c740b08db80011c21c3e569eb711f1d023f00021c3e569eb70e816112e2520004387cad3d6e2a547c740b0c0008ab0e1f2b4f5b88f8e19618
  | 8, 2, 13 => 0x10e1f2b4f47c740c29610d510e1f2b4f5b88f8e816123e3124004387cae9da7b3c5b8740b0c000870f95a7adc47c740b086d80010e1f2b4f5b8ab11f1d02c300021c3e569eb711f1d03165860003e569eb796e23e3a058407c4387cad3d6e23e3a0650b08c490010e1f2b4f5b8b291f1d02c300021c3e569eb711f1d034e5860004387cad3d6e2d15268f8e840008ab0e1f2b4f5b88f91396180010e1f2b4f5b88f90c1d01d50000004387cad3d8123e3a047dc0043869ec096e23e3a058413c4387caf51a7adc47c740b08ea9
  | 8, 2, 14 => 0x870f95a7adc47c8b8e81611d52002244387cad3d6e23e3a0586000438810f95a7adc47c6a0b0c000870f95cab4f5b88f8e816180010e1f2b4f5b88f8e814c23f00021c3e5740e31a7adc47c7420004387cad3d6e23e3a05dcb0c000870f95a7b1f5b88f8c696180010e1f2b8c69eb715ba3e3a100021c3e569eb956e1d02c225e0004387cab711f1d030a58426c0008b90e1f2b4f5b88f8b08c480000021c3e569eb71499d022ae0021c3e569eb714da3e3a05860004387cad3d6e1d02c225c4940008e0f95edb4f5b88f8e81618
  | 8, 2, 15 => 0x21c3e569eb70e816105ee00221c387cad3d6e23e3a0586000464870f95a7adc47c6a0b0c0007cad3d6e23e3a4740b080f8000002323e569eb451f1d02c2f0e1f2b4f5b88f8e81611d43664004387cab711f1d02c213421c000870f95a7ab747c740b086a80010e1f2b4f5b88f8e816117700021c3e569eb711f22a3a0586000455870f95a7adc47c614b0c0008b8f95a7adc47c740b080f80010e1f2b4f5b8a8ce81942c300021c3e569eb711f1d01d43120004387cad3d6e23e3a058424c000870f95a7adc50e8f8e81618
  | 8, 3, 0 => 0x10e1f2b4f5b89651f1d01d500022e4387cad3d6e1d02c225e0004387cae31a7adc47c5846240008ab0e1f2bb969eb70e816180010e20434f5b88f8e816104f00021c3e5772d3d6e23e3a03aa000470870f95a7adc5268f8e8400087101df2b4f5b88f8e816180010e1f2b4f5e6b711f1d02c30000004387caee5a7adc3a0585c0043e870f95a7adc47c740b0c000870f95a7adc47c740b085a80010e1f2adc56e8f8e816109b00021c3e569eb711f1d02c203e0004387cae31a7adc47c884e84000870f95a7adc47c740b08748
  | 8, 3, 1 => 0x10e1f2bb969ecf16e1d02c300021c3e569eb711f1a82c209e0004387cad3d7b2dc56e8f8e84000870f95a7adc47c740d416180010e1f2bb95b88f8e81942c300021c3e569eb711f1d02c23c2000455870f95a7adc56e8f8b0c000870f95edb4f5b8a4d1f1d080010e1f2b4f5b88f8e80ea1c700021c3e569e8f9109d02c21aa000000870f95a7adc4de8f8e838008c90e1f2b4f5b88f8e815680000021c3e56c8d3d6e23e3a0e000004387cae69a7adc47c585c00445870f95a7adc47c7408fc000870f95c634f604b711f1d08
  | 8, 3, 2 => 0x10e1f2b9d69eb711f1942c300021c3e67cad3d6e23e3a05860000007cad3d6e23e35058407b800870f95e634f5b88f8e816180010e1f2b4f5b88f90c1d023f00021c3e569eb70e816112e22a0004387cad3d8123e3a0584354000870f95a7adc47c740b094780010e1f2bb975ad3d6e1d02c30001f2b8c69eb711f1d02c203e0004387cab711f2213a058426c0000011921c3e569e8f8e811f7870f95a7adc47c740b08ea1bb20023243869eb711f1d02c209e0004387cadf9a7adc47c740b0c000870f95a7adc47c740b08cf8
  | 8, 3, 3 => 0x10e1f2b4f5a2b111f1d02c300021c3e569ec8d6e23e3a05860004387cad3d82adc47c740b0c000870f95a7b1d5b88f8e816180010e1f2b4f5b8a4d1f1d029900021c3e57a8d3d6e23e3a03aa0004387cae31a7adc3a05844bc0000010e1a7adc47c5846202770010e1f2b4f5b88f9189d02c300021c3e569eb711f16122a3120004387cad3d6e23e3505848440008ab0e1f2b4f5b88f91096180011aa1c3e5686b711f1d02c300021c3e569eba56e23e2c23120004387cac096e23e3a058426c000870f95c334f5b88f8e81618
  | 8, 3, 4 => 0x10e1f2b4f5b88f8b090a1890002284387cad3d6e23e350586000438810f95c634f5b88f8e84000000d3d6e23e3a05841380f70000022e3e569eb71171d02c2e0021c3ea7cad3d6e23e3a05860003e569eb711f1d02c245407c0000010e1f2bb9678b70e816170010e1f2b4f5b88f8e811f18900021c3e569eb711f1d033c5860004387cad3d6e23e3a0644b0c000870f95a7adc47c740b08a480000021c3e569eb70d416112ee0022ac387cad3d812dc47c5860004387cad3d6e2af47c614b0c000870f95a7adc4848f8e81618
  | 8, 3, 5 => 0x10e2043e569e8f8e81610d500000043869eb70e816112e09de1c3e569eb716223e3a0584754800870f95a7adc3a05848a89780010e1f2b4f5b88f8fb1d030b00021c3e5772d3d6e23e3a047e0004387fef95a7adc47c6ccb0c0000010e1f2b4f5b8a1d1f1d070010e1f2b4f5b88f9171d01d500021c3e569ebf16e23e3a0586000000870f95ceadc47c650b0b800870f95dcb4f5b8abce816180000021c3e569eb711f1d02eef0e1f2b4f63eb711f1d02c215a400438854f95a7adc47c584624000870f95a7adc4cc8f90c1d08
  | 8, 3, 6 => 0x870f95a7b1f5b88f8e816118920021c4147cad3d6e23e3a0586000438810f956e23e3a058426c0000010e1f2b4f5b89e0e816170010e1f2b4f5b88f8e80ea1b300022dc387cad3d6e23e3a0586000000871019f2b4f5b88f8b0b800870f95a7a3e3a05843506580010e214b4f686b711f1d02c300021c3e569eb711f1d02c20020004387cad3d6e23e448740b0c000854f95a7adc47c740b080f8870f95a7adc47c740c69611d52002374387caee5a7adc3a0586000464870f95c634f5b88f8e840007cad3d6e23e3a05848500f8
  | 8, 3, 7 => 0x11921c3e55b88f8e816109b00021c3e569eb711f16127e312000455871021f2b4f5b88f8b0c000870f95c634f5b88f8e802780010e2153e569eb70e816112f00021c3e575cd3da1adc3a05860004387cad3d6e1d02c24284bc000870f95a7adc5268f8e818980010e1f2b4f5b88f8e81610550000004387cae31a7adc47c311c004387cad3d6e23e41c740b0c000870f95a7adc5268f90c1d080011921c3e569e8f8e81610d500021c3e5772d3d6e1d038658621c4207cad3d6e23e3a0584754800870f95a7adc47c5846204d8
  | 8, 3, 8 => 0x11922ac387cad3d6e23e2c300021c3e569e8f8e81610d409e0003e569eb711f1d02c24fc07c000870ffdf2b4f5b88f8b08c480010e1f2bb969eb71139d02c310e1f2b4f5b88f8e816123e3aa400000870f95a7adc47c740a3b800870f95ea34f5b88f8e811f80000021c3e569e8f8b08c40d4f0e1f2b4f5b88f8e81942c23aa4000007cae31a7adc47c74007bc387cae75a7adc47c740b08c490010e1f2b4f5b88f8e80ea1bb00021c3e56fed3da1adc47c742000457870f95a7adc47c740b0c0007cad3d6e23e3a05842680f8
  | 8, 3, 9 => 0x21c3e569eb711f1d02c2e0021c3e569eb7128a3e3a05860003ff7cad3d6e23e3a058407c0000010e1f2b8c69eb70e809770011aa1c3e569eb711f1a82c30000003e569e8f8e81610d403dc004387cab711f1d02c213413c000870f956e24947c740b084d80010e1f2b4f66eb711f1d02c300021c3e569eb70e816112e136000000870f956e23e2c231026b800870f95a7b415b88f8e816180010e1f2b6a69eb711f1d02c300021c3e569eb7149a3e3a03120004387cad3d6e28147c740b0c0008e70e1f2b4f5b88f8e81618
  | 8, 3, 10 => 0x22abe569eb711f16101ee0021c3ff7cad3d6e1d02c225e0004387cad3d6e2d147c6a0b0c0000010e1f2b4f3a05844b86a70010e1f2bb969eb70e81852c300022ac387cad3d6e23e2c20160004387cad3d8cadc47c6a0b0c0008ab0e1f2b4f5b88f8b082780010e1f2b4f5b88f9171d023f00021c3e5772d3d6e29347c742000000870f95a7adc47c58402b8008c90e1f2b4f6668f8e816180011561c3e569eb711f1d02c30000003e55b88f8e816109a03dc0045a870f95a7adc47c740b0c000870f95a7adc3a05849f8978
  | 8, 3, 11 => 0x10e1a7adc5a28f8e816104f00021c3e569eb711f1d02c22d20004387caee5a7adc56e740b0c0000011561c3e569eb70b089770010e1f2b4f5b88f8e818d1d500021c3e569eb716223e3a03aa0004387cadd9a7adc47c740b0c000870f95ceb4f63eb711f16180010e1f2b4f5b88f8e816128900021c34f5b88f8e816104e09200046a870d3d6e23e3a058413c000870f95a7adc47c740b081880000021c3e55b8740b089709ae0021c3e575ad3d6e23e3a05860004387cae61a7adc47c6a0b0c000870f95a7b3c5b88f8e81618
  | 8, 3, 12 => 0x21c3e569ec356e23e2c2e0021c3e569eb711f2263a05860004387cad3d6e2bc47c740b0c000871079f2bdb69e8f8e816180010e1f2b4f5b88f8b08c416d00021c3f37cad3d6e23e3a05860004387cad3d6e23e3a0584384000870f95a7adc47c740b086680010e1f2b4f5b88f90f1d02c300021c3e569eb71172273a058621c3e569eb7149a3e3a0584754800870f95ea34f5b8a4d1f1d080010e1f2b4f5b88f8e816113700021c4207cad3d6e23e3a03aa0004387cad3d6e23e3a05840740000011421c3e569eb711f1617
  | 8, 3, 13 => 0x11ba1c3e569eb711f1d02c300021c3e5794d3d6e23e3a05860004387f4f95a7adc47c740b0c000870f95dcb4f604b70e81618870f95a7b025b88f8e81610b520021c3e569eb7149a3e45c7420004387caf6da7adc47c6a0b0c000870f95a7adc47c7408f8ea80010e1f2b4f6248f8e81942c300021c3e569eb714323e3a05860004387cad3d6e2b447c740b0c000870f95a7adc47c740ca0ea80010e1f2b4f5b8abd1f1d02c300021c3e5772d3d6e2213a05860004387cad3d6e23e2c23105c40008e10e1f2b4f5b88f8d41618
  | 8, 3, 14 => 0x10e1edb4f5b88f8e816104f00021c3e569eb711f1d02c21060004387cae31a7adc5a28f8e840000010e1f2bb95b8884e816170010e1f2b5169eb711f1d02c30002354387cad3d1f1d02c21aa0004387cad3d6e23e3a070cb0c4387cad3d6e23e3a05846209790010e1f2b4f47c790e81610d500021c3e56b6d3d6e1d02c225e0004387cad3d6e23e3a06dcb0c000870f95a7adc47c740dd96180011c21c34f5b88f8e816104f000235438854f956e23e3a058600046a870f95c634f5b88f8e844387cad3d6e23e3a05849a0ea9
  | 8, 3, 15 => 0x10e2103e569eb711f1d023f00021c3e569eb711f2273a05860004387cad3d68a3e3a0584354000870fc5f2b4f5b88f8e816180010e1f2bb35b88f9171d02c30000004387cad3d6523e3a0585c00438842f95a7adc47c740b0c000870f95a7adc5269891f1d080010e1f2b4f5b88f8e818d23f0002354387cab711f1d02c213621c3e569ec7d6e23e3a0584754800870f95a7adc5368f90c16180010e1f2b5669e8f8e81610d500021c3e569eb716223e3a047e0004387cad3d6e23e350584a64000870f95a7adc47c784e81618
  | 8, 4, 0 => 0x10e1f2bd469eb111f1d02c300021c3e56ecd3d9e2dc47c7420004387cad3d6e23e3a0584014000870f95a7adc47c804e816180010e1f2b4f5b88f8e816125910e1f2b9d69eb711f1d02c23aa40043869eb711f1d02c253013c000870f95a7adc47c7408f91c80000021c3e569ec7d1f18d2c2e0021c4087caee5a7adc3a05860004387cab7168a3e3a058426c000870f95a7adc4e28f8e816180011aa2ac387cad3d6e23e2c300021c3e569eb711f1d02c2236000000870f95bb34f5b88f8e838000010e1f2b4f636b711f1617
  | 8, 4, 1 => 0x10e1f2b4f5b88f8e818a2c30000004387cad3d6e2bc47c741c004387cad3d6e23e328584854000870f95a7adc47c740c296180011ca2ac387cad3d6e23e2c300021c3e569ed096e23e3a058621c3e569eb711f1d02c23a8354800870f95a7adc47c740b080180011921c3e5772d3d6e1d02c300021c3e569eb70e817a2c225e000470870f95c634f5b88f8e840000010e1f2b4f5b88f8df96170011221c3e569eb711f16118900021c3e569eb711f1d032847e000455870f95a7adc5a28f8b0c000870f95a7adc5268f8e80ea8
  | 8, 4, 2 => 0x10e1f2bb969eb70e816104f0000004387f4f95a7adc47c741c00000870f95dcb4f5b858462380087d0e1f2b4f5b88f8b08c480010e1f2b4f5b88f8b080f0150002384387cad3d1f1d02c21aa0004387cad3d6e23e2c231007c000890f95a7adc47c740b080f80010e1f2bd469eb711f1d027700021c3e569eb711f1e83a05860004387caf6dc634f5b88f8e844387e0f95a7adc47c740b08ea90010e1f2b4f5b88f90c1a82c300021c3e569eb711f1d02c23260004387cad3d6e23e2c23105dc000870f95a7adc47c7bce81618
  | 8, 4, 3 => 0x10e1a7adc47c860e816104f00021c3e569eb711f1a82c23120000007caee5a7adc3a058407b8008910e1f2b4f5b8740b089780010e1f2ba069eb711f1d02c300021c3e5734d3d6e23e3a05860004387cad3d6e23e3a058452c000870f95a7adc56e8f8e816180010e1f2b4f5b8a4d1f1d031b00021c3e57b6d3d1f1d02c21aa0004387cad3d98adc47c740b0c000870f95a7adc588a4d1f1d080010e1f2b4f5b88f8e816108700021cc3869eb711f1d02c209e000470870f956e23e3a058426c000870f95a7adc47c7409a0ea8
  | 8, 4, 4 => 0x10e1f2b4f5b88f9109d02c300021c4257cad3d6e23e3a0586000455870f95edb4f5b88f8b0c0007cad3d6e23e3a06a0b080f80010e1f2b4f5b8740b089701f00021c3e569ec7d6e23e3a03aa0004387cad3d6e23e40c740ca44387cad3d99adc47c740b08ea90010e1f2b8c69eb711f1d029900021c3e569eb711f2123a05860004387cad3d6e23e3a060cb0c000871081f2b4f5b8a4d1f1d080011c22ac387cad3d6e23e2c3000234c387cad3d6e23e3a058621c3e569eb711f22e3a05844bc800870f95edadc47c740b084d8
  | 8, 4, 5 => 0xf99f2b4f5b88f8e816101f00021c3e569eb715623e45c5860004387cad3da2adc47c740b0c000870f95dcb4f5b8af8e816180010e1f2b4f5b8a4d1f1d023f00021c3e569ec096e23e3a05860004387cab711f1d02c253026c000870f95a7adc5268f8e819480010e1a7adc47c740b08c404f0000004387cad3d6e2343a0585c00438818f95a7adc47c740b0c000870f95a7a3e3a0584a606a80010e1f2b4f5b88f8e81822c310e1f2b4f686b711f1d02c23aa4004387caee5a7adc47c6a0b0c4387cad3d74adc47c740b08c49
  | 8, 4, 6 => 0x10e1f2b4f5b89f11f1d02c300021c3e569eb711f22c3a05860004387cad3d6e23e3a025c42c0007cad3d6e24247c740b080f80010e1dcb4f5b88f8e816104f00022ac387cad3d6e23e2c25320004387cad3d80adc47c740b0c0000010e1f2b4f5b88f8e812c70010e1f2b9d69eb711f1d01d500021c3e569eb711f1d023e46a0004387cae31a7adc47c7401c4000870f956e23e3a05842684b80010e1f2b4f5b8740d416112f00021c3e5718d3d6e23e33858621c3e569eb711f2143a05847548000010e20a34f5b889ce81617
  | 8, 4, 7 => 0x10e2033e569eb711f1d02c300021c3e569eb711f1d02ce58621c3e569eb711f1d02c23a84bc800870fc1f2b4f5b88f8e80ea80011561c3e569eb711f1612a500021c3e57a8d3d6e23e3505860004387cad3d6e23e3a04d08fc000870f95a7adc47c740a610a80010e1f2b4f5b88f8e81842c300021c3e5718d3d6e23e4307420004387cad3d86adc56e8f8b0c000870f95a7adc47c7407506a80010e1f2b9d5b88f8e81942c300021c3e569eca96e23e3a05860004387cad3d6e23e3a058499c000870f95a7b2d5b88f8e81618
  | 8, 4, 8 => 0x10e1f2b4f63eb711f16121500021c4207cad3d6223e3a05860004387cad3d6e23e45c6a0b0c000870f51a7adc47c740b082780010e1f2b4f63eb711f1d023f00020a3e569eb711f1d02c203e0004387cad3d6e23e3a058432c000870f95c634f5b88f8e80c480010e1f2bc7772d3d6e23e3a100021c3e55b88f90c1d02c2136000438810f95a7adc47c740b0c000870f95a7a3e430740b086a80000021c3e569eb711f1b32c2e0021c3ff69eb711f1d02c24fe0000008aaf95a7adc47c70cb0b800871051f2b4f5b88f8b08c48
  | 8, 4, 9 => 0x870f95a7adc47c740b08ea1c120021c3e569ed0d6e23e3a03aa22e4387cad3d6e23e3a0584754800870f956e23e3a05846204d80010e20a3e569eb70e816112f00021c3e569eb711f21d3a05860004387caee5c634f5b88f8e84000871045f2bdb69eb70e816180011aa1c3e5772d3d6e1d02c300021c3e569eccd6e23e3a03aa0004387cad3d6e23e3a05309fc000870f95a7a3e3a05846206a80010e1f2b4f5b8ad91f1d02c30002324387cad3d6e23e3a0586000455870f95a7adc47c860b0c0008e10e1edb4f5b88f8e81618
  | 8, 4, 10 => 0x21c3e5718d3d6e23e338e0021c40e7cad3d6e23e3a05860004387cad3d6e23e4287407540008ab0e1f2b4f5b88f8b08c480010e1f2bd469ec7d1f1d02c300021c3e569eb711f1d02c209e0004387cad3d6223e3a05848fc000870f95dcb4f47c740b086a80010e1f2b4f5b89251f1d02c300021c3e5772d3d6e2d13a05860004387cad3d99a3e430740b0c0000010e1f2b4f5b88f8b080a70000021c3e569eb711f161188e0021c3e569eb7128a3e2c231200043869eb711f22e3a058413c000870f95ceb4f5b88f8e811f8
  | 8, 4, 11 => 0x1155f2b4f5b88f8e816101f0002353e569ed0d6e23e3a05860004387cad3d9e2dc47c584624000870f95e4bb969eb70e81618000002354387caee56e1d02c2e0021c3e569eb711f1d02c23620000007cad3d6e23e3a058407b800870f95e7b4f5b88f8e816180010e1f2b4f5b8b351f1d02c300021c3e569ec696e23e3a05860004387caee56e23e3a058426c000870f95a7adc5868f8e816180010e1f2b4f5b8a4d1f1d026900021c3e569eb711f1d023e1aa0004387cad3d6e23e3a058402c0000010e209b4f5b88f8e81617
  | 8, 4, 12 => 0x10e1f2b4f5b88f8e816111f00021c3e569eb711f1d01d425e0004387cad3d8fadc5268f8e840000011561c3e569eb711f15270000021c3e569eb70e816112ee001f2b4f678b711f1d02c203e0004387cad3d6e23e350584754000870f95a7adc47c740b081080011721c4147cad3d6e1d02c310e1f2b8c69eb711f1d02c23aa4004387caf51c634f5b88f8e840008ab0e1f2bb969eb711f16180010e1f2b4f5b88f8e816126f00021c3e569e8f8e81610d418e21c3e569eb711f1d02c23a872c800870f95a7adc47c740b09088
  | 8, 4, 13 => 0x10e1fc3e569eb711f1d02c300021c3e5718d3d6e23e45c7420004387cad3d6e23e3a058458c000870f95ea2dc47c740b084d80010e1f2b4f656b711f1d02c300021c3e569eb715f23e3a0586000470870f95dcb4f5b8740b0c0008a10e1f2b4f5b88f8e816180000021c3ff69eb711f1d027ee002254387cad3d6e23e3a05860004387caf51a7a3e3a0584354000870f95a7a4d47c740b086a80010e2143e569eb711f1d02c300022ac387cad3d6e1d02c225e0004387cae8da7adc47c740b0c000870f95a7adc47c584620b48
  | 8, 4, 14 => 0x11561c3e57a8d3d6e23e2c300021c3e569eb716223e3505860004387cad3da1adc47c7408fc4387cad3d6e23e3a0584620b890010e1f2b4f5b88f8e816122500021c3e569ec356e23e3a05860004387cae75a7adc5268f8e84000870d3d6e23e3a0584750278000f95a7adc47c740b080f01d10e1f2b4f5b88f8e81611882da61c3e569eb711f1d02c2454754800870f95edbb969eb70e816180010e1f2b4f5b88f8e816120b00021c3e569ecf16e1d02c225e0000008d4f95a1adc47c740b0b800870f95a7b335b88f8e811f8
  | 8, 4, 15 => 0x11721c3e569eb711f1d01d500021c4207cad3d6e23e3505860004387cad3d6e2cf47c740b0c000870f95a7adc47c850e811f88910e1f2b4f5b88f8e816100f20021c3e55b88f9171d02c21360000008710a1f2adc47c740b0b800870f95a7adc5268f8e806a80000021c3e5746b711f1d02c2e0021c3e569eb711f2083a058621c3e569ebb96e23e3a05847548000010e1f2b4f5b88e4e816170010e1f2b4f5b89f91f1d02c300021c3e569eb711f1a831a5860004387cad3d1f22e3a0584354000870f95a7adc55e8f8b08c48
  | 8, 5, 0 => 0x10e1f2b4f5b8aa91f1a82c300021c3e56e0d3d6e23e3a047e00043869eb711f1d031a58413c0000010e1f2b4f5888f8e811f70011561c3e569eb711f22e2c300021c34f5b8b111f1d02c209e0004387cad3d6e23e386584624000870f95a7adc47c740b083580010e1f2bb969eb70e816129900021c3e569eb711f2142c242a0004387cad3d6e23e3a03a8704438854f95a7adc47c740b08ea9000f95a7adc55e8f8e816101f00021c3e569eb711f21f3a05860004387caee5d2b4f5b8740b0c4387cad3d6e23e3a0584850ea9
  | 8, 5, 1 => 0x10e1f2b4f5b88f8e81610490002354387cad3d6e23e3a05860004387cae31a7adc47c740754000870f95a7adc47c89cb08c480010e1f2b4f5b88f8e80ea1cb0001f2b5169eb711f1d02c203e0004387cad3d6e23e3c8740b0c000870f95a7adc47c82ce816180010e1f2b4f5b88f8e816120d00021c3e569eb711f1d023e25e0003e569eb711f1d038658407c4387cad3d6e23e3a05847504d90010e1f2b4f5b88f8d416123f00021c42069eb711f1d02c209e0004387cad3d6e23e350650b0c000870f95a7adc55e740b08978
  | 8, 5, 2 => 0x10e1a7adc47c740b091f04f0001f2b4f5b88f9139d02c203e00043869eb711f1d032858413c000870f95a7b1f47c740c696180010e1f2b4f5b8740e196112f00021c3f67cad3d6e23e3a047e00045f8ab0e1f2b4f5b88f8b0c000870f95a7b195b88f8e816180010e1f2b4f5b88f8e811f2230000004387cad3d6e23e3503a9c004387cad59a7adc47c740b0c000870f95e8b4f6868f8e816180010e1f2b4f690b711f1d02c300021c3e569eccd6e29347c74221c3e569eb711f1d02c24fc754800870f95a7b1b5b88f8e81618
  | 8, 5, 3 => 0x10e1f2b8c69eb716223e3a100021c3e569eb711f1852c23120004387cad81a7adc47c740b0c000870f95a7adc5268f90a1d080010e1f2b4f5b88f8e81bf2c30002394387cad3d6e23e3a05860004387cab711f1d02c23a826c000871019f2bdb69eb711f16180010e1f2bb969eb710c1d02c300021c3e5730d3d6e23e3a058621c3ff7cad3d6e23e3a0584754800870f95bfb4f5b88f8e816180010e1f2b4f680b711f1d02c300021c3e569eb7168a3e3a05860004387cad3d1f1d02c23a8354000870f95a7b435b8a4d1f1d08
  | 8, 5, 4 => 0x10e1f2b4f5b88f8e816121300022ec387cad3d6e29347c7420004387cad3d6e23e3a047c7fc0008ab0e1f2b4f5b88f8b08ea80011221c3e569eb711f1d029900021c3e569eb70e816112e2360004387caf25a7adc47c740b0c000870f95a7adc47c740b091480011721c3e569eb711f1d023f00021c3e569eb71139d02c225e0004387cad3d6e2bd47c740b0c000870f95c634f5b88f8e818d80010e1f2b4f5e0b711f1d02c300000043869eb711f1d01d409dc004387cad3d6e23e3a0454754000870f95a7adc47c740b095c8
  | 8, 5, 5 => 0x10e1f2b4f5b8b4d1f1d02c300021c3e569eb711f1d02143aa0004387cad3d9923e45c740b0c000870f95a7a3e3a0634b086a80010e1f2b4f5b8b5d1f1d02c300021c3e569eb111f1d02c21aa0004387cad3d6e23e3a047c8dc000870f95a7adc47c740b080b80010e1f2bb969eb70e816118900021c3e569ebb96e23e3a03aa0003e569eb711f1d030a58407c000870f956e23e3a05b8b084d80010e2103e5718d3d6e23e3a100021c3e57aed3d6e23e3a058600043885af95c634f5b88f8e840000010e1f2b4f5b89f91f1d07
  | 8, 5, 6 => 0x10e1f2b4f5b88f90b1d02c300021c3e5718d3d6e23e3a0652000464870f95a7adc468740b0c000870f95a7adc3a0614b089780010e1f2bb969eb70e816105f0002384387cad3d6e23e3a0586000438840f95a7a3e3a0584354000870f95ed3b969eb70e816180010e1f2adc47c740c696109b00021c3e569eb7149a3e3a025e000000870f95a7adc47c8508538008710a9f2b4f5b88f8e80ea80010e1f2b4f5b8add1f16118900021c3e569eb7149a3e3505860004387cab716223e3a058426c000870f95a7adc56a8f8e81618
  | 8, 5, 7 => 0x10e1a7adc5268f8e816104f00021c3e569eb716aa3e3a05860004387cad3d6e2a047c740b0c000870f95a7adc47c7407504d80000021c42969eb711f1d02c2e000004387cad3d6e23e35047dc004387cad3d6e23e442584624000870f95a7b475b88f8e816180010e1f2bdb69eb711f1d02c300022ac387cad3d6e23e31a5860004387cad3d6e1e83a05844bc000870f95ccb4f5b88f8e81618000f95a7adc56e8f8e816101f00022ac387cad3d6e2c447c5860004387cae31a7adc47c7408fc000871081f2adc47c740b084d8
  | 8, 5, 8 => 0x10e1f2adc47c740b091f09b0002344387cad3d6e23e3a05860003e569eb711f2213a058407c000870f95a7adc47c7409f8ea80010e1f2b4f666b111f1d02c300021c3e55b88f8e81942c21360004387cad3d6e2b73a05844bc000870f95a7b025b88f8b08c480000021c3e569eb711f1a42c2e0021c3e569eb71172183a05860004387cad3d1f1d02c247c354000870f95a7adc47c6a0b093480010e1f2b4f47c740ca1610d500022ac38840f95a7adc47c58600043869eb711f1d02c209c134000870f95a7b145b88f8e81618
  | 8, 5, 9 => 0x21c3e569eb711f1cb2c2e0021c3ff7cad3d6e23e3a03aa000000870f95bfb4f5b88f8e83800870f95ea3b969eb70e816180011561c3e569eb711f1942c30001f2b4f604b711f1d02c203e0004387cad3d6e23e3a0600b0c0000010e1f2b4f47c7407506a70000021c34f5b88f8e811f04ee0021c3e569eb711f1d02c25320004387cad3d6e23e3a047c8ac0008b90e1f2b4f5b8a4d1f1d080010e1f2bce69eb711f1d02c300021c3e574ad3d6e23e3a0586000000870f95d734f5b8740b0b8008c30e1f2b4f5b88f8e81618
  | 8, 5, 10 => 0x870f95b234f5b88f8e81611d520021c3e569eb711f1ee3a05860004387dcf95a7adc47c740b0c000870f95e3b4f5b8a4d1f1d080010e1f2b4f5b8884e816112f00021c3e569eb711f1d02c201e000000870f956e23e3a03a826b800870f95a7b3a5b88f8e816180010e1f2b4f63eb711f1a82c300000043869eb711f1dc2c209dc00438836f95a7adc47c740b0c000870f95c62dc47c740b093480011561c3e569eb711f16123f00021c34f5b88f8e816126809e0004387cad3d6e23e3a0584824000870f95a7adc47c740b084b8
  | 8, 5, 11 => 0x10e1f2b4f5b88f8e81b32c300021c3e5772d3d6e22e3a05860004387cad3d8dadc5a28f8b0c00087103df2b4f5b88f8e81618001155f2b4f5b88f8e81c32c300021c42a69ecf16e23e3a05860004387cad3d6e23e42e740b0c0000011561c3e569eb711f0ea70010e208be569eb711f1d02c300021c42a7cad3d6e23e3a047e0004387cad3d812dc3a05844bc000870f95a7adc47c7408f90a80010e21bbe569eb711f1d02c300021c3e569eb711f1d02c254a000441870f95a7adc47c740b0c0000010e1f2b4f5b88f8e815c7
  | 8, 5, 12 => 0x10e1f2b4f5b88f8d41610d500021c3e569eb711f1d023e136000438838f95a7adc47c740b0c0000010e1f2b4f5b8a4d1f1a870010e61c3e569eb711f1d02c30001f2b4f5b88f8e81672c203e0004387cae9da7adc47c740b0c0000010e1f2bd4772b70e816170010e2043e569eb711f16118900021c3e569ec496e23e3a058600043869ec7d6e23e3a058413c00088b0e1f2b4f5b88f8e816180010e1f2b8c69eb7149a3e3a100021c3e573ad3d6e23e35058621c3e569eb711f1d02c23a86dc800870f95a7adc47c740b08388
  | 8, 5, 13 => 0x10e2103e569eb711f1bb2c30000004387cad3d93adc3a0585c004387cad3d6e23e3a05840d4000870f95a7adc47c7409f91f80010e1ceb4f5b88f8e816104f00021c3e55b8a4d1f1d02c21360004387cad3d9dadc47c740b0c000870f95a7adc47c740b085680011961c3e569eb711f1d02c300021c3e569eb713f23e44e742000464870f95a7adc47c584624000810f95a7adc47c740b080f80010e1f2b4f5b88f8e81892c300021c3e569eb7149a3e3a01f20004387cad3d6e23e430740b0c000870f95a7a9347c740b086a8
  | 8, 5, 14 => 0x10e1ffbe569eb711f1d023f00021c3e569eb711f1d02c23122244387cad3d6e23e3a05847548008ab0e1f2b4f5b8a4d1f16180010e2043e569eb70e816112f0000004387cad3d1f1d023e1a9c0043869eb711f1d02c21a813c0000010e1f2b5b69eb70e81617001191f2b4f5b88f8e816101f00021c3e569ed296e23e3a0586000000870d3d6e29347c74013b800870f95a7adc55e8f8ca16180010e1f2b4f5b8a4d1f1d022b00021c4267cad3d6e23e3a05860000008710a99e2dc47c740b0b800870f95c634f5b88f8e81348
  | 8, 5, 15 => 0x1f2b4f5b88f8b080f014e0021c3e569eb7156a3e3a0586000438854f95a7adc5268f8e84000000f95a7adc47c5846200f70010e1f2b8c69ec7d6e23e3a100021c3e57b4d3d6e23e3a05860004387cad3d6e2cb47c740b0c000870f95a7adc5268f8e810a80010e1f2adc47c740b093409b00021c3e5718d3d6e23e3a06720004387cad3d6e23e440740b0c0000010e1f2adc47c7408f84d70010e1f2b4f47c740b09340d500021c3e569eb711f16118809e0004387cad3d6e23e3a05840540008b30e1f2b4f5b88f8e81618
  | 8, 6, 0 => 0x10e1f2b4f5b89651f1d02c30000004387cad3d6e2a33a0585c004387cad3d6e28747c8b8e84000870f95b3b4f5b88f8e816180010e1f2bb969eb70e816127100021c3e5772d3d6e23e3a0586000000870f95c62dc47c7409a38000011561c3e569eb711f11f7870f95a7b3c5b88f8e816118920021c3e569eb711f1d03205860004387caee5a7adc3a05847540007cad3d6e23e3a05841380f80010e1f2b4f5b88f8e816105f00021c3e569eccd6e23e35058621c3e569eb711f1d02c23a807c8008c90e1f2b4f5b8740b08978
  | 8, 6, 1 => 0x10e1f2b1f5b88f8e816109b00021c3e569eb70e816112e09e0004387cad3d6e29347c74026c0008ab0e1f2b4f5b88f8e81528870f95a7adc47c740d41611d520021c3ec7cad3d6e23e3a05860004387cad3d6e23e3a05846b40000010e1f2b4f5b85846209770010e1f2b4f5b88f8e81611c70000004387cad3d6e23e3a0549c004387cad3d8fa3e3a0584354000870f95b234f5b88f8e80ea80010e1f2b4f686b711f1a82c30000004387cad296e23e3a0585e2e4387cad3d6e23e3a05844bc8008ab0e1f2b4f5b88f8b09348
  | 8, 6, 2 => 0x10e1f2bb969eb71621d02c30000003e569eb70e816112e03dc004387cad3d6e23e2c231058c000870f95a7adc47c740b088580010e1f2b4f5b88f8e80ea1b70000004387cad3d6e23e3a00e1c004387cad3d6e23e3a0718b0c000870f95a7a3e3a05843506080000021c3e569eb711f19c2c2e0021c3e569eb711f1d02c218e0004387cad3d6e23e3a058401c000870d3d99adc47c740b082780010e1f2b4f666b711f1d026100021c3e569eb711f21435058600043882ef95a7adc5268f8e84000870f95ceb8c69eb711f1d08
  | 8, 6, 3 => 0x10e1f2b4f67eb711f1d02c300021c3ff7cad3d6e29347c74200043869eb711f2143a058413c000870f95a7adc3a05842684380000021c3e569ea4d1f1d00d4e0021c4207caee5a7adc3a05860004387cae756e23e3a058426c000870f95ea34f5b88f8e816180010e1f2b4f5b89351f1d02c300021c3fa7caf6da7adc47c7420004387cae75a7a3e3a05843540008ab0e1f2b4f63eb711f16180010e1a7b435b88f8e816104f00021c3e5772d3d6e1d031a5860004387cae31a7adc47c740354000870f95a7adc5268f8e813f8
  | 8, 6, 4 => 0x10e1f2b4f5b88f9171d02c30002244387cad3d6e23e3a03aa0000008ab0e1f2b4f5b8a4d1f3800870f95dcb4f5b8740ca16180011561c3e569eb711f2322c300021c3e5758d3d6e23e3a05860004387caf45a7adc47c740b0c0008eb0e1f2b4f5b88f8e816180011561c3e573ad3d6e23e2c300021c3e55b88f8e81610d413600045c7cad3d6e23e45c740b0c000870f95dcb3c5b88f8e816180010e1f2b4f5b8740b089711f0000004387cab7149a3e3a0135c004387cad3d6e23e3505844bc000870f95a7adc5568f8e81618
  | 8, 6, 5 => 0x21c3e5718d3da1adc47c742000000870f95dcb4f5b8740753800870f95a7adc4f08f8e816180010e1f2b4f5b88f8e80ea01f10e20a3e569eb711f1d02c23aa4004387cad3d6e23e3a05846cc000870f95a7adc47c740b08fb80010e1f2b4f5b89bd1f1d023f0000004387cab70e816109a10dc004387cae31a7b335b88f8e84000870d3d6e23e3a05844b82788d51921c3e569eb711f1d02c320022ac387cad3d6e23e2c21aa0004387cad3d7d2dc47c740b0c000870f95dcb4f5b8740b091f8
  | 9, 0, 0 => 0x870f95a7b435b88f8e81618870f95a7b335b88f8e81618870f95a7adc47c740b086a80010e1f2b4f5b8a4d1f1d07870f95ceb4f5b88f8e81618870f95a7b1f5b88f8e81618870f95a7adc47c740b093480010e1f2b4f5b88f8e811f7870f95a7adc5268f8e816180010e1f2b4f5b88f8e80ea7870f95a7adc47c740b091f8870f95a7adc47c740ca1618871081f2b4f5b88f8e81618870f95a7adc47c740c69618870f95a7adc5888f8e81618870f95a7adc47c740b08ea8
  | 9, 0, 1 => 0x11561c3e569eb711f16170010e1f2adc47c740b084d7870ffdf2b4f5b88f8e816180010e1f2b4f47c740b086a7870f95a7adc47c740b093f80010e1f2b8c69eb711f1d07870f95a7adc47c740b084d88710a9f2b4f5b88f8e81618870f95a7adc47c740b090a80010e1a7adc47c740b08277870f95a7adc47c740b091580010e1f2b4f5b88f8d41617870f95c634f5b88f8e816188b90e1f2b4f5b88f8e81618870f95a7adc47c740b08978870f95a7adc47c850e81618
  | 9, 0, 2 => 0x871021f2b4f5b88f8e81618870f95a7b025b88f8e81618870f95a7adc47c884e81618870f95a7adc56e8f8e81618870f95a7adc47c740c29618870f95a7adc47c89ce81618870f95a7adc47c740e19618870f95a7adc55e8f8e81618870f95a7b3c5b88f8e816188ab0e1f2b4f5b88f8e816180010e1f2b4f5b88f8e81617871051f2b4f5b88f8e81618870f95a7adc47c740d416180010e1f2bb969eb70e81617870f95a7adc47c740b080f88910e1f2b4f5b88f8e81618
  | 9, 0, 3 => 0x870f95a7adc47c8b8e81618870f95ea34f5b88f8e81618870f95dcb4f5b88f8e81618870f95a7adc47c740b08c48870f95a7adc47c860e81618870f95a7adc47c740b094c8870f95edb4f5b88f8e816188e10e1f2b4f5b88f8e81618870f95a7adc5a28f8e816188d50e1f2b4f5b88f8e816180010e1f2b4f5b8740b08977000f95a7adc47c740b080f7870f95a7adc47c740b082780010e1f2b4f5b88f8b08c478c90e1f2b4f5b88f8e81618
  | 10, 0, 0 => 0x10e1f2b4f5b88f8e81617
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
  | 0, 0 => 0x71fc38e634ccccd34cc2800001ffe1fc0f07ffffffffffc00000fff0fe07830f0f0c30f26000007ff87f03c1800000000000000000ffff801fc03fc0fc038000001ffe003fffe0001ffe003c00000000fffffff0000000fffe0000000000000007ffffffffff
  | 0, 1 => 0x3ffffffffffffffffffff800001fffffffffe0000000000000000fff0000000fffffff0000000000007ff00007fff8007ff0000003f00007fe03fc03f03fc7800000001e03f0f9e1e1e79e1b000000000f01f87c000000000000000071c078e3396666659667a
  | 0, 2 => 0xfffffc0ffff801fc03fc0fc0387ffffe0000000001ffffffffffffffff000000000000ff03f00e001ffffff800ffff80007ff800f00fffc00000000000003ffc007fffffe001ffffffe0000001fffffffff0000000000ffffffffffffffff800000000000000007fff
  | 0, 3 => 0xf0fe00003c07e1f3c3c3cf3c36787f000000000001e1e1e79e1b003c78e380f1c672cccccb2ccf401e3c00000000006666659667aff0e1c71fc38e634ccccd34cc2ff870e0000000000666669a66143c07ffff0fe07830f0f0c30f261e03f800000000007878618793
  | 0, 4 => 0xfffffc0000000003fffffffffffffffe00000000000000000000000000fff0000000fffffff00000000000000000007ffffff8000ff0000003ff80003fffc003ff87f80000000000001fffe001ffc000000fc0001ff80ff00fc0ff1e0000000000000007f807e07f8f
  | 0, 5 => 0xfffffc003ff801fc00000000380078f00001e000e4000000001c3fc387000f0e000d0000000000001ffffff800ffff80007ff800f00fffc000007fffc0000000007ffffffffffffffffffffffffffffffffffffffffff00000000001ffffffff87f03c1fffffffffff
  | 0, 6 => 0xff0000003c3800000000000cc00780ffffe1fc0f061e1e1861e4c3c07f0000fe078300000000f27fffff8007ffffff8000000007ffffffc003ff801fc03fc0fc0387ffffe07fffc00fe01fe07e01c3fffff000fffffff0000000fffffffff8007ffffff8000000007f
  | 0, 7 => 0xf1e38e03c719cb33332cb33d0078f00001e38ce4000000199e8000000000f000000000000cce1fffff800787ffff8000000198fff0e1c003c38e634ccccd34cc2ff870e38fe1c731a666669a6617fc387fffffe3f8f0f0f0c33f2ffe1c38007871cc680000001985
  | 0, 8 => 0xff0000003ff800000000003ff80078f00001e3ffe40000001fffc00000000001ff80ff00fc0ff1e000007e0000ffc07f807e07f8f000000000007fe000000003fc7f87f00001e03f0f9e1e1e79e1b3c3f80000f01f87c0000000f0d801e3c000078e3396666659667a
  | 0, 9 => 0xffffffffc0000003ffffffc0007ffffe001fffffffffffffffffffffff000fffffff0000000fffffffff8007ffffff80000000000fffffc00000000000000000000000001fffffffffe0000000000000000000fffffff00000000001fe0000007ff00007fff8007ff0
  | 0, 10 => 0x1ffffc3f81e0c3c3c30c3c98000ffffe0000f060000186000ffffff03fffe007f000003f00e001ffffff800ffff80007ff800f00fffc0fc00001fc00000fc0007ffffe001fffffffffffffffffc00000000ffffffffffffff0001ffffffffffffffffffffffffff
  | 0, 11 => 0xf1e38e03c719c800032cb33d0078f1c700038ce40001964002bfc3871c7f0e398d000034d330bfe1c38e38001cc699999a69985000e1c71fc38e634ccccd34cc280070e38e000731a000069a00143c07ffff0fe078300000c30f2601ffffff800ffff8000061800f
  | 0, 12 => 0xf1e3ffc007fffc00032c8005000001ffe003fffe0000000000000000fff00000000000fff0000000007e0000ffc000007e07f8f000003f00007fe000003f00007f87f00001e03f0f80001e79e1b003f80000f01f87cf0f0f3cf0d801fc0000000fc3e000079e000c
  | 0, 13 => 0xff0003ffc007fffffffc003ff87fffffffe003fffe6667ffe663c03fffffffffffffffffffffffe01fff8007ff00007fff8007ff000ffffffc007ffffffffffffff807fffffe003fffe0001ffe003c03ffffff001ffff0000000000001fff800000000000000000000
  | 0, 14 => 0xf01fc0fc3f8000c3c3c30c3c98780ffffe1fc0f061e1e1861e4c3c07f03f0fe0003000f0030021fffffffffffffff80007ffffffff0003fffff800000003fffff87ffffffffe1ffffe0001ffe663ffffffffff0fffff0000fff001fffffffff800fffffffffffffff
  | 0, 15 => 0xfffffc01fff801fc00cc0340387f870e00fe1c001a666669a6617fc3871c7f0e398d333334d330bfe1c3803f87000680198068000ff0000003c38000000cc0000000780ffffe1fc0f06001e186004c3c07f03f0fe0783000f0030f27fffff81ffff003f80078018070
  | 1, 0 => 0xf1e00e03c001cb33332cb33d0078f1c701e38ce5999996599e803c780380f0007200cc03200e000000000078000000660000070fffffffffc3ffffc00cfffc007ff870e38fe1c731a006669a0017fffff03ff0e007f003303f0001fe1c3803f871cc680198069985
  | 1, 1 => 0xfc000000003fc0fc0007f8000001ffc0001fffe001ffc3fc000000ffe000000ff00000e1e1fc0000780fc3e007879e006cf0fe00003c07e1f3c3c3cf3c36787f00001e0000f801e0078018003c78e380f1c67200cccb200f401e3c01c078e3390066019667a
  | 1, 2 => 0xfffffc0ffff801fc03fc0fc0387ffffe07fffc00fe00000000003fffff000ffe000000ff00000e1fffff800000000000000000000000003fffffffffc000000000000000007fffc00fe0000000000003c7803f0f0007200ff03f00e0000007ff80000007ffffff8000
  | 1, 3 => 0xfffffc0ffff8e7fc03fc0fccfafffffe07fffc0ffe01fe07e1fcffffff03fffe007fffffffffffe0000001ffff003fff807e07f8ffffffffffffffffffffffffffffffffff80003ff01fe01f81fe3ffffffffffffffff00fffff00fffffff81ffff003ffffffffffff
  | 1, 4 => 0xf001c71fc38e634ccccd34cc287800fffe1fc0f061e1e1861e4c3c0071c700e018103030410303fffffffffffffff807ffff807f000003ffc000000003ffffc0007f8001f81fffff0001fff8001fffffff03ffffffff00ff03ffffe0000001f800ffc0007f81fff8f
  | 1, 5 => 0xff0e1c71fc3806340ccc1340c08780fe3fe1fc0306061e08606443c3871c700e398d030334d030a1e03ffff80703c181818618183ff0e1c71fc38e6340c0c104cc28780fe38e1fc0f0606060821e4ffc3871c700e0181333334d330a1e03f8e380700c087878618793
  | 1, 6 => 0xff0000003ff800003c3c003ff80780000001fc00001e1e0001e4000000fc0001ff800f000c0ff1e000007e000003c00780060078300f1e38e03c019c833302c83390078f1c701e38ce4181810599e800078e380f006020c0c0820c25fffff8fffff00ff81ff83f81f1
  | 1, 7 => 0x3ffc3f81e0c3c3c30c000078001ffe1fc0f061e1e0001e4000000fff0fe07830f000c00f060003c7ff87f03c186060410612000003ffc3f81e0c0000000000078001ffe1fc00001e1e1861e4000078fff0f006020f0f0c30c24000007ff800000007878618000
  | 1, 8 => 0xf01fffffff8fe3cfcfcf3cfcb8780fffffffc0ffe1ffe1fe1fcc3c07ffff0fe0783ffffffffffe1e03ffff87f03c1878786187930f01ffffc3f81e0c00000000000780ffffe00000001e1e18600003c07f0000fe00000f0f0000f201e03f800000000000000000000
  | 1, 9 => 0xffffffffc3f81e0ffffffffffff87f01ffe1fc0f07e1e1e79e1b3fc3fffff0fe07833f3f3cf3f2fffffffff87f03c187ff87f87f30fffffffc3f81e0c3c3fffc3cfffffffffe1fc0f061e1e187fffc3c07fffffffffffffffffffffe1e03f800780fc3e787879e786c
  | 1, 10 => 0xf0fe03f03c001ff03fc03f03f187ffffffe1fffffe1e1fffe1e7c3ff800000fff87c0f0ff3c0f381e1fffff87f1fc787879e78797fffffffffffffffc3c3c30fffff87f01fffe03f0f81e1e187e1b3fc3fffffffe3f8f0f0f0c33f2e1fffffff87fffff8787861879f
  | 1, 11 => 0xff0000703c38e600ccccd00cc2ff8700001e1c701866666186613fc000000f0e000033330003300000000e0000ffc019801a07f8f000000700000e600cc00d00cc2f80700001e03f0f9e1e1e79e1b3c0380000f00380c303030c3009fffffffffff03ff87ff87f87f3
  | 1, 12 => 0xff0e1c003c380000cccc000cc07f870e001e00701860606186013fc387000000000000000000001fe0000e3f871cc69999800198000000071fc38e63400000000007f800038fe1c0000666669a6600000001c70003980333334d330a000000e3800000019999a68000
  | 1, 13 => 0xff0e1f8e03c719cb33332cb33d7f870ffffffc7f1e7e7e79e7e5ffc3871ffffe39ff33ff37f33ebfe1c3ffff87ffff9999fff998fff0e1c71fc38e637ffffffffffff870e38fe1c731a666669a6617fc3871c7f0e398d00000000001fe1c38e3800000019999a68000
  | 1, 14 => 0xfffffc71fc3ffffcccccd34cc7fffffe38fe1c731bffffffffffc03c781c7f0e398dcccccb2ccf5fe1ff8e3f871cc69f9f9e79f97fffffc71fc38e634cffcdfccfafffffe38fe1c731a6667ffe663ffffff1c7f0e398d333334dfffffe1c3fffffffffffffffffffff
  | 1, 15 => 0xfffffffffc3ffffccccfffccc7fff8f1c71e1f8ce46667964662bfc3ffffff0e3f8f33333cf330ffffff8fff871cff99999bf9985fffffc71fffffffcccccd37fff8078f038e1e38ce4666669b99ebfc3ff1c7ffe3f8f333334d3f2ffffff8e3fff1cff99999a699f5
  | 2, 0 => 0x303030c000000000000000000018180001818000000000001c000c000c00c011fe1ffffffff1fc79f9f9e79f97f00fe38e3fc0f838f0f0e38f0b7ffffe3ffffc73fe67fe6fe67d403c781f80f039f233cc37233ebfe1ff8fffff1cc7999f9a79995
  | 2, 1 => 0xf1e00e03c701cb03330cb03c007f00000003f0f98181e7981b003c780000f1c672c0c0c30ccf401e3c000000e0386666659667a00f000003c07e1f3c3c3cf3c3600780000000380e1818186181a003c0000000000000000000000000000000000e03800000000000
  | 2, 2 => 0x3800007fe033003203fc78078f1c001e38ce5980190199e800000e00001c600cc00c80cc140000000000000000000000000000000380000718000000000000000001c00000000198019000000000000000000000cc00000cc001fe038e3807e0f8e1e1e38e1e9
  | 2, 3 => 0x3c0000333300033380000000001e0000000000000000000000000000000c0c0000c0c0000000000000000000000000000000000003c00000000000000000000000000000019998000000003c00e00001c670ccc0cb0ccd5fe1c3f03f87e306e619e46e60a
  | 2, 4 => 0x3c70003333300333c00070e38e1e0731b999869b99d400078e380f00602cccc082cce401e3c01c07800396666019667000f1e00003c719cb333000333d0078f00001e00001999996599e800000000ffe0000ffff000ffe00000071c078e3396666659667a
  | 2, 5 => 0x3c000033330003338000001c001e38c01999800199c000000e000f00000ccccc80cce001e00000078e0386666618667800f0000003c00003333000333800780000000380e1818186181a0000000000f1c070cccc000cce000000000078000066666186670
  | 2, 6 => 0xf0038e000701c333332cb0347f870fc71e1c731b9999964661403c78e380f00072cccccb200e00000071c00000006666659000000000000000000000000000000000001c7000000000000000000003c00e000f1c670cccccb0ccf400000700078e3006666640667a
  | 2, 7 => 0x38e03c719c8000000000000000000000000000000000000000000e380f1c600cccccb2ccf401e0071c078e038666665966780000038e03c0000333332cb3380000000001e00001999800199c000000e380f00000cccc000cce00000071c000e3006666659660a
  | 2, 8 => 0x38e03c719cb3330003338000001c701e38ce400000000000000000000f00000cccc000cce00000071c078e3396600640660a00f0038e03c719cb03030c30347f870fc701e38ce4666669a661403c78e380f1c67200cc03200e001e3c71c078e3390000000667a
  | 2, 9 => 0xf1e071fc38e634ccccd34cc28078f00701e000e4019806401c003c780000f1c6720000000ccf401e3c0000000000000000000000000038e03c719cb33332cb338000001c701e38ce59999964000000000e380f1c672ccccc80ccf401e0071c078e33966666186678
  | 2, 10 => 0xf1e00003c701c333330c333c0078f00001e00001999800199c003c780000f000000000000000001e3c700000e3386660658666a00f1e3800007180330032033050078f000000380e1818186181a003c78000001c0700000000000001e3c000000000060600006060
  | 2, 11 => 0xf1e38e03c719cb33300033380078f1c701e38ce59801901982803c78e380f1c672c0c0c30c0d001e3c71c078e3390000000000000f1e38e03c0000333332cb3380078f1c7000380e1999996581a003c78e380000000cccccb2000001e3c700078e3006666640667a
  | 2, 12 => 0xf1e3ffffffffffffffffffff8078f1ffe1e38ce5fffffff99e803c78ff80f1fff2ffccff2fffe01e3c7ff87fe3f9e7e7e79e7fb00f1e3ffc3c7ffff3333fff33f8078f1c701e38ce5ffffffffffc03c78e380f1c672cccccb2ccf401e3c71c078e33966666590000
  | 2, 13 => 0xffff8fc3c719ff33332ff33d7fffffc71fffffff9999965fffc03c78e380f1fff2cccccb2fffe01ffff1c078ffffe666659667fffffff8e03c719cbffffffffff8078f1c701e38ce5fffffff99e803c78e380f1c672ffccff2fffe01ffff1c078e33966667ffe67f
  | 2, 14 => 0xffffffc3c7ffff3333fff33f807fffc701e38ce5999996599e803fff000001f87cc0c0f3cc0d801e3c7ff878ffffe666659667a00f1e3ffc3c719cb3333fff33d0078f1ff01e3ffe59999fe599fc03ff8e380f1fe7eccccfbeccfc01e3ffff878e3f9e666679e67b
  | 2, 15 => 0xff1ffffc3f81e0c3c3c30c3c98078f1ffe1ff8fe7999996599e803c78fff0f1c672cfcfcf3ccf41e03ffff87f03c1e7e7861e7f300f1e3fe03c71fcb3f333cb3fdffffffc7ffff8cff99ff97f99e803c78e3f0f1c672ccffcbfccf5ffffff1ffff003fe67fe5f8070
  | 3, 0 => 0x7fe03c003c03fc7800000001e03f0f9e1e1e79e1b000000000001f800f000f00f01800000000000000000000000000000000000007e00000000000000000000000000001e001e000000000000000000000f000000f0001fe3ffff87fe3f9e7e7e79e7fb
  | 3, 1 => 0xf001fffffc001e0fc3c030fc31f80000001e03f0f9e1e1e79e1b3c0000000f000000f0f0000f0c1e0000000000000000000000000000000003c00000000000000000000000000000001e1e0000000003c00000001f870f0c0f30f0d81e03f81f87ffc01f807f81f81c
  | 3, 2 => 0xf01fc0003f81e0fc3c3cf03c9f87f00001e0000f9e1e1e78018000000000f01f87cf0f0f3cf0d8000000000000000787879e000000000000000000000000000000000000000000000000000000003c0000000f01f800f0f0f00f0d9e1e00000780e03878786187868
  | 3, 3 => 0x3c3c3cf3c30000000000003f001e1e1e79e03003c78000001c070fffffffccf401e00000000e038787879e606800000000000701c3c3c3cf000000780000000380e1818186181a000000000001c07000000000000000000000000000787879e6060
  | 3, 4 => 0x780000001e03f001e1e1e79e1b3c3c00000f01c070f0f0f3cf0d1e00000007800000787879e7860000000003c000003c3c3cf0000780000001e000001e1e0001e18000000000f0000000000000000001e00000000fc38787879e786c
  | 3, 5 => 0x3c07e1f30003003004780700001e03f0f8606061860103c07f000f01f87c0f0f0c30f27e1fc0000780fc3e007801e006000fe00003c07e1f00003cf0006787f00001e03f0f80000001e1b000000000f01f87cf0f0f3cf0d800000000780fc3e00000000000
  | 3, 6 => 0x3c07e1f3c003c03c06000000001e03f0f80000000000000000000f01f87cf000f00000000000000780fc3e7800000780000f000003c07e1f303030c3034007800001e03f0f80000000000000000000f01f87cc0c0c30000000000000780fc3e60600006060
  | 3, 7 => 0x3c07e1f3c3c3cf0000000000001e03f0f800000000003c0000000f01f87cf0f0f00f0d9e1e00000780fc3e78786187868f00000003c07e1f3c3c0003c30780000001e03f0f80000000000000000000f01f87cf0f0000000001e00000780fc3e7860798786c
  | 3, 8 => 0xf0fe00003c000003c3c0003c30787f00000003f001e001e01e033c3f80000001c070c0c0c30c0d1e1fc07ff87f03c187878618793f0fe0000000000000000000000780000001e03f0f9e1e1e79e18000000000f01f87cf0f0f3cf01801e00000780fc3e787879e6068
  | 3, 9 => 0xf0fe00003c07e1f3c3c3cf0000787f00001e03f0f9e1e0001e183c3f80000f01f87cf000f00f019e1fc0000780fc3e60606186068f0fe00003c07e1f00000000000787f00001e000001e1e1e79e183c3f80000001c070f0f0f3cc0d1e1fc00000000000787879e0000
  | 3, 10 => 0xf0ffe0003c07e1f3f3f3efbf3f7fff0e001e03f0f9e7e7efbe7b7fffff000f01f87cf0fff3ff0f9e1fff800780fc3e78787fff86ffffffc003c07e1f3c3c3cf3ffff87f01fffffffffffffffffffffc3f80000f01f87cfffffffffffe1fc0000780fc3e787879e786c
  | 3, 11 => 0xf0fe00003c07fff3c3c3cf3ff7ffff0e001e1ff3fbe1e1e79e7b7c3fff000f01fffff0f0f3cf0dffffff800780fc3e7fffffffffffffffc003c07e1f3c3c3cf3c36787f00001e03f0f9fffffffe1b3fff80000f01f87cfffff3cfff9e1fc0000780fc3e7ff87fe7fef
  | 3, 12 => 0xfffffc003c07e1f3c3c3cf3c367ffffe07fffc00ffe1ffe7e01c00000003f0000000f0fff3f0001e1fffffff80fffff8787fff86ff0fffc003c07e1f3c3c3cf3c36007fffffe003ffffe1e1ffe003ffffff000ffffffff0f0f3cfffffffff800780fc3e787879e786c
  | 3, 13 => 0x3800007f803f003e03f077fff0e38fe1ff3fbe7e7efbe7b7fff87000f01f87cf0f0f3cf0d9fffc38e3f871cc699999a69985ff0e1c71fc38e637cfcfdf4cc2ffff00001e1ff0f9e7e7e79e7b3fc3871c7f0ff98df333f4df31bfffff81fffffc3ff87ff9ff87c
  | 3, 14 => 0xf0fe00003c07e1f3f3c3cf3f360078f1c701e3fce5f999f65f9f803c78e380f1c672cccccb2ccf401e3c71c078ff396666659667a00f1e38e03c719cbf333ecb33d0000000001e3f001f999e01f9f003c78e380f1c672fccccb2fcf40000000007800007e660007e70
  | 3, 15 => 0xf0fe00003c07e1f3f3f3cf3c360000000001e00001f9f9e7999c3c3c78e38ff1c672fcfccb2fcf401e3c71c078e3397e7e659667af00000003fc00003f3f0003f380000000001e00001f9f800199c3c3f80e00f01fe7cfcf0fbcfcdde1fc0000780fc3e787879e786c
  | 4, 0 => 0xf0fe00003c07e1f3c3c3cf3c360078f1c701e38ce5f9f9f7d99e803c78000001c070f0f0f3cc0d001e3c71c078e3396666659667a00f1e38e03c719cb33332cb33d000001c700000001f9f9f7c0003c3f80000ff1f87cfcfcf3cfcf9e1fc0000780fc3e787879e786c
  | 4, 1 => 0xf0fe00003c07e1f3c3c3cf3c360078f1c71fe3fcfd999996599e803c78000f01f87c0000000000001e3c71c078e3396666659667a0000038e3fc7f9f80000000000000000001e03f0f80000000000003c78e380f1fe72fcfcfbefcfde1fc071c780fc3e7e7e7df786c
  | 4, 2 => 0xff000000001e1ffc71c7f8ff3f7e7e7df7e7ef0ffe0003c07e1f3c3c3cf3c36787ff1c701e38ce5999996599ebc3ff8000000000000000000001e1fc071c7f8ff3f787879e786c
  | 4, 3 => 0x3f0000000000000000000000000000003f001fe01e01fe3000000e00001c600ff00c80ff1401fff81f800003fff8001fff80fffffc003ffffffffc00003fff800000000003ff01fe00001fe3c000000000000000ff00fc0ff1e0000000000000007f800007f80
  | 4, 4 => 0x3f00007fe00000000000000000000000000000000000000000000fc00000000ff00fc0ff00000007e0000fc007f807e0780c000003f000071803fc03f033057ffffff81ffc00fffe01f8001c000000fc00000000ff00fc0000000000000000000000000000000
  | 4, 5 => 0x7fe000000003fc780000000000000000000000000000000fc0001ff80ff00fc00000000007e0000ffc07f800007f80000003f00007fe03c003c03c06000001f80003ff019801901982bffffffc0001ff8000ff03f00e0000007e0000ffc000000007f8f
  | 4, 6 => 0x3f000000003fc03f00000000000000003f001fe01e01fe3000000e00001c600ff00c80ff140000000000000007f800007f8000000000000000000000000000000000000003f001e001e01e03000000e00001c600cc00c80cc140000001ffff003f807f81f8070
  | 4, 7 => 0x3f00007fe03ffffffffff800001f80003ff01fe01f81fe3c00000fc0001ff80ff00fc00000000007e0000ffc07f800007f80000003f00007fe03c003c03c06000001f80003ff019801901982800000fc0001ff8000000000000000007e000000007f807e07f80
  | 4, 8 => 0xf1e3f003c7ffcbfc03f03fffff870ff81e1fff1bfe01f81fe3fffffffc0001ff80ffffffffffffffff80000000007ffffffffff000003f00007fe03ffffffffc7800001ffffffffffffffffffffc00000fff001ff80fffffffff1e000007ff800ffffff807ffff8f
  | 4, 9 => 0x3ffc007fe03fc3ff0ffc78780ffffe1fc0f07fe1e187fe4c03ffffff001ffffff00fffff1e01ffffff800ffff80007ff800f000003ffc007fffffc03f03fc7800001ffe003ff01fe01ffffe3fffffffc0fffffffff00fc0fffffffff8007ffffff80000007fff
  | 4, 10 => 0xff0e1ff1fc3ffe34ccccd34cc2800001f8e003ff01fe67f9bfe3ffc387fc7f0e398dff33fcd330bfe0007e0787ffc07f99fe07f8fff0e1c71fc38e637fcccd37fc2ff8000001e1c0001fe66001fe003c07ffff0ffff83ff0ffc3ff3e1e03ffff87f03c187878618793
  | 4, 11 => 0x3c00003ff30003338007801f80003ffe1ff81fe1ffbc00000fc0001fff0ff00fc0ff1e000007e0000ffc07fe07f87f8f000003f00007fe03ff03f03ff7fffffffffe1ffffffe67ffffe3ffc387fc7f0fff8dff33fcdff1ffe1c38e3f871cc699999a69985
  | 4, 12 => 0xf0000003c7e1c3ff33cc3ffe0078f1c701e38ce5ff99965ffe803c78e380f1c672cccccb2ccf401e3c71c078e3396666659667a00f1e38e03c719cbff332cb33d0000000001e00001ff98001ffc0000000000f00000cccc000cce000000000078000066660006670
  | 4, 13 => 0x3f003c7fe03ff33f03fff800001f80003ff01ff81f81ffbc00000fc0001ff80ff00fc0ff1e00000000078000066660006670000003f003c7fe033330003338000001f80003ff01ff99f81fe3c00000fc00f00000ffccfc0cce001e3c71c078ff397fe67d97ffe
  | 4, 14 => 0x3f00007fe03fc03f03fc7800001ff0003ff01fe01f81fe3c03c78ff80f1fe72ffccff2fcfc01e3c7fc078e3397fe67f9667a00f1e38e03c719cb33332cb33d0078f1ff01e38ce5999996599e800000ff80000000ffccff2000001e007e0078fff87fe67f87fff
  | 4, 15 => 0xf1e3fe03c7ffcbf333ecbf3f0078f1ff01e3ffe5999996599e803c78e380f1c672cccccb2ccf4000007fc078fff900000000000000003fe03c7fe03ff33fcbfff8078f1ff01e38ce5ff99fe5ffe800000ff80f00000ffccff2ffe0000007fc000ffc07fe67f97f8f
  | 5, 0 => 0xf1e38e03c719cb33332cb33d0078f000000000000000000000003c78ff80f1fff2ffccff2ccf4000007fc078fff97fe67e07fff00f1e3fe03c7ffcbff332cbffd000001ff01e3ffe5ff98001ffc000000ff80f1fff2ff00fc0ff1e000007e0000ffc07f807e07f8f
  | 5, 1 => 0xf1e3fe03c719cbff33fcb33d0078f1f801e3ff01ff99f81fffc03c78e380f1c672ffcccb2fff401e3c00007800007fe60007ff000f1e3f00007ffc3ff03fc3ff78078f1f80003ff01fe01f81fe3c03c78e380f1fe72fcccfb2fcfc01e3c000000fc387860798786c
  | 5, 2 => 0x3c07e1f00000000000787f00001e03f0f9ffe1e79e1b3c0000000f000000fff0000ffc001ffffff878ffffffe67ffffff00f1e3fe03c7ffcbff33fcbfff8078f1ff01e3ffe5fe01f81fe3c03c78ff80f1fff2cccccb2ccf401e3c7fc078fff900000000000
  | 5, 3 => 0xf0fe00003c07e1f3c3c3cf3c36000001f800000001ffe1ff80003c0000fc0f01ff80fff0fc0ffde000007e0000ffc07ff87e07f8ff0fe00003c07e1f3ffc3cf3ff6787f00001e03f0f9e1e1e79e1b000000000f01f87cff00000ff01e1fc0000780fc3e787879e786c
  | 5, 4 => 0xf0fe03f03c07fff3c3c3cf3c36787f00001e03f0f9e1e1e79e1b000000fc0f01fffc0000000000000000000780fc3e00000000000000003f00007fe03ffc3ff3fc7800001f80003ff01fe01f81fe3c00000fc0001ff80ff00fc0ff1fe1fc07e0780fc3e7ff87fe786c
  | 5, 5 => 0xf0fe03f03c07fff3ffc3ff3ff7f87f00001e03f0f9ffe1e79ffb3c3f80fc0001ff80ff00fc0ff1fe1fc0000780fc3e787879e786cf0fe0000000000000000000000000001f81e03fff9fe01f81fe3c00000fc0001ff80ff00fc0ff1e00000000780fc3e00000000000
  | 5, 6 => 0x3fffc00000000000000000000000000000000000000000000000000000000001e1ffc7fc7f8ffff7ffe7ff7ffff0ffe0003c07e1f3c3c3cf3c360078f1ff01e3ffe5fff9ffdfffc00000ff8001ff80fffcffeff1e01e3c7fc078e3397ffe7ff667a
  | 5, 7 => 0x3c0000333300033380000000000000001fffe001fe03c0000000f000000ffff000f0c00000000007800007fff80066700000000003c0000333300033380000000001e00001999800199c3fc000000f0e0000ffff000330001fff800000ffffffff800000f
  | 5, 8 => 0xff0000003ff8000003fc000038007ffe001ffc00000001ffe003ffc000000ffe00000000000ffe0000000007ff000000000000000000000000000000000000000000000000001e00001fffe001ffc0000000000f00000ffff000cce00000000007800007fe60007ff0
  | 5, 9 => 0x3ff80003fffc000000000000001ffc0001ff98001ffc000000000ffe0000ff00000ff01e00000007ff00007e7e0007e70f00000003ff80003c3c0003c30000000001ffc0001999800199c000000000ffe00000000000000000000000078000066660006670
  | 5, 10 => 0xff0000003ff8000000000000007f80000000000001fffe0000003fc0000000000000ff00000ff01fe000000780000078780007860ff00000003c0000333300033387f8001ffe003fffe0001ffe003ffc000000000000000000000000000000007ff00007fff8006670
  | 5, 11 => 0xff0e1c003ff80003fffcd37ffaff8001ffffffffffffffffffffffc000000ffe0000ffffffffffffe0000007ff00007fff8007ff0ff0000003ff80003fffc0000007f8000001ffc0001fe00001fe03fc000000ffe0000f0f0000f0c1fe0000007ff000066660006670
  | 5, 12 => 0xf01fffffff81e0c3c3c30c3c98780ffffe1fc0f07fffe1861e4ffffff03fffe007fffff03fffe1fffff81ffff003fffff81f8070fffffc003ffffffffffc003ffffffffe001ffc0001ffffffffffffc000000ffe0000fffffffffe1fe0000007ff00007ffffe07fff
  | 5, 13 => 0xff0000003ff80003ffff0c3ff87f870e38fffc731bfffe69bffd7fc387000ffe0000ffff000ffe1fe1c38e3f871cc699999a69985ff0e1c71fff8e634ccccd34cc2ff870e38fe1c731bfffe69a6617fc07ffffffe0783ffff0c3ffe7fe03ffff87f03c187878618793
  | 5, 14 => 0xf1e38e03c719cbffff2cbffd0078f1c701e38ce5ffff96599e803c78e380f1c672cccccb2ccf401e3c71c078e3396666659667a0000038e00000003ffff2c80007f8001c01fff8c01ffff901ffebfc000000ffe0000ffff000ffe1ffe000007ffe0387fffe187ff8
  | 5, 15 => 0xfff1e0000000000000000000007f8001c71fff8ce5fffe001ffc3fc000000ffe0000ffff000ffe001e3c71c7ffe3396666659667a00f1e38e03c719cb33332cb33d000001c71fff8ce400000000003fc000e38ffe0000ffffcb2ffe1fe0000007ff00007fff8007ff0
  | 6, 0 => 0xf00000000701c3c3c3cf30340000000000000001ffffe780003fc000000ffff800fffff00fff9fe0000007ff00007fff8007ff0ff0000003ff80003ffffc03ff87ff8f1c71fff8ce5ffff965ffebffc78000ffe0000ffff000ffe1ffe3c71c078e3396666659667a
  | 6, 1 => 0xf0fe00003c07e1f3ffffcf3ff60000000001e00001ffffe79ffc3c3f80000f01f87cfffff3cf0d9e1fc0000780fc3e787879e786c000000003c07e1f3fffc000000787f00001e03f0f9e1e1e79e1b000000000f01f87c0000000000001e00000078e0387ffff9e6678
  | 6, 2 => 0xff0000003c07e1f00000000000787f00001ffff0f9e1e1e79e1b3c3f80000f01f87cf0f0f3cf0d8000000007fffc3e00000000000000000003c07e1f000000000007f8000001ffc0001ffffe79ffc3fc000000ffe0000ffff000ffe1fe0000007ff00007fff8007ff0
  | 6, 3 => 0xfffe00003fffe1f3ffffcf3ffe7fff00001e03f0f9ffffe79e1b3fff80000ffe0000ffff000ffe1fffc0000780fc3e7ff879e7fecfffe00003c07e1f3c3c3cf3c367fff00000000000000000000003fc000000ffff87cffff000ffe1fe0000007ff00007fff8007ff0
  | 6, 4 => 0x3f00007fe03fffff03fc7800001f80003ff01fe01f81fe3c00000fc0001ff80ff00fc0ff1e000007e0078e3007ffffe0667a000003f000000003fffff000007ffff1c71ffffcfdfffff7dfffbffff8000f01f87cf0f0f3cf0d801e3c71c078e3397ffffdf667a
  | 6, 5 => 0xff0003f03ffffe03fffc003ff87f8000001ffc0001fffe001ffc000000fc0fffff80ff00fc0ff1e000007e0000ffc07f807e07f8f000003f03ffffe0000000000007f8001f81ffc0001fffff81ffc3fc000000ffe0000ffff000ffe0000007e0078ffc07ffffe07fff
  | 6, 6 => 0xfff1e3fe3fffffcbfffffcbfff8078f1ff01e3ffe5fffffe5fffc00000ff8001ff80ffffff2ff1e01e3c7fc078e3397fffff9667aff0003f03ffffe03fffff03fffff8000001ffc0001fffe001ffc3fc000fc0001ff80ff00fc0ff1ffe000000000000000000000000
  | 6, 7 => 0x3ffc000000333332c8000000001ffe000000001fe07e0003ffffffff00000000000000fffe000007ff800000000000000000000000000000000000000000007fff01f81ffffff9ffffff9fffffff80000f01f87cf0f0f3cf0d8000007e0000ffc07fffffe7f8f
  | 6, 8 => 0x3f000000003fc03f000000000000000000001e1e1e78000000000e380000000cccccb20000000000007ffffff80000007fff00000000000000000000000000000001ffe0000001fffe000000000000fff0000000ff00fc00000000007ff8000000787879e0000
  | 6, 9 => 0x3ffc0000003ffffffc000000001ffe0000001fffe000000000000fff0000000ff00fc00000000007ff8000000787879e0000000003ffc000000333332c8000000001ffe000000000000000000000000000000000fffff3c00000000000000000007fff8000000
  | 6, 10 => 0xff0e1ffffc380037ffffffc000007fffffe003ffffffffffe003c03ffffff001ffff0000fff001fffffffff80000007fffffffffffffffc0000000003ffffffffff800001ffe0000001ffffffffe3c00000ffffffffffffffffffffe000007ff80000007ffffffffff
  | 6, 11 => 0xf01ffffc0000003ffffffc0000780ffffe1fc0f061e1e1861e4c3c07ffff0fe07830f0f0c30f26000007ff80003c07ffffff8783fffffffffff801ffffffffc0387ffffe07fffc00fe01fe07e01c3ffffffffffe007f00ff03f00e001e3c7ff87800397ffffff8070
  | 6, 12 => 0xf003ffc00701c3fffffff034000001ffe0000001fffffff8183fffffffff0ffffffffffff331ffe1c3ffff871cc6fffffff9985ff0e1c71fc38e634ccccd34cc2ff870ffffe1c731a666669a6617fc000ffff0e0000fffffff33001e03ffff87f03c1fffffff8793
  | 6, 13 => 0x3ffc0000003fffffff030000001ffe0000001ffffffe0000000000000000000f0f0f3cc0c000000000078000066660006670000003ffc3c000033330003338000001ffe0038c01fffffff982800000fff0000000fffffff0000000007ff80000007ffffffe600
  | 6, 14 => 0xf1e3ffc3c719cbf3f3efb33d0078f1ffe1e38ce5999996599e803c78000001c070c0c0c30c0d001e3c71c078e3396666659667a000003ffc3c719c80000000000000001ffe1e38c01fffffff99e803c00fff0f1c070fffffffccf0000007ff87800007ffffffe670
  | 6, 15 => 0xf1e38e03c719cb33332cb33d0078f000000000000000000000000000fff0f1c672fffffffcce0000007ff878e3397ffffff8000000003ffc0000003ffffffc0000078f1ffe1e38ce5ffff96599e800000fff0f1c672ffff000cce001e3c7ff878e3397fe67f9667a
  | 7, 0 => 0xf1e3ffc00701c3fffffff0340078f1ffe0000001ffffffe000003c78e380f1c672ffffcb2ccf401e3c00007800007fff800667000f1e3fe03c719cbff33fcb33d0078f1c701e38ce5f9f9f7d99e803c78000001c070f0f0f3cc0d001e3c000000e03800000000000
  | 7, 1 => 0x3ffc0000003ffffffc000000001ffe0000001fffffffe00003ffffff0f1fffffffffffccfe01e3c7ff878e3397ffffffe67a00f1e3ffc3c719cbffffffc0000078f1ffe1e38ce5999996599e803c78fff0f1c6720000000000001e3c7ff87800007ffffffe670
  | 7, 2 => 0x3ffc0000003ffffffc000000000001e03f0f800000000003c3f80ffff01f87cf0f0f3cf0d9e1fc0000780fc3e787879e786c000003fffc07e1f00000000000000000001e03f0f800000000003c0000ffff000000ffffffff0c0000007ff800fc007fffffff80c
  | 7, 3 => 0xf0ffe0003c07e1f3c3c3cf3c360078f1ffe1e3fce5ffffffff9fbc3f80ffff01f87cffffffff0d9e1fc07ff80000007ffffff8000f0fe00003c07e1f3ffffcf3c36787f00001e03f0f9e1e1e79e1b3c3f80000000000000000000000000007fff80fc3e7ffffff8000
  | 7, 4 => 0x3ffc007fe03fc03f03fc7800001f80003ff01fe01f81fe3c00000fff001ff8000000000000000007ff80000007ffffffff8f000003ffc0000003ffffffffc0000001ffe0000001ffffffe000000000fff0000000fffffff0001e1ffc7ffff8ff3f7fffffffe7e
  | 7, 5 => 0x3fe0007fe03ff33fcbfc7800001f80003ff01fe01f81fe3c00000000000000000000000000000007ff800ffc07ffffff8000000003ffc0000003ffffffc000000001ffe003ff01fffff81fe3c00000fff001ff80fff0ffcff1e000007ff800ffc07fe67f97f8f
  | 7, 6 => 0x3ffc007fe03fc03f03fc7800001ffe003ff000000000000000000fff0000000fffffffff00000007ff80000007ffffff8000000003ffc0000003ffffffc000000001f80003ff01fffff81fe3c000000000000000ffff000ff00000007e0000ffc07ff87fe7f8f
  | 7, 7 => 0xf1e3ffc3c7ffcb33332cb33d000001ffe1e3ff01ffffffffffc03c78fff0f1c672ffffffffff4000007ff87800007fffffffff0ff0e1ffffc3ffe37ffffffffc78780ffffe1ffff07ffffffffe7c00000fff001ff80fffffffff1e000007ff800ffc07ffffff8000
  | 7, 8 => 0xf1e3ffc3c7ffcbffffffffff8078f1ffe1e38ce5fffffffffe803c78fff0f1c672fffffffccf401e3c7fc078fff97fe67f97fff00f1e0000007e1c3c3c3cf3c360078f1c701e38ce5999996599e803c78fff0f1fff2fffffffccf401e3c7ff878fff97fe67f97fff
  | 7, 9 => 0xff000000000000000000000000000001fffffc0001ffffffe000000000fff0000000fffffff0001fe0007fffff00007fff8007ff0ff0000003ff80003fffc003ff8000001fffffc000000000000003c3f80ffff01fffcfffffffffdfe1fc0000780fc3e787879e786c
  | 7, 10 => 0xfffe03ffffffe1f3fffffffffe7fff00001e03f0f9e1e1e79e1b3ffc78ffffffc672ffffffffff5fe0007fffff00007fffffffff0ff0003ffc0000003ffffffc0007f8000001ffc0001ffffe79ffc3fc000000ffe0000ffff000ffe1fe0000007800000787879e7860
  | 7, 11 => 0x3c07e1f00000000000000001c701e38ce40000000000000000fff0fe0783000000000000000000000000007ffffffffff000000000000000000000000007f8001ffffffff01ffffffffffffc000000ffe0000ffff000ffe1fe000000000000000000000000
  | 7, 12 => 0xfffffc003ffffffc0000003fff800001ffffffffffffffffffffc00000ffffffffff00000000000000007fffff000000000000000000003ffc00000000000000000000000001ffff0f80000000000000000000ffe000000000000000000007e0000ffc000000000000
  | 7, 13 => 0xff0e1c71fc38e634ccccd34cc28780fffffffffffe1e1e1861e4c3c07ffff0fe07830f0f0c30f27fffffffffffffff807f81f8070fffffc0ffff801fc03fc0fc038007ffffffffffffe0001ffe003c03ffffff001ffff0000fff001ffffffffffffffff80000007fff
  | 7, 14 => 0x3fffffffffc0000000000000001ffffffffff999800199c000000ffffffffff0000000000000000000078000066660006670000003ffffffffff3003203305000001fffffffffe0000000000003c00ffffffffffc0c0c30c0d1fe1c3ffffffffff99999a69985
  | 7, 15 => 0xf1e3ffffffffff33332cb33d0078f1fffffffffe0000000000003c78fff0f1c672cccccb2ccf401e3c7fc078fff96666659667a00f1e0003c07e1f303030c30340078f1c701e38ce5999996599e803c78000000000000000000000000007fffffffffe6666590000
  | 8, 0 => 0xf0fe03fffffffffc0000000000787f00001e03f0f9e1e1e79e1b3c3f80000000000000000000000000007ffffffffff87879e0000000003fffffffffc0000000000780001ffffffffffe1e0001e18000000fffffffffff000f00f018000007fffffffff80000000000
  | 8, 1 => 0x1fffffffffffe01f80000000000ffffffffff00000000000000007fffffffffff800007f80000003fffffffffc0000000000787ff1fffffffffff9f9f7df9fbc3ff8000f01f87cf0f0f3cf0d9e1fc07ffffffffff87879e786c
  | 8, 2 => 0xf1e3ffffffffffff33fcbfff8078f1ff01e3ffe5ff99fe5fffc03c78e380f1c672cccccb2ccf4000007fffffffffff807e07f8f000003fffffffffc0000000000000001ffe003ff01fe01f81fe3c00000fc0001ff80ff00fc0ff1e00000000780fc3e7800780780c
  | 8, 3 => 0xff0003fffffffffc00000000007f8000001ffc0001fffe001ffc3fc000000f01f87cf0f0000f0c1fe000000000000000000000000000003fffffffffffffc000000000001fffffffffe00000000003c3f80fffffffffffff0ffcffdfe1fc0000780fc3e787879e786c
  | 8, 4 => 0x3c07e1f3c3c3cf0000000000000000000000000000003fc000fffffffffffffffc0fffffe0000007ff00007fff8007ff0fffe03ffffffffffffffcf3ffe7fff00001e03f0f9e1e1e79e1b3ffc78ffffffffffffffcb2fff5fe0007fffffffffffff8007ff0
  | 8, 5 => 0xf0fe03fffffffffffffffffc36787f00001e03f0f9e1e1e79e1b003c78fffffffffffffffffccf401e3c7ff878e3397ffffffe67a00f1e38e03c719cb33332cb33d000001ffffffffffffffffe000000000ffffffffff00000000000000007ff80000007ffffff8000
  | 8, 6 => 0xff0003fffffffffffffffffff87f8000001ffc0001fffe001ffc000000fffffffffffffffffff1e000007fffffffff80000000000000003ffc007fe03ffffffffc7800001ffe0000001ffffffe000000000fc0001ff80ff00fc0ff1e00000000000000000000000000
  | 8, 7 => 0xffffffffc3f81e0fffffffffffffffffffe1fc0f061e1e1861e4fffffffff0fe078300000000001fffff81ffff003f807f81f8070ffffffffc007fffc0003ffc007fffffe001ffffffe0000001fffffffff0000000000ffffffffffffffff800000000000000000000
  | 8, 8 => 0xffffff8e03c719c800000000007fffffc70000000199999640003fffff0000f00000cccc000cce1ffffff00000e3006600640660afffffc00000701c303030c30347ffffe3ffffc73fe67fe6fe67d7fffff1c7f0e398d333334d330bfffff8e3f871cc680000000000
  | 8, 9 => 0xfffffc003c000003c3c3cf3c307ffffe00000380e1e1e1e7981a3fffff0000000000f0f0f3cc0c1fffff8000000000787879e0000fffffc000000000000000000007ffffe001e000001e1e0001e183fffff000001f800f000f00f019ffffff1c078e3396666659667a
  | 8, 10 => 0xffffff8e3fc7f9fbf3f3efbf3f7ffffe001e03f0f9ffffffffffffffff000f01f87cf0f0f3cf0d9fffff800780fc3e787879e0000fffffc003c07e1f3c3c0003c307ffffe001e03f0f9e001e01e033fffff000f01f87cc0c0c30c0d1fffff800780fc3e00000000000
  | 8, 11 => 0xfffffff03c07fff3ffc3ff3ff7fffffe001e03f0f9ffe1e79ffb3fffffff80f1fff2ffccff2ffffffffffe0000ffc07f807e07f8ffffffff00007fe0000000000007ffffff800000001fe01f800003fffff0000000000ff00000ff01fffff800000000000000000000
  | 8, 12 => 0xfffffc003fffe1f3ffffcf3ffe7ffffe001e03f0f9ffffe79e1b3fffffe38fffc672ffffcb2fff5fffff8007ff00007fff8007ff0fffffc003ff8000000000000007ffffe0000000001fffe001fe03fffff0000000000ffff0000001fffff800000000000000000000
  | 8, 13 => 0xfffffffffff80003fffffffff87fffffffe003ff01ffffffffe3fffffffff001ff8000000000001fffffffff80fc3e7fffffff86cffffffffc3c719cbfffffff33d7fffffffe0000001ffffffe0003ffffffff000000000000000001ffffffe07ffffc07ffffe07fff
  | 8, 14 => 0x3ffffffffffffffffffffff0001fffffffffffffffffff8007ff0fffffffffffffffffc03f03fc7ffffffffffffffffe1e1e79e1b3fffffffffffffffcccccb2ccf5fffffffffffffff80000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30d818621044444104400000009240cc05000a0a0000a00000004920660280050500005000000024903301400282800028000000006d55000d0015405001000000049200120480000a280000000000003324a900000000554000000000000000000000000000
  | 0, 1 => 0x1b6dddb6ad15555451550000000db6eedb568aaaaa28aa80000006db444902455555140000000002493bb25482aaa8002aa0000001b0088b6a015401401540000000492e21b068a0a0a28a08000000249710d834505051450400000030c0b8611822222082220
  | 0, 2 => 0x5564c806d55000d003fc0fc0382ab26400000000000154056014155932000000000000aa02b00a000ad5924800481200007ff800f0056ac00000000000002bac00799993200066495200000001fffcccc9900000000000000000aabe6664c80000000000000000555f
  | 0, 3 => 0x707600925c4360d3c3c3cf3c36383b0000000000014141451413045c38618170c230cccccb2ccf422e1c00000000004444451445a66060c30d8186210ccccd34cc2b303060000000000444449244141c03b49206602800f0f0c30f260e01d800000000005050618513
  | 0, 4 => 0x7776ec0000000002aaaabaeaafbbbb76000000000155555d7557d111226db4449024fffffff000088891000000000055555758000772041249dd92a43fffc003ff83b9020000000000155540015540884896c0222da80ff00fc0ff1e4424480000000005500560550f
  | 0, 5 => 0x99a950002660016c000000003808d0a000032000a4000000001c22020400080800090000000000001366924800dab7800028a000f009b34000004952c0000000007bbbb76db6eedb569ffffffffffddddbb6db776dab4ffffffffffeeeedda49033014057d7d75d7df
  | 0, 6 => 0xaa000000282822000000000cc00580ba9241dc0f060a0a0001e4c2c05d0000aa078300000000f273376e8004cc92ad8000000007fddedd8002660016c02a80ac0384cd4a8037bb800fe00aa02801c266a54000bba4adb000000055e13352a0004cc002d80000000070
  | 0, 7 => 0x11b1618607c719c9111104333d08d8b00003628ca4000000199e8448100001b042100000000cce15536680050596e58000000198fee0e1c002828a6248888924cc2d5050a187c1c731a22222086616a8285492a6e2b890505000370b5414280050514c480000001985
  | 0, 8 => 0xbb2040002ee92a400000003ff819d9b2000766dfa40000001fffc884890002236f80aa00ac0ff1e44244b60111ffc02a802807f8f22122400088dbe000000003fc7d85d00493e23f0f8a0a0a29e1b2c2e80000b1168580000000f0d823e3c0000d8a3294444451667a
  | 0, 9 => 0xbbbb75b6f336d5bd5555452aafddddba001776dfb60000001fffeeeedd000bbb6fdb0000000ffff7776e8005ddb7ed80000007fffbbbb74002224952c0000002aafc44488db7ffffffeaaaaa28aa8222244000bbb6fdb00000005541764082497ff25482aaa8007ff0
  | 0, 10 => 0x1bf6d81981e0c141430c1418000df2480000a060000186000e67b7602d998007f000003f00e0019b31368004837800029f800000cd980b400001bc00000fc0007ffffe001776dfb755555d7ffff33366000bbb6fdbaaaaaeb55417776eb6dfffffffaaaaa8a7fff
  | 0, 11 => 0x11f1e28a06c719c800032cb33d0068d145000308c40001964002aa8387145a0a398d000034d330acc1c38a2800188691111a69105000e1c71d818e6344444d3444280070e28a000621a000069a00142c07f9240aa078300000c30f2601377c9200092a58000061800f
  | 0, 12 => 0xd9b2db4006d5bc00036d80050044896da0036ade0000a28000001122b6d00090240000fff000044244da0111ffc000007e07f8f001226d00006d4000003f00007d87f00493623f0f80001e79e1b003780249711f87c5050f3c505801bc0124800d836000079e000c
  | 0, 13 => 0x77a952db4006d5beaaa9452aa8336fdf6da0036ade4445ffe443c037effff777ffff5555fff555e01bf7edb3bbb7edaaaad75aaaf00dfbedb4006d5bc0003ffc007806fdf6da0036ade0001ffe003c037efb6d001b56f0000fff001e01bf7c9200092a58000575800f
  | 0, 14 => 0xf01fc0d8330000c283c30c2898680ec96c1dc05060a1e0060a40340760360cc0003000f003002177fffdb6dddffff80007ffffffbb64cadb6eeb6ad00003fffff8556fdf6db4177bde0001ffe663e237efb6d809b56f0000fff001eeffffdb6800dab7d5557ffd55f
  | 0, 15 => 0xddad5801f670017c00cc03403877070e00f818001a446649a4417303060c7e0e188d113310d110198183003e06000680198068000cc000000b030000000cc0000000680ff26c1980a06001e186004c3c07f0360ee0783000f0030f273b53b01b4ee002d80078018070
  | 1, 0 => 0x11f1e00e074001ca23322ca23d08f0e0c703e184e4899886489c0478700381d0007200cc03200e0224080080e8000800660000070ccdfbedbf036d5bc00cfffc007e6070e28f818621a006669a00173336602fc0c006f003303f0001dc1c3803f0714c680198069985
  | 1, 1 => 0x4444880fd110009003fc0fc0006e9020925ffc9520abfe000abc374810012ddc001000ff00000e1a1fc0124e88d83e007879e006cd0ec00927c4361f143c14f1430687600013a2000f801e0078018047c78a381d1847200cccb200f423e3c01c0f8a3390066019667a
  | 1, 2 => 0xddedd80ff77001fc03fc0fc0386ef6ec07fbb800fe01fe07e01c377b76036ddc005b00ff02b00e1bbdbb012444002580550158050888911bffffb6bfd555545155044448807fbb800fe00aa02800815797203f5d4007600ff03f00e08889137fa2248122affa9f8000
  | 1, 3 => 0xffefdc0fff78a7fc03fc0fccfaeff6fe07fbfc0ffe01fe07e1fcffffff03fddc007faaffaffaaff5536681feee003fd52ad6a552fddedd9bffffb6bfd57fd4fd5786ef6ecdc9555b596ab54a56ab4377b7627fddc907f00ff53f00e1bbdbb01feee003f807f81f8070
  | 1, 4 => 0xe001c71d83866144c4c5144c087000eb2c0dc07020e0e0820e043800718600e018103030410303bbfffdbfeeedabf807ffff807f44448adfd112409003ffffc0006e99336a5bbb6a2001fff8001fffffff03ffff6fff00ff03ffffeccad581fb33b7d2007f81fff8f
  | 1, 5 => 0xce0c1c61f03806340ccc1340c08780ee36c19c0306061e0860644383871c700e318d030334d030a1c037cd300702c181818618183ae0a1c61a838a6240c0c104cc28780be30c15c0f0606060821e4db818718600e01812323249230a1e01f8c300700c085858618593
  | 1, 6 => 0xbf204124aff92a403c3c003ff80780209241dc05001e1e0001e4088489d802236f800f000c0ff1e04004ec001103c00780060078311e1e30e07c019c833302c833908d8f18603e28ca4181810599e804078c300e006020c0c0820c25bfdbb8dfeef00ff81ff83f81f1
  | 1, 7 => 0xc019b6d83b81e0c3c3c30c1400780a9b6c1dc0f061e1e0001e402804ddb60ee07830f050c00f061203e6db07703c1868684106920801136d83b81e0c1414000140078065b6c1dc05001e1e1861e401407adb60e406020f0f0c30c24080116db022000007878618000
  | 1, 8 => 0xf01ff7ddbb87e1c7c7c71c7c98780ffb7ebfc0f6e1ebe1ae1ecc3c07fdb60ee07830f0f0c30f261e03fedb07703c1878786187930f01ff6d83b81e0c3c3c30c3c98780ffb6c1980a061e1e186144c3c07fdb60ee07830f0f0c30f261e03fc92044028185050618513
  | 1, 9 => 0x7f77ff6d83b81e0ebebebaebefbc3b89b6c1dc0f074b4b4514b31bc1ffdb60ee07832f2f2cb2f2ebecbfedb07703c187d787587d30f57ff6d83b81e0c3c3ebac3cf9f99ffb6c1dc0f061e1e1875f7c3c07ffff7fedfb75f5f5d75f661e03fdb6bcc6e9bad2d2ebad33
  | 1, 10 => 0xd2ec276274c81ff03fc03f03f187efffffe1df6fde1e1fffe1e7c3f7906db0efb2ec0f0ff3c0f381e1ffefb8771bc787879e78797bfbbff6daffdbf6c3c3c30ffffda5d45b6d6aad0b01e1e187e1b2bc2ffdb6aee2f8b0f0f0c33f2e1f37fedb07793e58787861879f
  | 1, 11 => 0xee020470b838e600ccccd00cc2f70700187c1c711866666186613b8000082e0e088033330003300442448e0111bfc019801a07f8f220204700808e600cc00d00cc2f00700493e21f078e0e0e38e09380380041e00380c303030c3009bfdbfedfeff03ff87ff87f87f3
  | 1, 12 => 0xee0e1c61b838a624cccc924cc2f7070e28bc10721a646469a6417b838710480821092222249220bdc1020e3f071cc69999882198088081071f838e634444441044077020438fc1c3108666669a6601981831c76063984333334d330a880810e3a02080219999a68000
  | 1, 13 => 0xee0e1dc725e38ce59999965992f7070ebafcdc771a6e6e69a6e17b83871dff5e39bd337735d334bdc1c39e7f075cd69999bae9985ee0e1c71f838e634ccccd34cc2f7070e38fc1c731a666669a6617b83871c7e0e398d333334d330bdc1c38e3e06188699999a69105
  | 1, 14 => 0xee9f3c71f83cf73cccccd34cc7ffbf7e38fc1c731b77777df777e65e3c1c7e0e398d99999a699b5de1df8e3f071cc69d9d9e79d97ff6edc71f838e634ceecdbcceaf72f5e38fc1c731a66677de663ffcf9f1c7e0e398d333334dbbbfdc1c3beffbf7ddebbbbbaebba5
  | 1, 15 => 0xeedfbefbf83ef7bccccfffccc7f768d1555c1f19c46667964662bb83ef9e7e0e3d8f33333cf330fdd9f38f7f071cf799999bf9985ffbf7c71fefdff7cccccd37fffaadab438eb6aacac666669b99ebbc3df1c7eae3f8f333334d3f2fff5eb8e3fcf1cef99999a699f5
  | 2, 0 => 0x4000820002008303030c000008100000022080218180001818000400200001c000c000c00c011de1ffefbf771fc79f9f9e79f97e10fe31c7b80f838f0f0e38f0b7ff7ee3fffbc73fe67fe6fe67d4cf8f11f83d239f233cc37233ebde1fb8fbf671cc7999f9a79995
  | 2, 1 => 0x11f1c08e074701cb03330cb03c087f00492223e0f98181e7981b047c582081b1c672c0c0c30ccf423e1c104088e0386464659647a10f000925c4761d343434d343408780041022380e1818186181a043c0000000100408080820809001000104088e03820202082020
  | 2, 2 => 0x22122780088fbe033003203fc788d8b1c003638ca5980190199e800408e00021c600cc00c80cc140020440000082004400440440a00000380008718011001001100000001c00001000198019000000000004000204200cc00000cc003de039c708fe0f8e1e1e38e1e9
  | 2, 3 => 0x1120410407c1084333300033380890208203e08421999800199c0448100001904010c8c8000c8e0224080000400000444400044500000010407c10841111000111000000082008000019998000000043c08e08131c670ccc0cb0ccd598387703e16e306e619e46e60a
  | 2, 4 => 0x1130418407c70843333300333c08972eaaa3e0e63b999869b99d444878c301f04612cccc082cce423c3821c0f821396666019667011b1610407c5194b333000333d08b8708203e08421999914599e8448104927f64a90dddd000dde02240830c0f8611866662086670
  | 2, 5 => 0x1130630407c51843333220333d089021c203e38c21999880199c044810e101f0c210ccccc80cce023e0830c0f8e1386666618667811f0410407c50943333208333c08f82041032380e1919186191e0468106181f1c270cccc410cce022c0830c0f8611866666186670
  | 2, 6 => 0x10f0838e054701c333332cb03455254bc7149553539999964661447870e381d08072cccccb200e00081071c02040106666659000000408208000000022222288000000001c7008100408888820000047c18e181f1c670cccccb0ccf42260c7080f8e3086666640667a
  | 2, 7 => 0x81038e07c719c9111104111000408104010208840000000000045c38e381f1c630cccccb2ccf423e1871c0f8e138666665966781160c38e07c308c333332cb33808b0618603e08421999914599c044810e381f0c230cccc410cce000a1471c030e3106666659660a
  | 2, 8 => 0x11a1438e07c719cb333104333808d0a1c703e38ce5999882199c046850c301f14652cccc000cce00122471c0f8e3396622648662a10f1038e07c719cb13130c3134334387c703e38ce4cccccb2cc9447870e381f1c67244cc43244e02362c71c0f8e3392222208667a
  | 2, 9 => 0x11f1e238da1c731a666669a66d08f8f10703a208e5119916511e847c788201b1465288888a2ccf423e3c41004082214444451445a11e1c38e07c719cb33332cb3380060c1c703e38ce59999964888046c58e381f1c672ccccc90ccf423e2871c0f8e33966666186678
  | 2, 10 => 0x11f1e38e07c719cb33332cb33d08f8f18603e28ca5999914599e847c78c301f14652cccc8a2ccf423e3c7140d8e3396664659667a11f1e3880287190b322328b32d08f8f145032388e5919196591e847c78a28191c472c8c8cb2c8f423e3c4100c8a2296464451647a
  | 2, 11 => 0x11f1e38e07c719cb33332cb33d08f8f1c703e38ce5999996599e847c78e381f1c672cccccb2ccf423e3c71c0f8e3396666659667a11f1e38e07c719cb33332cb33d08f8f1c703a388e5999996591e847c78e380c18462cccccb288b423e3c7180f8e3296666651667a
  | 2, 12 => 0x11f1e3bedfdf7bdb77776db77d08f8f1df6bebacedbbbbb6d99e847c78ef83f3def2ddccdb2ddf423e3c75d0fbe37966e6e5966fa11f1e39e47c759db33336db33d08f8f1c703e38ce5999996599e847c78e381f1c672cccccb2ccf423e3c71c0f8e3396666659667a
  | 2, 13 => 0x11fdfb8f47c719ff33332ff33d5dfdfbc717f7dff79999965fffccfcf9e383f3eff2cccccb2fffe23f7ef1c0f8f3bde666659667f77f7ef8e07c719cbbbbbbefbbfaafaf5c703e38ce5dddddf799e8cfcf9e381f1c672eeccef2eefe23efdf1c0f8e339666677de67f
  | 2, 14 => 0x11ffffdf47c7ddff3333fff33f88ffffe783e3cef79999df799fc47fffb6d191f57fc8c8fffc8fe23f3e7be8f8fbbfe6666db667a11f5ebdf47c759db3333fff33d08f9f3ef03e3eee59999fe599fc47ff8e791f1f67eccccfbeccfc23e3ff9e0f8e3b9e666679e67b
  | 2, 15 => 0x1ff1ff6d83bc1f0e3e3e38e3ed8cf8f9f7c3ff8fe79b9b9659be857c7afbe1f5c672cfcfcf3ccf43e43fedb0ff23c9e7e7861e7f313f1e7ee07cf1fcb3f333cb3fdeefefdc7fbfb8cff99ff97f99e957d7ae3f5f5c676ccffcbfccf5bbdbb71feee403fe67fe5f8070
  | 3, 0 => 0x22122490088ffe03c003c03fc7900900492e23f069e0a1e29e0b080480240201f800f000f00f0184024000000090005000500500c000000900807e00140014014000000004800012001e001e000000800000002004800f000000f0003fe3ffdf0ffe3f9e7e7e79e7fb
  | 3, 1 => 0xf021be493c41344fc3c030fc31f81000493e21b069e1e0a29e183c0800000f104810f0f0000f0c1e0400000400000050500005040800000003c41204141400014102000000008000001e1e00000000c3c80248311f870f0c0f30f0d85a27b13b166fc01f807f81f81c
  | 3, 2 => 0x4b45749252aa5e9fc3c3cf03c9e87600493a2120f9e1e1e78018101100249710d834f0f0f3c504080880124a004812787879e0000404400000000000282828a00000000004928012048a0a0a280003c0c80240f11f810f0f0f00f0d9e1e00104788e43878786187868
  | 3, 3 => 0x706400925c4360d3c3c3cf3c30302b00492c03f049e1e1e79e03157d3a249511d074fafafffc8f4a1e80124a88e83a787879e606840c40092544741d3c3c3cf1010087800492a23a0e9a1a1a6981a002000249511d07450505144040a0c80124a88681a787879e6060
  | 3, 4 => 0x80880000200481200000000000783b00493e23f069e1e1e79e1b3c3d00249f11d874f0f0f3cf0d1e0c80124f886c1a787879e7860c04400927c4360d3c3c3cf1410781000493e21b069e1e0a29e18200000249f10d83450505145040e1ec0124b88fc3a787879e786c
  | 3, 5 => 0x809800927c47e1f34143453414704700493e23f0f8e0e0e38e0921e23b249f11f87c5a5a5d75a67a1d80124f88fc3e287829e286080de00927c47e1f14143cf1416585d00493e23f0f8a0a0a29e1b202200249f11f87c5050514504101100124f88fc3e282828a2820
  | 3, 6 => 0xa09a00927c47e1f3c143c53c16504d00493e23f0f9e0a1e29e0b202200249f11f87cf050f14504141100124f88fc3e782828a782090f800927c47e1f343434d3434487c00493e23f0f9a1a1a69a1a203200249f11f87cd0d0d34504121500124f88fc3e686828a6860
  | 3, 7 => 0xc0cc00927c47e1f3c3c3cf1410606600493e23f0f9e1e1e78a083c2e80249f11f87cf0f0f14f0d9e1f00124f88fc3e787869a7868f0a800927c47e1f3c3c1453c30785400493e23f0f9e1e0a29e18302200249f11f87cf0f0514504161f40124f88fc3e786879a786c
  | 3, 8 => 0xf0fe00003c45a163c3c28a3c36787f00481403f091e141e51e133c3f80208911e078e0e0e38e0d9e1fc0249433916452d2d1452ccf0fe00002004812282828a2826787600493e23f0f9e1e1e79e18383780249f11f87cf0f0f3cf059a1f80124f88fc3e787879e6868
  | 3, 9 => 0xf0fe00927c47e1f3c3c3cf3c36787f00493e23f0f9e1e1e79e1b3c3f80249f11f87cf0f0f3cf0d9e1fc0124f88fc3e787879e786cf0fe00927c47e1f3c3c3cf3c36787f00493e23f0f9e1e1e79e1b3c3f80249d11f07cf0f0f3ce0d9e1fc0124e00d836787879e504c
  | 3, 10 => 0xf1fee0927c47e1f3e3e3efbe3f7b7f06493e23f0f9e5e5efbe5b7d7fb2249f11f87cf0faf3ff0f9e1fd5924f88fc3e78787fff86ff3fe64927c47e1f3c3c3cf3ebff87f00db7eeff5f9ebebe79ebb3c3f80249f11f87cf0f0f3cf0d9e1fc0124f88fc3e787879e786c
  | 3, 11 => 0xf2fe24927ccffff3c3c3cf3ff7fd7f0a493e37f3fbe1e1e79e7b7c3fcd249f11fd7ff0f0f3cf0dfeffdd924f88fc3e7d7d7fffd7ff7feec927c47e1f3ebebfffebffa7f44493e23f0f9f5f5fffe1b3dff90249f11f87cfafaf3cfaf9e5fc4924f88fc3e7d787fe7d6f
  | 3, 12 => 0xfdffd89b7e67e1ffc3ebcffc3e6ef6ec4ffbb920ffe1ffe7e01c11112227f4449024f0fff3f0001e1ff7db6f88febff8787fff86ff0ffbedb7c47f5ffc3c3fffc37a06fdf6da8036adfe1e1ffe003feffdd249fbbfffff0f0f3cfffff7fee924fccfebff87879e7d7f
  | 3, 13 => 0x201223900887f803f003e03f077f7f0e79fe3ff3fbe7e7efbe7b7fbf8734df19f97df2f2f7df2dbfdfc38e3f079ce6d9d9db6d9cdee4e1cf3f83ae6b7cfcfdf4cc2ff7f00597e3ff1f9e7e7e79e7b3b87873c7e0ff98df333f4df31bfbffb13ffeefc3ff87ff9ff87c
  | 3, 14 => 0xf0fe01927cc7e9f3f3c3cf3f3618f9f1cf07e3fce5f999f65f9f8c7cf8e381f1e672eccceb2ecfc23e3c73c1f8ff396e666d96e7a11f1e39e07c759cbf333ecb33d189920ca07e3f421f999e01f9f0c7c78e383f1ce72fccccb2fcf4624082081f825087e660007e70
  | 3, 15 => 0xf0fe01967d47e1f3f3f3cf3c3628b220cb2be1a469f9f9e7999c3c7c78e38ff1ce72fcfccb2fcf4a3e3c71c2f8e3397e7e659667af12041043fc12843f3f0003f38289020820be08421f9f800199c3c3f88e49f31fe7cfcf0fbcfcdde1fc4524f88fe3e7c787de7c6e
  | 4, 0 => 0xf0fe829a7c47e1f3e3e3efbc3628faf1cf2be3acedf9f9f7d99e947d78a69591d476f8f8fbec8f4a3ebc71c0f8e339767675d667a11f1e39e57c759db73736db33d202241cf28812049f9f9f7c0003c7f90659ff1fa7cfcfcf3cfcf9e3fc8124fc8fc3e7c7c79e7c7c
  | 4, 1 => 0xf0ff029a7e47f1fbc3c3cf3c3648fcf1cf3fe3fcfdb9b9b6db9ea47e78a69f91fc7ed8d8db6d8f523f3c71c4f8f33d6666659667a8089039e7fc7f9f951514515104044814d3f23f8fca0a0a28a081c7df8e797f1fe76fcfcfbefcfde1fd073cfa8fc3e7e7e7df786c
  | 4, 2 => 0x2200000000000002a800002a800000009004449500aa00000aa00000004800000000ff000000001e3ffc73cff8ff3f7e7e7df7e7ef1ffe29a7e47f1fbe3e3efbe3f78fff1c713e3ccf5d9d9d75d9fbc7ff8820881244aa8a8aaaa8bde1fe073cff8ff3f7a7a79e7a6c
  | 4, 3 => 0x3f0000240015401400000110900d80447f501fe01e01fe3088408e80223ce80ff00c80ff14459b32569112577ff8001fff80bbbb75202eedbf6ffc00003fff910912900446df01fe00001fe3c884894802224a80ff00ac0ff1e4400024011125407f800007f80
  | 4, 4 => 0x3f0088ffe0154014015400000012000024a000000000000088000fc0222da80ff00fc0ff00402407e0100fc007f807e0780c001023f000875803fc03f033054cd4a9f8133120b7fe01f8001c000000fc00009000ff00fc0000000000480000000055005600000
  | 4, 5 => 0x22122640088dbe02a802b03fc79109132000024a015401581543c00000fc0223ff80ff00fc05500440007e0111ffc07f802807f80201203f0088ffe03d403c03d46000811f80447ff01ba01b01ba2955932fc0223ff8055aa52b55a044244fe0111ffc02a802807f8f
  | 4, 6 => 0x221227f00006d403fc03f02a87910913f80447ff01fe01f81fe3c88489f80223ef80ff00ec0ff1e44244ec0111b7c07f805607f8f22122760088dbe03fc02b03fc7910913680403fa01f401f81f43c88489f00021e700ee00ec0ee1e44244c8daaa929a552ad6a552f
  | 4, 7 => 0x221227f0088ffe03fc03f03fc7910913f80447ff01fe01f81fe3c88489fc0223ff80ff00fc0ff1e44244fe0111ffc07f807e07f8f221227f0088ffe03fc03f03fc7910913f80447ff01fe01f81fe3c88489fc0223ff80ff00fc0ff1e44244fe0111ffc07f807e07f8f
  | 4, 8 => 0x33b367f00ecfff4bfc03f03fffd50d1bf81457ff13fe01f81fe3ddddbbfc0223ff80ffaafebffbeeeeddc8000092805555575d55f6656aff0088ffe03feabfaffc7910913fb6eefff69feabfa9febc88489fdb667ffa4ff55fd4ff1e44244fe4911ffd27f807ea7f8f
  | 4, 9 => 0x2612affd899ffe03fc3ff0ffc79780ffb6c5dc9f07fe1e187fe4c8b7effed223ffefff00fffff1e45bf7db6800dab7d5007ffd50f229b37fb488fffbffc03f53fc7912b57fda447ff49fe01ffffe3eeeeddfc0bbbffdbff00fc0ffff7776ec805ddb7edd5005607fff
  | 4, 10 => 0xee0e1ff1f8bffe35dccdd35dc2b30b17f8ec4fff09fe67f9bfe3fb8387fc7e0eb98dff33fcd330bdc244fe1717ffc07f99fe07f8fee0e1d71f8b9ee37fcccd37fc2f70000905c5c9501fe66001fe00bc4ffff62efff83ff0ffc3ff3e5e27fedb07793c1d787d61d79f
  | 4, 11 => 0x1120412407c10843ff30003338197913f90667ffe1ff81fe1ffbc8a489fc8333fff0ff40fd0ff5e44a44fe4111ffd07fe07f87f8f323227f00ccffe43ff03f03ff7f76fdffdfc5fffdffe67ffffe3fb878ffc7e2fff8dff33fcdff1fdc3c7ce3f079ec6dd99de6dd8f
  | 4, 12 => 0x33f241b60fcfebc3ff33cc3ffe19f8f1d707e79de5ff99965ffe8cfc78e381f1c672eecccb2eef423e3c75c1f9e7796ee66596efa11f1e3ae07c719cbff332cb33d1990209207e49521ff98001ffc0cc8104101f04210eecc000eee0224082481f925486ee60006ef0
  | 4, 13 => 0x333267f40fcffe43ff33f03fff999933f80767ff21ff91f81fffcccc99fc02a3ff80ff88fc0ffbe6664ce880f8b3887766560777f112043f40fcffe437731403778110913fa04c7ff01ff99f81fe3c44810fd01f0d210ffccfc0cce067e7c77c1f9ff797fe67d97ffe
  | 4, 14 => 0x2252a7f8088ffe03fe23f8bfc7910913ff04c7ff41fe89fa1fe3cc7cf8ff83f1fe72ffccff2fcfc23e3c7fc0f8eb397fe67f9667a11f1e3ce07c719cbbb33bcb33d08f8f1ff03e3ace5bb99b6599e801020ff80409020ffccff2000067e4cfec1f9fff87fe67f87fff
  | 4, 15 => 0x31f3e3fe0fcfffcbf733ecbf7f08f8f1ff07e7ffe5bb99b65bbe847c78f381f1e772cccccb2ccf4010207fc1f9fff92aa22882aa03372e7fe0fcffec3ff33fcbfff99f8f1ff07e7bde5ff99fe5ffe8cd830ff83f2dab0ffccff2ffe044a54ffc131ffd07fe67f97f8f
  | 5, 0 => 0x33f3e7ce07c79dcbbb33bcbbbf99f9f32401024a8555115c5557c47c78ff83f3fff2ffccff2ddf46766cffc1f9fff97fe67e87fff33f1e3fe0fcfffcbff336cbffd19d0a1ff07e7ffe5ff98a21ffc08a4c9ff83f3fff2ff44fd0ff5e45264ff0151ffe17f807e07f8f
  | 5, 1 => 0x33f3e7fe07c7ddcbff33fcbbbf99f9f3fe07e7ffa5ff99fc5fffccfcf9fb83f3eff2ffccef2fffe67e7ced81f9b7e97fe65717fff33f3e7fa0ecfffcbff23fcbfff99f9f3fc0547ff85ff11fc5ff7ccfcf9f783f1ff72feccff2fefe67e7cdb41c8feb97d647f97d7f
  | 5, 2 => 0x808801b27ccfebf15541451550787f00d93e23f0f9ffe1e79e1b3c8800480f324a90fff0000ffc067fffffe9f9ffffffe67ffffff33f3e7fe0fcfffcbff33fcbfff99f9f3ff07e7ffe5ff99fe5fffccfcf9ff83f3fff2ffccff2fffe67e7cffc1f9fff97fe67f97fff
  | 5, 3 => 0xf0fe02d27c47e1f3ebc3ff3c36202201f928012049ffe1ff80003c8c89fc0f33ff90fff0fc0ffdec4244fe0311ffc07ff87e07f8ff2fe01b27ccfebf3ffc3cf3ff6797f00493e23f0f9f5e1e79f5b28a2006c9f33fafcff50514ff41e1fc0364f99fd7e7af879e7aec
  | 5, 4 => 0xf0fe03f27ccffff3d7c3cf3d76787f01693e23faf9e1e1e79e1b202200fc9f33fffc55505145541011005a4f88febe282828a2820625627f2588ffe93ffc3ff3fc7b12b13f80447ff01ff41fd1fe3c88489fc9623ffa4ff50fd4ff1fe1fc07e4f88fc3e7ff87fe786c
  | 5, 5 => 0xf2fe27f27ccffff3ffc3ff3ff7f97f13f93e67fff9ffe1ff9ffbfcbf89fc0a23ffc8ffa0fe8ff9fe5fc4da4f88febe7d787fe7d6ff2fe264020049522aa82ba2aa7d14d13f93e67fff9fea1fa9febe8a689fc0a23ffc8ff00fc0ff1f45344da4f88febe7d287ea7d2f
  | 5, 6 => 0x4400012491100003fffc00000022000000000000015554000000000000492444000055550000001e7ffcffcff9ffff7ffe7ff7ffff3ffe6da7e47f5fbebe3ffbebfb9fbf3ff2fe7ffedfff9ffdfffd895a9ff9663ffa4fffcffeff1ea3ebc7fcaf8eb3b7ffe7ff667a
  | 5, 7 => 0x112041249fd92a437774003778330000924ccc9501fffe001fe03d0800492f544810ffff000f0c0aa4082492fa21087fff80066705520410407c10843bbb8003338089020924be88421bbba00199c3b8000492e4e0880ffff000330089366a4922292a5ffff800000f
  | 5, 8 => 0xdd204124bff92a4157fc001578442b56925ffc9520aaab5d6aabeec810492ffe4a905555000ffe1100002497ff25482aaa8002aa0880000002220000000000000003b9020924fec9521fffe001ffc1548104927f64a90ffff000dde0664082493fb25487fee8007ff0
  | 5, 9 => 0xcc000124bff92a43fffc0015505d9020925ffc9521ffba001ffc2a8000492ffe4a90ff55000ff41f24082497ff25487efe8007ef0f8200124bff92a43d7d4003d704c9020925ffc9521bbba001bbc264810492ffe4a90dddd000dde1324082084fc210866660006670
  | 5, 10 => 0xff204124bff92a43fffc003ff87f90209259980001fffe0015543fc810480aaa4a80ffaa000ffa1fe4080007cc24087d7d0007d70ff20410427e10843bbb8003bb87f902049311120495554a295543fc8100008880000aaaa000aaa1ba4082497ff25487fff8006ef0
  | 5, 11 => 0xff264d24bff92a43fffc927ffaff9020db7ffdb569fffea29ffc3fc810492ffe4a90ffff000ffe1fe4082497ff25487fff8007ff0ff204124bff92a43fffc003ff87f9020925ffc9521fffe001ffc3fc810492ffe4a90ffff000ffe1fe4082497ff25487fff8007ff0
  | 5, 12 => 0x8f01ff6dbff93e4d7d7c30d7d9a780ffb6c9dc0f07fffe1861e4fffb764bfffe4affffff03fffe1bbdbb25feee003fffff81f8070ffbb7524bffdbf6ffffc003fffffbb76925ffc9521ffff5d7fffffd932492ffe4a90ffffaebffe1fe64ca497ff25487fffd607fff
  | 5, 13 => 0xff6041a6bffb2ac3ffff0c3ff87f972ebafffcf73bfffe69bffd7fcb97596ffe6b99ffff249ffebfe5cb8e3f471cc6dddd9a6ddd5ee0e1d75fff9ee75dddcd35dd2f7070ebafc9c731bfffe69a6617fc87fdb6ffe4f93ffff0c3ffe7fe43fedb47703c1d7d7861d7d3
  | 5, 14 => 0x77f1e3ae9fdf3bcbffff2cbffd2af8f1d74beb8ce5ffff96599e957c78e381f1c672eeeecb2ccf423e3c75d2fae3396eeee59667a444083ae91120083ffff2c80007f9831d25fff9d21ffff901ffebfcc18c92fff4e90ffff880fff5ffe0834d7ffe5787fffe187ff8
  | 5, 15 => 0xfff1e2082224110aaaaa28aaad7fd0a1d75fff9de5fffe821ffc3fe850cb2fff4ed2ffff000ffe133e3c75d7ffe7796eeee596efa99f1e38e27e719cb33332cb33d444081d75fff9de4aaaa820aa83fd830ebaffecab0ffffcb2ffe1fec186597ff25487fffc517ff0
  | 6, 0 => 0x55f44092564741d3ebebcf323c222200db68892049ffffe780003fcc906d2ffffa90fffff00fff9fe6482497ffb5487fffd007ffcff2041b4bffb6a43ffffc03ff87ff8f1d75fff9de5ffff965ffebffc78cb2fff4ed2ffff8a2fff5ffe3c71c4fce3397777659777a
  | 6, 1 => 0xf6fe01b6fddfebf3ffffcf3ff63bb220db6fedb569ffffe79ffc3d3f806dbf55f87cfffff3cf0d9e9fc0124f88fc3e7d7d79e786cc48801b6fd57e1f3fffd451410787f00db7eabf0f9ebebe79e1b2022006dbf55f87c55555145040abe8836dafae93a7ffff9e6678
  | 6, 2 => 0xffa840927e67e1f3ebe9453eb87c7f00db7ffff5f9ebebe79ebb3e3f80249f99f87cf0f0f3cf0d91110036dffffd7e2aaaa8a2aa0888800927e67e1f141414514107fb220db7ffdb569ffffe79ffc3fd910492ffe4a90ffffa28ffe1fe40836dfff6d5a7fffa8a7ff0
  | 6, 3 => 0xfffe41b6ffffebf3ffffcf3ffe7fff20db7fbbf0f9ffffe79f5f3fff90492fff6ad8ffffa28fff9fffc8364fddfd7e7ffd79e7ffcfffe40927e67e1f3ebebcf3ebe7fff20001112409155554515573fea106dbffffafcffff514ffe1ff5082497ffb56c7fff8007ff0
  | 6, 4 => 0x661227f4999ffe03fffff03fc7b30913f80447ff01ff55f81fe3c88489fd2667ff80ff55fc0ff1eaa60c7e92faeb087ffffe0667a440003f491124003fffff000007ffff1df7ffffdfdfffff7dfffbffff8a69f99fc7efafafbefafcabebc77dafaeb3b7ffffdf667a
  | 6, 5 => 0xff2043f4bffffe43fffd403ff87f9021b25ffedf21fffe001ffc2a8489fd2fffff90ff55fc0ff5f54244fe0555ffc07f807e07f8f880003f4bffffe4155554015507f9021fa5ffdb521fffff81ffc3fc810d92ffe4a90ffffac0ffe0ee64cfe93fbffc87ffffe07fff
  | 6, 6 => 0xfff3e7febfffffcbfffffcbfffbbf9f3ff4fefffe5fffffe5fffd994a9ffa667ffa0ffffff2ff1eabe3c7fd2faeb397fffff9667aff3267f4bffffe43fffff03fffff9933b25ffedf21ffff581fffffcc99fc0aabff80ffaafc0ffbffe64cc8044492805555560555f
  | 6, 7 => 0x4083ffd112409377776d8000222245ffe8892048abfea7e0000ccc99fff44490245555514aabe000007ffa2248122aaaa8a0000000002490000000000000000007fff33fb7ffffff9ffffff9fffffff99b49f99fd7cfafaffcfafeccac4fedb33ffd27fffffe7f8f
  | 6, 8 => 0x44448bf900024003feabfac0002222456da8012049f5f5ffe000111122f3c0408020eeeeefb00008889149219925485555575aaa044448a4900000002aaaabac000220001ffe8892049fffea28000000000fff4449024ff55fd40000808807ffa2248127afaf9e0000
  | 6, 9 => 0x44448bffd1124093ffffffc000222245ffe8892049ffffffe000111122fff4449024fffffff0000888917ffa2248127ffffff800044448bffd1124093ffffffc000222245ffe8892049ffffffe000111122fff4449024fffffff0000888916db22200007fffd758000
  | 6, 10 => 0xcc4c9bfff13240b7ffffffc000226fdfffe88b6adfffffffe003d137efb6d001b56faaaafff001eeeeddfffa2248127ffffffd55f7776ee4900000002aaaabaeaafb32b57ffe8892049fffffff543d11122fff776dab4fffffff5540888917ffa2248127ffffff8000
  | 6, 11 => 0x4f45ffffd332549fffffffc289a7a2ffb6c1dc0f075f5f5d61e4c3c07ffff4ee97a75f5f5d70f268c895fffa334bd27ffffff8783ddeddbfff77241ffffffffc0386ef6ed27fbb800ff55ff5fe01c377b76fffddc907f55ff53f00e0abcb97ffaea483b7ffffff8070
  | 6, 12 => 0x54f48bffd55741d3fffffff0342a3245ffeaa9a069fffffff8183bb7effffe4fbdeffffffff331fdc9d3ffff275cd6fffffff9985ee4e9e79f838e636eeeefbccc2f7070ffffc9d735aeeeeeba6617b9122fffe4e98a4fffffff33009e8bffffa774bd3fffffff8793
  | 6, 13 => 0x5564cbffd75340d3fffffff2382ab265ffe9892049fffffff114155932b6d590d034fafafffc8e0aac9969a0f821087777575e670112043ffd7d348d37775453338222a55ffe8cbac49fffffff98291152afff4459424fffffff8814888917ffa3269127ffffffe600
  | 6, 14 => 0x51f5e3ffd7d759dbf7f7efb33d08f8f1ffebebacedbbbbb6d99e847c78b6d591d476d8d8db6c8f423e3c79e0f8e3396666659667a008103ffd7d759d955554511102aba75ffebebac69fffffff99e957d32fff5f5d274fffffffccf0aac997ffafa691a7ffffffe670
  | 6, 15 => 0x55f5ebcf07c719cbbbbbbef33d2afaf5248102088555555d7116957972fff5f5d676fffffffcce0898b17ffafaeb3b7ffffffa22044c58bffd316519bffffffc0002af8f1ffebebacedffffb6d99e956850fff5f5d676ffff514cce023e3c7ffafaeb3b7feeffb667a
  | 7, 0 => 0x55f5ebffd75751dbfffffff23d2afaf5ffe98b28cdfffffff116957d7afbe5f5c672ffffefbccf4abebd6db2faa3297fffd75e67a55f5ebff07c759cbffbbfef33d2afaf5efabe3acedfdfdfff99e957d7ab6d591d476fafafffc8f4abebd5b6ac8ea3b7d7d7ffe47a
  | 7, 1 => 0x64568bffd116c093ffffffe806322245ffec89b049fffffffe00157ffffff5f5f77ffffffffccfeabebd7ffafaeb3b7ffffffe67a55f5ebffd7d759dbfffffff33d2afaf5ffebebacedfffffff99e957d7afff5f5d676fffffffccf4abebd7ffafaeb3b7ffffffe67a
  | 7, 2 => 0xc4cc8bfff116c1b3ffffffc0006266456dbe23f0f9f5f5ffea083c3f80ffff55f87cf5f5f3cf0d9e1fc05b6f88fc3e787879e786c808803fffd57e1f155554514104044016dbe23f0f8a0a0a28a083d1922ffff54d834ffffffff0c0c8ad17ffb22fc127fffffff80c
  | 7, 3 => 0xf5ffeadb7e47f1fbebebfffe3f3afbf5ffefebfcedffffffff9fbd3fa2ffff55f87cffffffff0d9e9fd17ffe22d8367ffffffd04cf4fe8bfffd57e1f3fffffffc367a7f456dbe23f0f9f5f5fffe1b3d3fa29248012048aaaaaeba099899917fffaafc3e7ffffffa820
  | 7, 4 => 0x221227ffd99ffe93fd57f53fc7910913fc8447ff01fe01f81fe3c00000fff667ffa455555145500ccad5fffb336d527ffffffff8f66448bffd99b6a93ffffffffc0332245ffe8892049fffffff540111122fff666daa4fffffff5501ebffd7ffffaff3f7fffffffe7e
  | 7, 5 => 0x6656afff098ffe83ffbbfeffc7b32b57fc8447ff01ff55fd7fe3d995ab9240012500aaaaaebaa1e888917ffb33ffd27ffffffaa8044448bffd116d493ffffffc000330913ffeccfff49fffffa9fe3d89589fff667ffa4fff5ffcff1e44a54fffb33ffd27feeffb7f8f
  | 7, 6 => 0x6656afffd99ffe93ffffffffc7b32b57ffeccfff49ffffffffe3d995abfff667ffa4fffffffff1eccad5fffb33ffd27ffffffff8f6656afffd116d493ffffffea87b32b57fecccfff01fffffd7fe3d995abdb66676f80ffffaebff1eccad5ff6b11ffd27ffd7ffff8f
  | 7, 7 => 0x11f1e3ffdfdfffdb77776db77d3bbb77ffefefff69ffffffffffddfd7afff7f7def6ffffffffff4eec997ffbfb6d5a7fffffffff0ee5ebffff9bffeb7ffffffffc7b7abffffeddfff4fffffffffe7d995abfff667ffa4fffffffff1eccad5fffb33ffd27ffffffff8f
  | 7, 8 => 0x77f7efffdfdfffdbffffffffffbbfbf7ffefefffedffffffffffddfdfbfff5f5f776fffffffeefeefefdffe1f9fff97ff77fdffff77f7eedb5e47f5dbebebfffebfbbfbf7e783e3cee5dddddf7ddfd57d7afff7f7fff6fffffffddf467e7cfffbfbfffb7feeffb7fff
  | 7, 9 => 0xff64ca4922200002aaaabaeaa8662245fffffdb569ffffffeaa8331122fffccc9024fffffff0001fe4087fffff6d5a7fffa8a7ff0ff20436dbff92a43fffc003ff8440001fffffdb568aaaaa28aa83dbfabffff77fffcfffffffffdfedfd5db6f88febe7d7d7fffd6f
  | 7, 10 => 0xfffecbffffffebf3fffffffffe7fff656dbf33f0f9f5f5ffff5f3ffd7affffffdef6ffffffffff5fec997fffff6d5a7fffffffff0ff64cbfff3324093ffffffeaa87fb265fffffdb569fffffffffc3fd932db6ffe4a90ffffaebffe1fec995b6fcc6c1a7d7d7fffd70
  | 7, 11 => 0x888912db7e67f5fd4141451410444489e793f3cef68888820888222244db68ef27cb050500005011112249244492a580000000000888912492224952c00000000007fbb77ffffffff69ffffffffffffddbbdb6fff6f90ffffaebfffffeeddc9244492805555575d55f
  | 7, 12 => 0xbbbb76492eedbf6c0000003fffc44489fffffffffeaaaaa28aa8222244ffffffffff55555145541111227fffffffffaaaaa8a2aa0888913fff336d5bd5555450000444489fffffffffeaaaaa28aa8222244db6fff6fdb55550005541111227f2555ffe5aa802802a80
  | 7, 13 => 0xee8f1e79fa3cf73cccccd34cc2c7c4fffffffffffebebebaebece3e27fdb68ef27cb0f0f0c30f27bbdbb7fffffffffaaffa9faaf0ddedda4ff77495fc03fc0fc038446fdffffffffffeaaabffeaabe237efb6d889b56f0000fff001f7776effffffffffaaaaa8a7fff
  | 7, 14 => 0x88c993ffffffffff77776d95504cd4a9ffffffffffbbbaa29bbc266a54ffffffffffdddd514dde13352a69a4fcb3ade6660006670889933ffffffffff7557653755444c99ffffffffffbaabb29baaa63e44ffffffffffd5d5d34d5d1dd1e3ffffffffffbbbbbaebba5
  | 7, 15 => 0x99f9f3ffffffffff77776db77d4cfcf9ffffffffffbbbbb6dbbea67e7cfffdfdf77fdddddb6ccf533f3e7fe5fdfffdeee66d96efa99f9f2db7e67f5ff63636db63d4cfcf9e793f3cef7999996599ea67e7c924889254b88888a288b5119327fffffffffeeeeedb2aa0
  | 8, 0 => 0xf8ff13ffffffffffd7d7cf3d767c7f896dbf33faffe1e1e79e1b3e3fc4924889254ba0a0a28a099919a27ffffffffffafaf9e2aa0c8cd13ffffffffffd7d7cf15507c5489ffffffffffebeaa29eb82a26c4fffffffffff555f14f559513627ffffffffffaaaf8a7aac
  | 8, 1 => 0xaa9b36492224952ea802b02a87c44489fffffffffffeabfa8aa8222244ffffffffffff55fd45541551227fffffffffffaaa8a7fa0aa8913fffffffffffd55453fd07cfff9fffffffffffbfbf7dfbfbe7ffcb6df99fd7ff8f8fbef8fdf1fe27ffffffffffafaf9e7aec
  | 8, 2 => 0xbbfbf7ffffffffffff77fdbfffddfdfbff97f7fff7ff99fe5fffeefefdf3c9f9e77beeccef2eeff55366ffffffffffffaafea7fafaa9b37fffffffffffd57f53fd7d54d9bfffddfffdffeabfa9fe3eaa6cdfe4aabffcbff00fc0ff1f55366db6fccfebffd287ea7d2f
  | 8, 3 => 0xffa953fffffffffffffd453ff87fd4a9b6dffedfb7fffe001ffc3fea54b6df99fd7ffafa514fae1ff52a49244492a5d5550005550cc8913fffffffffffffd451550664489fffffffffffffea28aa83ebfcdfffffffffffff5ffcffdff5fe6db6fccfebffd787fe7d6f
  | 8, 4 => 0xcccd9adb7e67f5ffebebffd4106666cd2491124a9755555d60003feeddfffffffffffffffd4ffffff76eedb7ffb7edffffd607fffffff53ffffffffffffffcf3ffe7fffa96dbf33fafff5f5e79f5f3ffe7cffffffffffffffdb6fff5ff52a7fffffffffffffa8a7ff0
  | 8, 5 => 0xfcff9bfffffffffffffffffd767e7fcd6dbf33fafff5f5fffe1b377f7efffffffffffffffffddf5bbfbf7ffefefbbffffffffe67addfdfbcf27e79defbbbbbef33d6666cdffffffffffffffffeaa8333366fffffffffffffffff5541999b37ffe66dab7fffffff8000
  | 8, 6 => 0xffeddbfffffffffffffffffff87ff6edb6dffedfb7ffff5d7ffc3bb7effffffffffffffffffff5fddbf7fffffffffffffffffffafeedfbffffbbfffbfffffffffc7f76fdffff99b6adffffffff543fbb7effe4aabffcbffaafebff1fddbf7c9244492a5d555575d50f
  | 8, 7 => 0xffffff6da3bc9f2ebebebaebefffffffb6d1de4f975f5f5d75f7ffffffdb68ef27cbafafaebafbffffffc9feee92bfd57fd7fd57ffffffedb6226d5beaaabffeaafffffff249776dfb755555d7fffffffff924889254baaaaaebaabffffffc9244492a5d555575d55f
  | 8, 8 => 0xffffffcf27e79defbbbbbefbbfffffffe791934ad7dddddf7557ffffffd349f9675beeeeaebeeffffffff92454f3a5f755775f75ffffffecb266795efababbefabfffffff3fffbe7bff77ff7ff77fffffff9e7e8f3dcfbbbbbefbbbffffffcf3f479ee7dddddf7dddf
  | 8, 9 => 0xfffffedb7e67f5ffebebfffebfffffff6dbb33eafff5f5fffd5fffffffb6dd99f57ffafafffeafffffffdb6e44dab7fd7d7ffd55ffffffedb7226d5bfebebffeaafffffff249f32dab7f5f55d7f5fffffffb64a89fd4bfaaafebfabfffffff9e4fcf3bdf77777df77f
  | 8, 10 => 0xffffffdf7fe7fdfffbfbffffbfffffff6dbf33fafff5f5ffff5fffffffb6df99fd7ffafaffffafffffffdb6fccfebffd7d7fffd7ffffffedb7e67f5ffebebfffebfffffff6dbf33fafff5f5ffff5fffffffb6df99fd7ffafaffffafffffffdb6fccfebffd7d7fffd7f
  | 8, 11 => 0xfffffffb7eefffffffebfffffffffffffdbf77fffffff5ffffffffffffffcbfbfffbffeeffbfffffffffff2555ffe5ffd57f5ffdffffffff92aafff2ffeabfaffeffffffffc91136a97ff55fd7557ffffffda4aab6fcbffaaaebffbffffffed2555b7e5ffd5575ffdf
  | 8, 12 => 0xffffffffffffffffffffffffffffffffffffbbfaffffffffff5ffffffffbefffeffbffffefbfffffffffedb7ffb7edffffd75ffffffffff6dbffdbf6ffffebaffffffffffb6dddedf97ffff5d7ff7ffffffdb6ccd254bffffaebaabffffffedb66692a5ffffd75d55f
  | 8, 13 => 0xfffffffffffffffffffffffffffffffffffddfffdffffffffff7fffffffffeefffeffffffffffbffffffffffeefebfffffffffd7ffffffffff7f7ddfffffffffbbffffffffff99b6adffffffff557fffffffffccdb56ffffffffaabffffffffb7ffffedffffff5ffff
  | 8, 14 => 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1142 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_1128 : ∀ i, 1128 ≤ i → i < 1142 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 14 1128 = true)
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
private theorem wjoin_1104_1142 : ∀ i, 1104 ≤ i → i < 1142 → wireDOK i = true := range_split wcheck_1104 wcheck_1128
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
private theorem wjoin_1056_1142 : ∀ i, 1056 ≤ i → i < 1142 → wireDOK i = true := range_split wjoin_1056_1104 wjoin_1104_1142
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_768_960 : ∀ i, 768 ≤ i → i < 960 → wireDOK i = true := range_split wjoin_768_864 wjoin_864_960
private theorem wjoin_960_1142 : ∀ i, 960 ≤ i → i < 1142 → wireDOK i = true := range_split wjoin_960_1056 wjoin_1056_1142
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_768_1142 : ∀ i, 768 ≤ i → i < 1142 → wireDOK i = true := range_split wjoin_768_960 wjoin_960_1142
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_1142 : ∀ i, 0 ≤ i → i < 1142 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_1142
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1142 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_1142 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1142 then wireAt i else 0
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
private theorem z5_c0 : span (Z 5) 16 0 = true := by decide +kernel
private theorem z5_b0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok z5_c0
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := z5_b0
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
private theorem z6_c9 : span (Z 6) 20 288 = true := by decide +kernel
private theorem z6_b9 : ∀ i, 288 ≤ i → i < 308 → Z 6 i = true := span_ok z6_c9
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 308 → Z 6 i = true := range_split z6_b8 z6_b9
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 308 → Z 6 i = true := range_split z6_m2_0 z6_m0_4
private theorem z6 : ∀ i, 0 ≤ i → i < 308 → Z 6 i = true := z6_m3_0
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
private theorem z8_c50 : span (Z 8) 31 1600 = true := by decide +kernel
private theorem z8_b50 : ∀ i, 1600 ≤ i → i < 1631 → Z 8 i = true := span_ok z8_c50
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
private theorem z8_m1_12 : ∀ i, 1536 ≤ i → i < 1631 → Z 8 i = true := range_split z8_m0_24 z8_b50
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
private theorem z8_m4_1 : ∀ i, 1024 ≤ i → i < 1631 → Z 8 i = true := range_split z8_m3_2 z8_m1_12
private theorem z8_m5_0 : ∀ i, 0 ≤ i → i < 1631 → Z 8 i = true := range_split z8_m4_0 z8_m4_1
private theorem z8 : ∀ i, 0 ≤ i → i < 1631 → Z 8 i = true := z8_m5_0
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938439574826667957993603072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (340282366920938439574826667957993603072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938439574826667957993603072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 7 → Bool => (340282366920938439574826667957993603072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_full

end PEqualNP.Outside.V_meta_112063__k11_aux

theorem PEqualNP.Outside.V_meta_112063__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938439574826667957993603072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938439574826667957993603072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112063__k11_aux.upper, PEqualNP.Outside.V_meta_112063__k11_aux.lower⟩
