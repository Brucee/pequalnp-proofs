import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123284

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 0xffffffffffffffff

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by
  unfold Masked; simp

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem masked_xor {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ^^^ b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_xor] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl

def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha

theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)

theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]

theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit

def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws

theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]

def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w

theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]

def recipeGateBin (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  availB bank ac && availB bank bc &&
    (Nat.beq vc (binOp cut 0 ac bc) || Nat.beq vc (binOp cut 1 ac bc) ||
     Nat.beq vc (binOp cut 2 ac bc) || Nat.beq vc (binOp cut 3 ac bc))

theorem recipeGateBin_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBin cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBin at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, availB_spec] at h
  obtain ⟨⟨ha, hb⟩, ((h0 | h1) | h2) | h3⟩ := h
  · exact ⟨ac, bc, 0, by omega, ha, hb, h0⟩
  · exact ⟨ac, bc, 1, by omega, ha, hb, h1⟩
  · exact ⟨ac, bc, 2, by omega, ha, hb, h2⟩
  · exact ⟨ac, bc, 3, by omega, ha, hb, h3⟩

def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l

def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws

def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed

def replayRec (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canon cut w
      if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
        v :: next (v :: bank)
      else next bank) hist bank

theorem replayRec_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRec cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank
      (if needed.contains (canon cut w) && !(availB bank (canon cut w)) &&
          recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) then
        canon cut w :: replayRec cut needed hist (canon cut w :: bank)
      else replayRec cut needed hist bank)
    split
    · rename_i hyes
      exact ⟨recipeGateBin_spec (Bool.and_eq_true_iff.mp hyes).2, ih _⟩
    · exact ih _

def boundCloses (target : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, goal) := bound
  let (fuel, ws, hist) := state
  Nat.beq (canon cut target) goal && !(Nat.beq goal 0) &&
    forceW (fuel - flatCount cut ws) (fun rem =>
      if Nat.blt rem lower then
        forceWs (recipeStart cut stock ws) (fun start =>
          if Nat.blt (start.length + rem) lower then
            forceWs (recipeClose cut stock hist start) (fun needed =>
              if Nat.blt (needed.length + rem) lower then
                forceWs (replayRec cut needed hist.reverse stock) (fun replay =>
                  Nat.blt (replay.length + rem) lower &&
                    ws.all (fun w => availB (replay ++ stock) (canon cut w)))
              else false)
          else false)
      else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => boundCloses target state b || rest) bounds

def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1

theorem boundCloses_sound {mask goal : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    boundCloses goal state bound = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hlow sub nd hk hlive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundCloses at hc
  simp only [forceW_eq, forceWs_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hgeq, hgnz⟩, scan⟩ := hc
  have hgnz' : bgoal ≠ 0 := ne_of_beq_false hgnz
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, Nat.blt_eq] at scan
  obtain ⟨hlen, hsrc⟩ := scan
  set replay := replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock
  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := by
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp hsrc w (List.mem_toFinset.mp hw))
  obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (replay ++ stock) hsup
  rw [← flatCount_card cut nd] at hylen
  have hboth := builds_append (replayRec_builds cut _ hist.reverse stock) hybd
  have hfinal : Avail ((replay ++ ys) ++ stock) bgoal := by
    rw [← hgeq]
    exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
  have heno := hlow (replay ++ ys) hboth hfinal
  simp only [List.length_append] at heno
  omega

theorem knownCloses_sound {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    knownCloses goal bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change (boundCloses goal state b || knownCloses goal bs state) = false
    rw [boundCloses_sound (hknown b List.mem_cons_self) (hsub b List.mem_cons_self) nd hk hlive]
    exact ih (fun x hx => hknown x (List.mem_cons_of_mem _ hx)) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l

theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]

theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l

theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2

theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits

theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])

def makeToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 4 + op) * 4 + keep

def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)

theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i

theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2

def dagLocal (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Nat.blt (fuel + 1) ws.length ||
    !(dagPart ws goal (mask ^^^ goal)) ||
    knownCloses goal bounds state

theorem dagLocal_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    dagLocal mask goal bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  dsimp only at nd hk hlive
  unfold dagLocal
  have hcard : ws.length ≤ fuel + 1 := by
    have := liveBin_card_le hlive
    rw [List.toFinset_card_of_nodup nd] at this; omega
  have h1 : Nat.blt (fuel + 1) ws.length = false := by
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have h2 : dagPart ws goal (mask ^^^ goal) = true := dagPart_live hgm hlive
  have h3 : knownCloses goal bounds (fuel, ws, hist) = false :=
    knownCloses_sound hknown hsub nd hk hlive
  simp [h1, h2, h3]

def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi

theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2
  by_cases h : i < m
  · exact h1 i hi1 h
  · exact h2 i (by omega) hi2

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Nat.blt dest count &&
      match states dest with
      | none => false
      | some saved => Nat.beq saved.1 state.1 && (saved.2.1 == state.2.1)

def dagCheckChildren (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := ws.length
  !(ws.contains goal) &&
    (Nat.beq fuel 0 ||
      (Nat.blt n 17 &&
        treeBlock 0 n (fun a =>
          let x := ws.getD a 0
          treeBlock (a + 1) n (fun b =>
            let y := ws.getD b 0
            treeBlock 0 4 (fun op =>
              forceW (binOp mask op x y) (fun z =>
                Nat.beq z 0 || ws.contains z ||
                  treeBlock 0 4 (fun keep =>
                    let keepA := Nat.beq (keep &&& 1) 1
                    let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
                    let newLen := n - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)
                    Nat.blt fuel newLen ||
                      forceWs (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))) (fun ws' =>
                        let ch := (fuel - 1, ws', (z, x, y) :: hist)
                        dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch))))))))

def dagCheckNode (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st

def dagCheckRoots (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) (fun token =>
    forceWs (subsetWords stock token) (fun ws =>
      let st := (fuel, ws, [])
      dagLocal mask goal bounds st || ref token st))

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega

theorem dagAllNodes {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm hknown hsub hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · unfold dagRef at href
            split at href
            · contradiction
            · rename_i dest _
              simp only [Bool.and_eq_true, Nat.blt_eq] at href
              obtain ⟨hdest, hst⟩ := href
              cases htr2 : dagTrace mask stock fuel forest dest with
              | none => rw [htr2] at hst; contradiction
              | some saved =>
                rw [htr2] at hst
                simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
                obtain ⟨hfEq, hwEq⟩ := hst
                have hbelow : rem - 1 < cap := by omega
                exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive')

theorem lowerDag {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · unfold dagRef at href
    split at href
    · contradiction
    · rename_i dest _
      simp only [Bool.and_eq_true, Nat.blt_eq] at href
      obtain ⟨hdest, hst⟩ := href
      cases htr : dagTrace mask stock fuel forest dest with
      | none => rw [htr] at hst; contradiction
      | some saved =>
        rw [htr] at hst
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
        obtain ⟨hfEq, hwEq⟩ := hst
        exact dagAllNodes hgm hknown hsub snd hnodes fuel dest saved hdest htr hfEq k (by omega) (hwEq ▸ hlive')

def unpack (data width idx : Nat) : Nat :=
  (data >>> (idx * width)) &&& ((1 <<< width) - 1)

def unpackForest (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := pBits + tBits
  let code := unpack data w i
  (code >>> tBits, code &&& ((1 <<< tBits) - 1))

def unpackLinks (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpack index idxW parent
    let sz := entry &&& ((1 <<< sizeBits) - 1)
    let off := entry >>> sizeBits
    let w := tokBits + destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        if Nat.blt lo hi then
          let mid := (lo + hi) / 2
          let code := unpack data w mid
          let key := code &&& ((1 <<< tokBits) - 1)
          if Nat.beq tok key then some (code >>> tokBits)
          else if Nat.blt tok key then next lo mid else next (mid + 1) hi
        else none) steps) off (off + sz)

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem fullMask_eq : fullMask = 2 ^ 64 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 64) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 64) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]

def rawVars : List Nat :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def rootStock : List Nat :=
  [0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f,
   0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)

theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 64) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  have hx : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      [b0, b1, b2, b3, b4, b5] =
      rawVars.map (evalBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))) := by
    decide +kernel
  have hsum : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    simp [Fin.sum_univ_six]
  rw [hsum, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact hx (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem sum_bits_6 (n : Nat) (hn : n < 64) :
    (∑ i : Fin 6, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 2 else 0) +
    (if n.testBit 2 then 4 else 0) + (if n.testBit 3 then 8 else 0) +
    (if n.testBit 4 then 16 else 0) + (if n.testBit 5 then 32 else 0) = n
  revert n; decide +kernel

theorem table2_from_lowerBin (target m : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) (m - 1))
    (wg : List Gate) (wout : Nat) (hsz : wg.length = m)
    (hmono : Monotone2 ⟨wg, wout⟩)
    (heval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, wout⟩ (List.ofFn x) =
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) :
    ∀ s : Nat, HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  intro s ⟨C, hfan, hsize, hC⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hgm, hgop⟩ := hasNot
    have hshort : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
    have hleg : ∀ g ∈ C.gates, legal g := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hfan g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      exact ⟨hop, hlen⟩
    obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
    set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
    have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 64
      · have hfm := fullMask_bit hk
        simp only [Nat.testBit_and, hfm, Bool.and_true]
        let x : Fin 6 → Bool := fun i => k.testBit i.val
        have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_6 k hk
        have h1 := hC x
        dsimp only at h1
        rw [hxidx, rawVars_ofFn x, hxidx] at h1
        change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
        rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
        exact h1
      · have hfm0 : fullMask.testBit k = false := by
          rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [Nat.testBit_and, hfm0]
    have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
      rw [← canon_land fullMask target, ← hout_eq, canon_land]
      by_cases hi : C.output < finalW.length
      · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hge := hlow vs hvbd hout_avail
    have hcsz : C.size = C.gates.length := rfl
    have hwsz : (⟨wg, wout⟩ : Circuit).size = m := hsz
    exact ⟨⟨wg, wout⟩, hmono, by omega, heval⟩
  · refine ⟨C, ?_, hsize, hC⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec false (allN p ws) (p w) = (p w && ws.all p)
    rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l

theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat :=
  List.rec r (fun w _ ih => w :: ih) l

theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc

theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i

theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1

theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)

theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl

def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)

theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_eq (cut : Nat) (ws : List Nat) : flatCountF cut ws = flatCount cut ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut))
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) =
      bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws)
    rw [ih]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb, Nat.beq_refl]; rfl
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb, Nat.beq_refl]; cases Nat.beq (Nat.land w cut) 0 <;> rfl
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2, beq_false_ne hne]; rfl

def availBF (bank : List Nat) (w : Nat) : Bool :=
  Bool.rec (memN w bank) true (Nat.beq w 0)

theorem availBF_eq (bank : List Nat) (w : Nat) : availBF bank w = availB bank w := by
  unfold availBF availB; rw [memN_eq]; cases Nat.beq w 0 <;> rfl

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec
        (Bool.rec
          (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
          true (Nat.beq vc (binOpF cut 1 ac bc)))
        true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_eq (cut : Nat) (bank : List Nat) (vc ac bc : Nat) :
    recipeGateBinF cut bank vc ac bc = recipeGateBin cut bank vc ac bc := by
  unfold recipeGateBinF recipeGateBin
  simp only [availBF_eq, binOpF_eq]
  cases availB bank ac <;> cases availB bank bc <;>
    cases Nat.beq vc (binOp cut 0 ac bc) <;> cases Nat.beq vc (binOp cut 1 ac bc) <;>
    cases Nat.beq vc (binOp cut 2 ac bc) <;> cases Nat.beq vc (binOp cut 3 ac bc) <;> rfl

def addUniqF (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (w :: l) l (memN w l)

theorem addUniqF_eq (w : Nat) (l : List Nat) : addUniqF w l = addUniq w l := by
  unfold addUniqF addUniq; rw [memN_eq]; cases l.contains w <;> rfl

def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canonF cut w
    Bool.rec (addUniqF v acc) acc (availBF stock v)) ws

theorem recipeStartF_eq (cut : Nat) (stock ws : List Nat) : recipeStartF cut stock ws = recipeStart cut stock ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (addUniqF (canonF cut w) (recipeStartF cut stock ws)) (recipeStartF cut stock ws) (availBF stock (canonF cut w)) =
      (if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    rw [ih, canonF_eq, availBF_eq, addUniqF_eq]; cases availB stock (canon cut w) <;> rfl

def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a
         let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed

theorem recipeCloseF_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseF cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : recipeCloseF cut stock ((w, a, b) :: hist) needed =
        Bool.rec (recipeCloseF cut stock hist needed)
          (let va := canonF cut a; let vb := canonF cut b
           let acc1 := Bool.rec (addUniqF va needed) needed (availBF stock va)
           let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
           recipeCloseF cut stock hist acc2)
          (memN (canonF cut w) needed) := rfl
    have hR : recipeClose cut stock ((w, a, b) :: hist) needed =
        (if needed.contains (canon cut w) then
          let va := canon cut a; let vb := canon cut b
          let acc1 := if availB stock va then needed else addUniq va needed
          let acc2 := if availB stock vb then acc1 else addUniq vb acc1
          recipeClose cut stock hist acc2
        else recipeClose cut stock hist needed) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, addUniqF_eq]
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only; rw [ih]
      cases availB stock (canon cut a) <;> cases availB stock (canon cut b) <;> rfl

def replayRecF (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canonF cut w
      Bool.rec (next bank)
        (Bool.rec
          (Bool.rec (next bank) (v :: next (v :: bank))
            (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
          (next bank) (availBF bank v))
        (memN v needed)) hist bank

theorem replayRecF_eq (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    replayRecF cut needed hist bank = replayRec cut needed hist bank := by
  induction hist generalizing bank with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : replayRecF cut needed ((w, a, b) :: hist) bank =
        let v := canonF cut w
        Bool.rec (replayRecF cut needed hist bank)
          (Bool.rec
            (Bool.rec (replayRecF cut needed hist bank) (v :: replayRecF cut needed hist (v :: bank))
              (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
            (replayRecF cut needed hist bank) (availBF bank v))
          (memN v needed) := rfl
    have hR : replayRec cut needed ((w, a, b) :: hist) bank =
        (let v := canon cut w
         if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
           v :: replayRec cut needed hist (v :: bank)
         else replayRec cut needed hist bank) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, recipeGateBinF_eq]
    rw [ih bank, ih (canon cut w :: bank)]
    cases needed.contains (canon cut w) <;> cases availB bank (canon cut w) <;>
      cases recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) <;> rfl

def boundClosesF (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, _) := bound
  let (fuel, ws, hist) := state
  forceW (Nat.sub fuel (flatCountF cut ws)) (fun rem =>
    Bool.rec false
      (forceWs (recipeStartF cut stock ws) (fun start =>
        Bool.rec false
          (forceWs (recipeCloseF cut stock hist start) (fun needed =>
            Bool.rec false
              (forceWs (replayRecF cut needed (revAccN hist []) stock) (fun replay =>
                Bool.rec false
                  (allN (fun w => availBF (appN replay stock) (canonF cut w)) ws)
                  (Nat.blt (Nat.add (lenN replay) rem) lower)))
              (Nat.blt (Nat.add (lenN needed) rem) lower)))
          (Nat.blt (Nat.add (lenN start) rem) lower)))
      (Nat.blt rem lower))

theorem boundClosesF_eq {target : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hg : canon bound.1 target = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0) :
    boundClosesF state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hg hnz
  unfold boundClosesF boundCloses
  simp only [forceW_eq, forceWs_eq, flatCountF_eq, recipeStartF_eq, recipeCloseF_eq,
    replayRecF_eq, revAccN_eq, List.append_nil, lenN_eq, allN_eq, appN_eq, availBF_eq, canonF_eq,
    hg, Nat.beq_refl, beq_false_ne hnz, Bool.not_false, Bool.and_true, Bool.true_and]
  cases Nat.blt (fuel - flatCount cut ws) lower
  · rfl
  · cases Nat.blt ((recipeStart cut stock ws).length + (fuel - flatCount cut ws)) lower
    · rfl
    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower
      · rfl
      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl

def knownClosesF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundClosesF state b)) bounds

theorem knownClosesF_eq {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownClosesF bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change Bool.rec (knownClosesF bs state) true (boundClosesF state b) =
      (boundCloses target state b || knownCloses target bs state)
    have h0 := hgoals b List.mem_cons_self
    rw [boundClosesF_eq h0.1 h0.2, ih (fun x hx => hgoals x (List.mem_cons_of_mem _ hx))]
    cases boundCloses target state b <;> rfl

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl

def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl

def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl

theorem knownCloses_of_mem {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)} {b : Nat × List Nat × Nat × Nat}
    (hmem : b ∈ bounds) (hb : boundCloses target state b = true) :
    knownCloses target bounds state = true := by
  induction bounds with
  | nil => cases hmem
  | cons x xs ih =>
    change (boundCloses target state x || knownCloses target xs state) = true
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [hb]; rfl
    · rw [ih htl]; cases boundCloses target state x <;> rfl

theorem treeBlock_mono {lo hi : Nat} {f g : Nat → Bool}
    (hf : treeBlock lo hi f = true)
    (himp : ∀ i, lo ≤ i → i < hi → f i = true → g i = true) :
    treeBlock lo hi g = true := by
  unfold treeBlock at hf ⊢
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      (∀ i, a ≤ i → i < b → f i = true → g i = true) →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then g x else next x m && next m y
          else true) steps) a b = true from
    this (hi - lo + 1) lo hi hf himp
  intro steps
  induction steps with
  | zero => intro a b _ _; rfl
  | succ s ih =>
    intro a b h hfg
    dsimp only at h ⊢
    cases hlt : Nat.blt a b
    · rfl
    · simp only [hlt, ite_true] at h ⊢
      have hab : a < b := Nat.blt_eq.mp hlt
      cases heq : Nat.beq a ((a + b) / 2)
      · simp only [heq, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
        exact ⟨ih a ((a + b) / 2) h.1 (fun i h1 h2 => hfg i h1 (by omega)),
               ih ((a + b) / 2) b h.2 (fun i h1 h2 => hfg i (by omega) h2)⟩
      · simp only [heq, ite_true] at h ⊢
        exact hfg a (Nat.le_refl a) hab h

def nthBound (bounds : List (Nat × List Nat × Nat × Nat)) (i : Nat) :
    Option (Nat × List Nat × Nat × Nat) :=
  (List.rec (motive := fun _ => Nat → Option (Nat × List Nat × Nat × Nat))
    (fun _ => none)
    (fun b _ ih k => Nat.rec (some b) (fun m _ => ih m) k) bounds) i

theorem nthBound_mem {bounds : List (Nat × List Nat × Nat × Nat)} {i : Nat} {b : Nat × List Nat × Nat × Nat}
    (h : nthBound bounds i = some b) : b ∈ bounds := by
  induction bounds generalizing i with
  | nil => simp [nthBound] at h
  | cons x xs ih =>
    cases i with
    | zero => cases h; exact List.mem_cons_self
    | succ m => exact List.mem_cons_of_mem _ (ih h)

def knownClosesTopF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match bounds with
  | [] => false
  | b0 :: rest =>
    Bool.rec
      (match rest with
       | [] => false
       | b1 :: rest1 =>
         Bool.rec
           (match rest1 with
            | [] => false
            | b2 :: _ => boundClosesF state b2)
           true (boundClosesF state b1))
      true (boundClosesF state b0)

theorem knownClosesTopF_imp {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : knownClosesTopF bounds state = true) :
    knownCloses target bounds state = true := by
  cases bounds with
  | nil => exact Bool.noConfusion h
  | cons b0 rest =>
    unfold knownClosesTopF at h; dsimp only at h
    have h0 := hgoals b0 List.mem_cons_self
    cases hb0 : boundClosesF state b0
    · rw [hb0] at h; dsimp only at h
      cases rest with
      | nil => exact Bool.noConfusion h
      | cons b1 rest1 =>
        dsimp only at h
        have h1 := hgoals b1 (List.mem_cons_of_mem _ List.mem_cons_self)
        cases hb1 : boundClosesF state b1
        · rw [hb1] at h; dsimp only at h
          cases rest1 with
          | nil => exact Bool.noConfusion h
          | cons b2 rest2 =>
            dsimp only at h
            have h2 := hgoals b2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            rw [boundClosesF_eq h2.1 h2.2] at h
            exact knownCloses_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) h
        · rw [boundClosesF_eq h1.1 h1.2] at hb1
          exact knownCloses_of_mem (List.mem_cons_of_mem _ List.mem_cons_self) hb1
    · rw [boundClosesF_eq h0.1 h0.2] at hb0
      exact knownCloses_of_mem List.mem_cons_self hb0

def edgeAxis (mask goal stride lm : Nat) : Nat :=
  let neg := Nat.xor mask goal
  Nat.land (Nat.lor (Nat.land (Nat.shiftRight goal stride) neg)
    (Nat.land goal (Nat.shiftRight neg stride))) lm

def edgePack (mask goal : Nat) : Nat :=
  Nat.lor (edgeAxis mask goal 1 0x5555555555555555)
    (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 2 0x3333333333333333) 64)
      (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f) 128)
        (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 8 0x00ff00ff00ff00ff) 192)
          (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 16 0x0000ffff0000ffff) 256)
            (Nat.shiftLeft (edgeAxis mask goal 32 0x00000000ffffffff) 320)))))

def sepAxis (stride lm w : Nat) : Nat :=
  Nat.land (Nat.xor (Nat.shiftRight w stride) w) lm

def sepPack (w : Nat) : Nat :=
  Nat.lor (sepAxis 1 0x5555555555555555 w)
    (Nat.lor (Nat.shiftLeft (sepAxis 2 0x3333333333333333 w) 64)
      (Nat.lor (Nat.shiftLeft (sepAxis 4 0x0f0f0f0f0f0f0f0f w) 128)
        (Nat.lor (Nat.shiftLeft (sepAxis 8 0x00ff00ff00ff00ff w) 192)
          (Nat.lor (Nat.shiftLeft (sepAxis 16 0x0000ffff0000ffff w) 256)
            (Nat.shiftLeft (sepAxis 32 0x00000000ffffffff w) 320)))))

def orSep (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ ih => Nat.lor (sepPack w) ih) ws

theorem edgeAxis_live {mask goal stride lm k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset)
    {n : Nat} (he : (edgeAxis mask goal stride lm).testBit n = true) :
    ∃ w ∈ ws, (sepAxis stride lm w).testBit n = true := by
  unfold edgeAxis at he
  change (((goal >>> stride &&& (mask ^^^ goal)) ||| (goal &&& ((mask ^^^ goal) >>> stride))) &&& lm).testBit n = true at he
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true] at he
  obtain ⟨hcases, hlm⟩ := he
  have hpm : ∀ j, goal.testBit j = true → mask.testBit j = true := fun j hg => by
    have e := congrArg (fun x => x.testBit j) hgm
    simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
  have hnm : ∀ j, (mask ^^^ goal).testBit j = true → mask.testBit j = true ∧ goal.testBit j = false := fun j hn => by
    rw [Nat.testBit_xor] at hn
    cases hm : mask.testBit j <;> cases hg : goal.testBit j <;> simp_all
  have hsep : ∃ w ∈ ws, w.testBit (stride + n) ≠ w.testBit n := by
    by_contra! hall
    rcases hcases with ⟨hg1, hn0⟩ | ⟨hg0, hn1⟩
    · have h1 := hpm (stride + n) hg1
      have h0 := hnm n hn0
      have eq := liveBin_agrees h1 h0.1 hlive (fun w hw => hall w (List.mem_toFinset.mp hw))
      rw [hg1, h0.2] at eq; exact Bool.noConfusion eq
    · have h0 := hpm n hg0
      have h1 := hnm (stride + n) hn1
      have eq := liveBin_agrees h0 h1.1 hlive (fun w hw => (hall w (List.mem_toFinset.mp hw)).symm)
      rw [hg0, h1.2] at eq; exact Bool.noConfusion eq
  obtain ⟨w, hw, hne⟩ := hsep
  refine ⟨w, hw, ?_⟩
  unfold sepAxis
  change (((w >>> stride) ^^^ w) &&& lm).testBit n = true
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hlm, Bool.and_true]
  cases hb1 : w.testBit (stride + n) <;> cases hb2 : w.testBit n <;> simp_all

theorem orSep_testBit {ws : List Nat} {w j : Nat}
    (hw : w ∈ ws) (hb : (sepPack w).testBit j = true) : (orSep ws).testBit j = true := by
  induction ws with
  | nil => cases hw
  | cons x xs ih =>
    change (sepPack x ||| orSep xs).testBit j = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | htl
    · exact Or.inl hb
    · exact Or.inr (ih htl)

theorem sepPack_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    Nat.beq (Nat.land (edgePack mask goal) (orSep ws)) (edgePack mask goal) = true := by
  apply Nat.beq_eq.mpr
  apply Nat.eq_of_testBit_eq; intro j
  change ((edgePack mask goal) &&& (orSep ws)).testBit j = (edgePack mask goal).testBit j
  rw [Nat.testBit_and]
  cases he : (edgePack mask goal).testBit j
  · rfl
  · simp only [Bool.true_and]
    have hlane (stride lm shift : Nat)
        (hl : (edgeAxis mask goal stride lm <<< shift).testBit j = true)
        (hs : ∀ w, (sepAxis stride lm w <<< shift).testBit j = true → (sepPack w).testBit j = true) :
        (orSep ws).testBit j = true := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive hl.2
      apply orSep_testBit hw
      apply hs w
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hl.1, hsw⟩
    unfold edgePack at he
    change (edgeAxis mask goal 1 0x5555555555555555 |||
      ((edgeAxis mask goal 2 0x3333333333333333 <<< 64) |||
        ((edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f <<< 128) |||
          ((edgeAxis mask goal 8 0x00ff00ff00ff00ff <<< 192) |||
            ((edgeAxis mask goal 16 0x0000ffff0000ffff <<< 256) |||
              (edgeAxis mask goal 32 0x00000000ffffffff <<< 320)))))).testBit j = true at he
    simp only [Nat.testBit_or, Bool.or_eq_true] at he
    rcases he with h0 | h1 | h2 | h3 | h4 | h5
    · obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive h0
      exact orSep_testBit hw (by
        unfold sepPack
        change (sepAxis 1 0x5555555555555555 w ||| _).testBit j = true
        simp [Nat.testBit_or, hsw])
    · exact hlane 2 0x3333333333333333 64 h1 (fun w hw => by
        unfold sepPack
        change (_ ||| ((sepAxis 2 0x3333333333333333 w <<< 64) ||| _)).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 4 0x0f0f0f0f0f0f0f0f 128 h2 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| ((sepAxis 4 0x0f0f0f0f0f0f0f0f w <<< 128) ||| _))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 8 0x00ff00ff00ff00ff 192 h3 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| ((sepAxis 8 0x00ff00ff00ff00ff w <<< 192) ||| _)))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 16 0x0000ffff0000ffff 256 h4 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| ((sepAxis 16 0x0000ffff0000ffff w <<< 256) ||| _))))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 32 0x00000000ffffffff 320 h5 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| (_ ||| (sepAxis 32 0x00000000ffffffff w <<< 320)))))).testBit j = true
        simp [Nat.testBit_or, hw])

def mapSep (ws : List Nat) : List (Nat × Nat) :=
  List.rec [] (fun w _ ih => (w, sepPack w) :: ih) ws

def forceSepPairs : List Nat → (List (Nat × Nat) → Bool) → Bool
  | [], k => k []
  | w :: ws, k => forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest)))

theorem forceSepPairs_eq (ws : List Nat) (k : List (Nat × Nat) → Bool) :
    forceSepPairs ws k = k (mapSep ws) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest))) = _
    rw [forceW_eq, ih]; rfl

def orSepAll (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Nat.lor p.2 ih) ps

def orSepSkip (x : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 x)) ps

def orSepSkip2 (x y : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 y)) ih (Nat.beq p.1 x)) ps

theorem orSepAll_mapSep (ws : List Nat) : orSepAll (mapSep ws) = orSep ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => change Nat.lor (sepPack w) (orSepAll (mapSep ws)) = Nat.lor (sepPack w) (orSep ws); rw [ih]

theorem orSepSkip_mapSep (x : Nat) (ws : List Nat) :
    orSepSkip x (mapSep ws) = orSep (dropVal true x ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Nat.lor (sepPack w) (orSepSkip x (mapSep ws))) (orSepSkip x (mapSep ws)) (Nat.beq w x) =
      orSep (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws))
    rw [ih]
    cases Nat.beq w x <;> rfl

theorem dropVal_comm (x y : Nat) (l : List Nat) :
    dropVal true y (dropVal true x l) = dropVal true x (dropVal true y l) := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    change dropVal true y (bsel (Nat.beq u x) (dropVal true x us) (u :: dropVal true x us)) =
      dropVal true x (bsel (Nat.beq u y) (dropVal true y us) (u :: dropVal true y us))
    cases hux : Nat.beq u x <;> cases huy : Nat.beq u y
    · simp only [bsel_false]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) =
        bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [huy, hux, bsel_false, bsel_false, ih]
    · simp only [bsel_false, bsel_true]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) = _
      rw [huy, bsel_true, ih]
    · simp only [bsel_true, bsel_false]
      change _ = bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [hux, bsel_true, ih]
    · simp only [bsel_true]; exact ih

theorem orSepSkip2_mapSep (x y : Nat) (ws : List Nat) :
    orSepSkip2 x y (mapSep ws) = orSep (dropVal true y (dropVal true x ws)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (Nat.lor (sepPack w) (orSepSkip2 x y (mapSep ws))) (orSepSkip2 x y (mapSep ws)) (Nat.beq w y))
      (orSepSkip2 x y (mapSep ws)) (Nat.beq w x) =
      orSep (dropVal true y (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws)))
    rw [ih]
    cases hx : Nat.beq w x
    · rw [bsel_false]
      change Bool.rec (Nat.lor (sepPack w) (orSep (dropVal true y (dropVal true x ws))))
        (orSep (dropVal true y (dropVal true x ws))) (Nat.beq w y) =
        orSep (bsel (Nat.beq w y) (dropVal true y (dropVal true x ws)) (w :: dropVal true y (dropVal true x ws)))
      cases Nat.beq w y <;> rfl
    · rw [bsel_true]

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h

def forceWC (w : Nat) (k : Nat → Bool × List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  match w with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceWC_eq (w : Nat) (k : Nat → Bool × List (Nat × Nat)) : forceWC w k = k w := by
  cases w <;> rfl

def closeFallbackV4 (mask goal ep : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (st : Nat × List Nat × List (Nat × Nat × Nat)) (sp : Nat) : Bool :=
  Bool.rec true
    (Bool.rec true false (dagPartF st.2.1 goal (Nat.xor mask goal)))
    (Nat.beq (Nat.land ep sp) ep)

theorem closeFallbackV4_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (nd : st.2.1.Nodup) {k : Nat} (hk : k ≤ st.1)
    (hlive : LiveBin mask goal k st.2.1.toFinset) :
    closeFallbackV4 mask goal (edgePack mask goal) bounds st (orSep st.2.1) = false := by
  unfold closeFallbackV4
  have hsp : Nat.beq (Nat.land (edgePack mask goal) (orSep st.2.1)) (edgePack mask goal) = true :=
    sepPack_live hgm hlive
  have hdp : dagPartF st.2.1 goal (Nat.xor mask goal) = true := by
    have heq : dagPartF st.2.1 goal (Nat.xor mask goal) = dagPart st.2.1 goal (mask ^^^ goal) :=
      dagPartF_eq st.2.1 goal (mask ^^^ goal)
    rw [heq]; exact dagPart_live hgm hlive
  rw [hsp, hdp]

def stepLeafV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel1 z spZ baseSp : Nat) (rest : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tok : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  match cur with
  | (t, code) :: tl =>
    Bool.rec
      (closeFallbackV4 mask goal ep bounds (fuel1, z :: rest, hist1) (Nat.lor spZ baseSp), cur)
      (Bool.rec
        (match nthBound bounds (Nat.shiftRight code 1) with
         | none => (false, tl)
         | some b => (boundClosesF (fuel1, z :: rest, hist1) b, tl))
        (let dest := Nat.shiftRight code 1
         let ok := Bool.rec false
           (match states dest with
            | none => false
            | some saved => Bool.rec false (eqListN saved.2.1 (insertSortedF z rest)) (Nat.beq saved.1 fuel1))
           (Nat.blt dest count)
         (ok, tl))
        (Nat.beq (Nat.land code 1) 0))
      (Nat.beq tok t)
  | [] =>
    (closeFallbackV4 mask goal ep bounds (fuel1, z :: rest, hist1) (Nat.lor spZ baseSp), [])

theorem stepLeafV4_ref {mask goal count fuel1 z tok : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {rest : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (nd : (z :: rest).Nodup) {k : Nat} (hk : k ≤ fuel1)
    (hlive : LiveBin mask goal k (z :: rest).toFinset)
    (h : (stepLeafV4 mask goal (edgePack mask goal) count bounds states fuel1 z (sepPack z) (orSep rest) rest hist1 tok cur).1 = true) :
    ∃ dest < count, ∃ saved, states dest = some saved ∧ saved.1 = fuel1 ∧ saved.2.1 = insertSorted z rest := by
  have hfb : closeFallbackV4 mask goal (edgePack mask goal) bounds (fuel1, z :: rest, hist1) (Nat.lor (sepPack z) (orSep rest)) = false :=
    closeFallbackV4_open (st := (fuel1, z :: rest, hist1)) hgm hknown hsub hgoals nd hk hlive
  unfold stepLeafV4 at h
  cases cur with
  | nil => dsimp only at h; rw [hfb] at h; exact Bool.noConfusion h
  | cons hd tl =>
    obtain ⟨t, code⟩ := hd
    dsimp only at h
    cases ht : Nat.beq tok t
    · rw [ht] at h; dsimp only at h; rw [hfb] at h; exact Bool.noConfusion h
    · rw [ht] at h; dsimp only at h
      cases hev : Nat.beq (Nat.land code 1) 0
      · rw [hev] at h; dsimp only at h
        cases hb : nthBound bounds (Nat.shiftRight code 1) with
        | none => rw [hb] at h; exact Bool.noConfusion h
        | some b =>
          rw [hb] at h; dsimp only at h
          have hmem := nthBound_mem hb
          have hg := hgoals b hmem
          rw [boundClosesF_eq hg.1 hg.2] at h
          have h0 := boundCloses_sound (state := (fuel1, z :: rest, hist1)) (hknown b hmem) (hsub b hmem) nd hk hlive
          rw [h0] at h; exact Bool.noConfusion h
      · rw [hev] at h; dsimp only at h
        cases hlt : Nat.blt (Nat.shiftRight code 1) count
        · rw [hlt] at h; exact Bool.noConfusion h
        · rw [hlt] at h; dsimp only at h
          cases hst : states (Nat.shiftRight code 1) with
          | none => rw [hst] at h; exact Bool.noConfusion h
          | some saved =>
            rw [hst] at h; dsimp only at h
            cases hf : Nat.beq saved.1 fuel1
            · rw [hf] at h; exact Bool.noConfusion h
            · rw [hf] at h; dsimp only at h
              rw [eqListN_eq, insertSortedF_eq, beq_iff_eq] at h
              exact ⟨Nat.shiftRight code 1, Nat.blt_eq.mp hlt, saved, hst, Nat.beq_eq.mp hf, h⟩

def checkKeepsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n z spZ spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tokBase : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  let (ok0, c1) : Bool × List (Nat × Nat) := Bool.rec
    (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur)
    (true, cur) (Nat.blt fuel (Nat.sub n 1))
  Bool.rec (false, c1)
    (let (ok1, c2) : Bool × List (Nat × Nat) := Bool.rec
       (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1)
       (true, c1) (Nat.blt fuel n)
     Bool.rec (false, c2)
       (let (ok2, c3) : Bool × List (Nat × Nat) := Bool.rec
          (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2)
          (true, c2) (Nat.blt fuel n)
        Bool.rec (false, c3)
          (Bool.rec
            (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spAll ws0 hist1 (Nat.add tokBase 3) c3)
            (true, c3) (Nat.blt fuel (Nat.add n 1)))
          ok2)
       ok1)
    ok0

theorem checkKeepsV4_at {mask goal ep count fuel fuel1 n z spZ spAll spNoA spNoB spNoAB tokBase : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (h : (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
      ws0 wsNoA wsNoB wsNoAB hist1 tokBase cur).1 = true)
    (keepA keepB : Bool) :
    match keepA, keepB with
    | false, false => Nat.blt fuel (n - 1) = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase c).1 = true
    | true, false => Nat.blt fuel n = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (tokBase + 1) c).1 = true
    | false, true => Nat.blt fuel n = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (tokBase + 2) c).1 = true
    | true, true => Nat.blt fuel (n + 1) = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spAll ws0 hist1 (tokBase + 3) c).1 = true := by
  unfold checkKeepsV4 at h
  generalize hp0 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur)
    (true, cur) (Nat.blt fuel (Nat.sub n 1)) : Bool × List (Nat × Nat)) = p0 at h
  obtain ⟨ok0, c1⟩ := p0
  dsimp only at h
  cases ok0
  · exact Bool.noConfusion h
  · dsimp only at h
    generalize hp1 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1)
      (true, c1) (Nat.blt fuel n) : Bool × List (Nat × Nat)) = p1 at h
    obtain ⟨ok1, c2⟩ := p1
    dsimp only at h
    cases ok1
    · exact Bool.noConfusion h
    · dsimp only at h
      generalize hp2 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2)
        (true, c2) (Nat.blt fuel n) : Bool × List (Nat × Nat)) = p2 at h
      obtain ⟨ok2, c3⟩ := p2
      dsimp only at h
      cases ok2
      · exact Bool.noConfusion h
      · dsimp only at h
        cases keepA <;> cases keepB
        · cases hw : Nat.blt fuel (n - 1)
          · have hw' : Nat.blt fuel (Nat.sub n 1) = false := hw
            rw [hw'] at hp0; exact Or.inr ⟨cur, congrArg Prod.fst hp0⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp2; exact Or.inr ⟨c2, congrArg Prod.fst hp2⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp1; exact Or.inr ⟨c1, congrArg Prod.fst hp1⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel (n + 1)
          · have hw' : Nat.blt fuel (Nat.add n 1) = false := hw
            rw [hw'] at h; exact Or.inr ⟨c3, h⟩
          · exact Or.inl rfl

def checkOpV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x y rawZ op : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  forceWC (canonF mask rawZ) (fun z =>
    Bool.rec
      (Bool.rec
        (forceWC (sepPack z) (fun spZ =>
          checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
            ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) cur))
        (true, cur) (memN z ws0))
      (true, cur) (Nat.beq z 0))

def check4OpsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x nx y : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  let (o0, c1) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur
  Bool.rec (false, c1)
    (let (o1, c2) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1
     Bool.rec (false, c2)
       (let (o2, c3) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2
        Bool.rec (false, c3)
          (checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land nx y) 3 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c3) o2) o1) o0

theorem check4OpsV4_at {mask goal ep count fuel fuel1 n x y spAll spNoA spNoB spNoAB tokAB op : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (hop : op < 4)
    (h : (check4OpsV4 mask goal ep count bounds states fuel fuel1 n x (Nat.xor mask x) y
      spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur).1 = true) :
    let z := binOp mask op x y
    z = 0 ∨ ws0.contains z = true ∨
      ∃ c, (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z (sepPack z) spAll spNoA spNoB spNoAB
        ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) c).1 = true := by
  unfold check4OpsV4 at h
  generalize hp0 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur = p0 at h
  obtain ⟨o0, c1⟩ := p0; dsimp only at h
  cases o0
  · exact Bool.noConfusion h
  · dsimp only at h
    generalize hp1 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1 = p1 at h
    obtain ⟨o1, c2⟩ := p1; dsimp only at h
    cases o1
    · exact Bool.noConfusion h
    · dsimp only at h
      generalize hp2 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2 = p2 at h
      obtain ⟨o2, c3⟩ := p2; dsimp only at h
      cases o2
      · exact Bool.noConfusion h
      · dsimp only at h
        have extract (rawZ op' : Nat) (c0 : List (Nat × Nat))
            (hz : canon mask rawZ = binOp mask op' x y)
            (hok : (checkOpV4 mask goal ep count bounds states fuel fuel1 n x y rawZ op' spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c0).1 = true) :
            binOp mask op' x y = 0 ∨ ws0.contains (binOp mask op' x y) = true ∨
              ∃ c, (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n (binOp mask op' x y) (sepPack (binOp mask op' x y))
                spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB ((binOp mask op' x y, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op') 2) c).1 = true := by
          unfold checkOpV4 at hok
          rw [forceWC_eq, canonF_eq, hz] at hok
          cases h0 : Nat.beq (binOp mask op' x y) 0
          · rw [h0] at hok; dsimp only at hok
            cases hm : memN (binOp mask op' x y) ws0
            · rw [hm] at hok; dsimp only at hok
              rw [forceWC_eq] at hok
              exact Or.inr (Or.inr ⟨c0, hok⟩)
            · rw [memN_eq] at hm; exact Or.inr (Or.inl hm)
          · exact Or.inl (Nat.beq_eq.mp h0)
        rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3) with rfl | rfl | rfl | rfl
        · exact extract _ 0 cur rfl (congrArg Prod.fst hp0)
        · exact extract _ 1 c1 rfl (congrArg Prod.fst hp1)
        · exact extract _ 2 c2 rfl (congrArg Prod.fst hp2)
        · exact extract _ 3 c3 rfl h

def loopB_V4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n a x nx spAll spNoA : Nat) (ws0 wsNoA : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, b, cur =>
    let y := getDN ws0 b
    let wsNoB := dropValF true y ws0
    let wsNoAB := dropValF true y wsNoA
    forceWC (orSepSkip y ps) (fun spNoB =>
      forceWC (orSepSkip2 x y ps) (fun spNoAB =>
        let tokAB := Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2
        let (ok, cur1) := check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx y spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur
        Bool.rec (false, cur1) (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem (Nat.add b 1) cur1) ok))

theorem loopB_V4_at {mask goal ep count fuel fuel1 n a x nx spAll spNoA : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem b0 b : Nat} {cur : List (Nat × Nat)}
    (hb1 : b0 ≤ b) (hb2 : b < b0 + rem)
    (h : (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem b0 cur).1 = true) :
    let y := getDN ws0 b
    ∃ c, (check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx y spAll spNoA
      (orSepSkip y ps) (orSepSkip2 x y ps) ws0 wsNoA (dropValF true y ws0) (dropValF true y wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) c).1 = true := by
  induction rem generalizing b0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopB_V4 at h; dsimp only at h
    rw [forceWC_eq, forceWC_eq] at h
    cases hp : check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx (getDN ws0 b0) spAll spNoA
      (orSepSkip (getDN ws0 b0) ps) (orSepSkip2 x (getDN ws0 b0) ps) ws0 wsNoA
      (dropValF true (getDN ws0 b0) ws0) (dropValF true (getDN ws0 b0) wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b0) 2) cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : b = b0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change b0 + 1 ≤ b; omega) (by change b < (b0 + 1) + r; omega) h

def loopA_V4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n spAll : Nat) (ws0 : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, a, cur =>
    let x := getDN ws0 a
    let wsNoA := dropValF true x ws0
    forceWC (Nat.xor mask x) (fun nx =>
      forceWC (orSepSkip x ps) (fun spNoA =>
        let (ok, cur1) := loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) cur
        Bool.rec (false, cur1) (loopA_V4 mask goal ep count bounds states fuel fuel1 n spAll ws0 ps hist rem (Nat.add a 1) cur1) ok))

theorem loopA_V4_at {mask goal ep count fuel fuel1 n spAll : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem a0 a : Nat} {cur : List (Nat × Nat)}
    (ha1 : a0 ≤ a) (ha2 : a < a0 + rem)
    (h : (loopA_V4 mask goal ep count bounds states fuel fuel1 n spAll ws0 ps hist rem a0 cur).1 = true) :
    let x := getDN ws0 a
    ∃ c, (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x (Nat.xor mask x) spAll
      (orSepSkip x ps) ws0 (dropValF true x ws0) ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) c).1 = true := by
  induction rem generalizing a0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopA_V4 at h; dsimp only at h
    rw [forceWC_eq, forceWC_eq] at h
    cases hp : loopB_V4 mask goal ep count bounds states fuel fuel1 n a0 (getDN ws0 a0) (Nat.xor mask (getDN ws0 a0)) spAll
      (orSepSkip (getDN ws0 a0) ps) ws0 (dropValF true (getDN ws0 a0) ws0) ps hist (Nat.sub n (Nat.add a0 1)) (Nat.add a0 1) cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : a = a0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change a0 + 1 ≤ a; omega) (by change a < (a0 + 1) + r; omega) h

def dagCheckNodeV4 (mask goal ep : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (cursors : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, hist) =>
    forceWs ws (fun ws0 =>
      let n := lenN ws0
      Bool.rec
        (Bool.rec
          (Bool.rec false
            (forceSepPairs ws0 (fun ps =>
              forceW (orSepAll ps) (fun spAll =>
                (loopA_V4 mask goal ep count bounds states fuel (Nat.sub fuel 1) n spAll ws0 ps hist n 0 (cursors (Nat.add i 1))).1)))
            (Nat.blt n 17))
          true (Nat.beq fuel 0))
        false (memN goal ws0))

def stepRootV4 (mask goal ep count fuel : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (ws : List Nat) (tok : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  Bool.rec
    (match cur with
     | (t, code) :: tl =>
       Bool.rec
         (closeFallbackV4 mask goal ep bounds (fuel, ws, []) (orSep ws), cur)
         (Bool.rec
           (match nthBound bounds (Nat.shiftRight code 1) with
            | none => (false, tl)
            | some b => (boundClosesF (fuel, ws, []) b, tl))
           (let dest := Nat.shiftRight code 1
            let ok := Bool.rec false
              (match states dest with
               | none => false
               | some saved => Bool.rec false (eqListN saved.2.1 ws) (Nat.beq saved.1 fuel))
              (Nat.blt dest count)
            (ok, tl))
           (Nat.beq (Nat.land code 1) 0))
         (Nat.beq tok t)
     | [] =>
       (closeFallbackV4 mask goal ep bounds (fuel, ws, []) (orSep ws), []))
    (true, cur) (Nat.blt (Nat.add fuel 1) (lenN ws))

def loopRootsV4 (mask goal ep count fuel : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (stock : List Nat) : Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, tok, cur =>
    let ws := subsetWordsF stock tok
    let (ok, cur1) := stepRootV4 mask goal ep count fuel bounds states ws tok cur
    Bool.rec (false, cur1) (loopRootsV4 mask goal ep count fuel bounds states stock rem (Nat.add tok 1) cur1) ok

def dagCheckRootsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (rootCur : List (Nat × Nat)) (stock : List Nat) (fuel : Nat) : Bool :=
  (loopRootsV4 mask goal ep count fuel bounds states stock (Nat.shiftLeft 1 (lenN stock)) 0 rootCur).1

theorem loopRootsV4_at {mask goal ep count fuel : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {stock : List Nat} {rem t0 tok : Nat} {cur : List (Nat × Nat)}
    (ht1 : t0 ≤ tok) (ht2 : tok < t0 + rem)
    (h : (loopRootsV4 mask goal ep count fuel bounds states stock rem t0 cur).1 = true) :
    ∃ c, (stepRootV4 mask goal ep count fuel bounds states (subsetWordsF stock tok) tok c).1 = true := by
  induction rem generalizing t0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopRootsV4 at h; dsimp only at h
    cases hp : stepRootV4 mask goal ep count fuel bounds states (subsetWordsF stock t0) t0 cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : tok = t0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change t0 + 1 ≤ tok; omega) (by change tok < (t0 + 1) + r; omega) h

theorem dagAllNodesV4 {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV4 mask goal (edgePack mask goal) bounds count
      (dagTrace mask stock fuel forest) cursors i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNodeV4 at hchk
    rw [htr] at hchk; dsimp only at hchk
    rw [forceWs_eq, lenN_eq, memN_eq] at hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hchk; exact Bool.noConfusion hchk
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      cases hcg : ws.contains goal
      · rw [hcg] at hchk; dsimp only at hchk
        have hrem0 : Nat.beq rem 0 = false := beq_false_ne hrem_pos
        rw [hrem0] at hchk; dsimp only at hchk
        cases h17 : Nat.blt ws.length 17
        · rw [h17] at hchk; exact Bool.noConfusion hchk
        · rw [h17] at hchk; dsimp only at hchk
          rw [forceSepPairs_eq, forceW_eq] at hchk
          have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
          have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
          obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
          obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
          have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
          have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
              ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
                ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
                ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
                binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
                LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                  (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
            by_cases hlt : ia0 < ib0
            · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
                by simp only [hlt, ite_true]; exact hea0,
                by simp only [hlt, ite_true]; exact heb0,
                by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
            · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
              have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                  dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
                ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
              exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
                by simp only [hlt, ite_false]; exact heb0,
                by simp only [hlt, ite_false]; exact hea0,
                by rw [hea0, heb0, hopEq],
                by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
          obtain ⟨cA, hB⟩ := loopA_V4_at (a := a) (Nat.zero_le a) (by omega) hchk
          obtain ⟨cB, hO⟩ := loopB_V4_at (b := b) (by change a + 1 ≤ b; omega) (by change b < (a + 1) + (ws.length - (a + 1)); omega) hB
          simp only [getDN_eq, dropValF_eq, orSepAll_mapSep, orSepSkip_mapSep, orSepSkip2_mapSep] at hO
          set x := ws.getD a 0
          set y := ws.getD b 0
          set z := binOp mask op x y
          have hznz : z ≠ 0 := hzeq.symm ▸ hz0
          have hznm : ws.contains z = false := by
            cases h : ws.contains z
            · rfl
            · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
          rcases check4OpsV4_at hop_lt hO with hz' | hcm | ⟨cK, hK⟩
          · exact hznz hz'
          · rw [hznm] at hcm; exact Bool.noConfusion hcm
          · have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
            have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
            have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
            have hzNotW : z ∉ ws := fun hm => by
              have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
            have hdropComm : dropVal true y (dropVal true x ws) = dropVal true x (dropVal true y ws) :=
              dropVal_comm x y ws
            set rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
            have hnd_u : (z :: rest).Nodup :=
              List.nodup_cons.mpr ⟨fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1,
                dropVal_nodup (dropVal_nodup nd)⟩
            have hset_u : (z :: rest).toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
              ext w; simp only [rest, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, ← dropVal_toFinset]
            have hlive_u : LiveBin mask goal k' (z :: rest).toFinset := by rwa [hset_u]
            have hset_s : (insertSorted z rest).toFinset = (z :: rest).toFinset := by
              ext w; simp only [List.mem_toFinset, insertSorted_mem, List.mem_cons]
            have hlive_s : LiveBin mask goal k' (insertSorted z rest).toFinset := by rwa [hset_s]
            have hlen' : (insertSorted z rest).length =
                ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) :=
              list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
            have hcard' : (insertSorted z rest).length ≤ rem := by
              have hnd_s : (insertSorted z rest).Nodup :=
                insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
              have := liveBin_card_le hlive_s
              rw [List.toFinset_card_of_nodup hnd_s] at this; omega
            have h2len : 2 ≤ ws.length := by
              have hsub2 : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
                intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
                · exact List.mem_toFinset.mpr hxM
                · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hyM
              have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
              have hc := Finset.card_le_card hsub2
              rw [List.toFinset_card_of_nodup nd] at hc; omega
            have hka := checkKeepsV4_at hK keepA keepB
            have finish {tok' : Nat} {c' : List (Nat × Nat)}
                (hstep : (stepLeafV4 mask goal (edgePack mask goal) count bounds (dagTrace mask stock fuel forest)
                  (Nat.sub rem 1) z (sepPack z) (orSep rest) rest ((z, x, y) :: hist) tok' c').1 = true) : False := by
              obtain ⟨dest, hdest, saved, htr2, hfEq, hwEq⟩ :=
                stepLeafV4_ref hgm hknown hsub hgoals hnd_u (k := k') (by change k' ≤ rem - 1; omega) hlive_u hstep
              exact ih (rem - 1) (by omega) dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive_s)
            cases keepA <;> cases keepB
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false] at hlen'; omega
              · rw [hdropComm] at hst
                exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
              · exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
              · exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [ite_true] at hlen'; omega
              · exact finish hst
      · rw [hcg] at hchk; exact Bool.noConfusion hchk

theorem lowerDagV4 {mask goal ep fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hep : ep = edgePack mask goal)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsV4 mask goal ep count bounds
      (dagTraceF mask stock fuel forest) (cursors 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV4 mask goal ep bounds count
      (dagTraceF mask stock fuel forest) cursors i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  subst hep
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  unfold dagCheckRootsV4 at hroots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow] at hroots
  obtain ⟨c, hsr⟩ := loopRootsV4_at (tok := tok) (Nat.zero_le tok) (by omega) hroots
  rw [subsetWordsF_eq] at hsr
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  have hcard : (subsetWords stock tok).length ≤ fuel + 1 := by
    have := liveBin_card_le hlive'
    rw [List.toFinset_card_of_nodup hnd] at this; omega
  have hnw : Nat.blt (Nat.add fuel 1) (lenN (subsetWords stock tok)) = false := by
    rw [lenN_eq]
    cases h : Nat.blt (Nat.add fuel 1) (subsetWords stock tok).length
    · rfl
    · have hlt' : fuel + 1 < (subsetWords stock tok).length := Nat.blt_eq.mp h
      omega
  have hfb := closeFallbackV4_open (st := (fuel, subsetWords stock tok, [])) hgm hknown hsub hgoals hnd (k := k) (by omega) hlive'
  unfold stepRootV4 at hsr
  rw [hnw] at hsr; dsimp only at hsr
  cases c with
  | nil => dsimp only at hsr; rw [hfb] at hsr; exact Bool.noConfusion hsr
  | cons hd tl =>
    obtain ⟨t, code⟩ := hd
    dsimp only at hsr
    cases ht : Nat.beq tok t
    · rw [ht] at hsr; dsimp only at hsr; rw [hfb] at hsr; exact Bool.noConfusion hsr
    · rw [ht] at hsr; dsimp only at hsr
      cases hev : Nat.beq (Nat.land code 1) 0
      · rw [hev] at hsr; dsimp only at hsr
        cases hb : nthBound bounds (Nat.shiftRight code 1) with
        | none => rw [hb] at hsr; exact Bool.noConfusion hsr
        | some b =>
          rw [hb] at hsr; dsimp only at hsr
          have hmem := nthBound_mem hb
          have hg := hgoals b hmem
          rw [boundClosesF_eq hg.1 hg.2] at hsr
          have h0 := boundCloses_sound (state := (fuel, subsetWords stock tok, [])) (hknown b hmem) (hsub b hmem) hnd (k := k) (by omega) hlive'
          rw [h0] at hsr; exact Bool.noConfusion hsr
      · rw [hev] at hsr; dsimp only at hsr
        cases hltc : Nat.blt (Nat.shiftRight code 1) count
        · rw [hltc] at hsr; exact Bool.noConfusion hsr
        · rw [hltc] at hsr; dsimp only at hsr
          cases htr2 : dagTrace mask stock fuel forest (Nat.shiftRight code 1) with
          | none => rw [htr2] at hsr; exact Bool.noConfusion hsr
          | some saved =>
            rw [htr2] at hsr; dsimp only at hsr
            cases hf : Nat.beq saved.1 fuel
            · rw [hf] at hsr; exact Bool.noConfusion hsr
            · rw [hf] at hsr; dsimp only at hsr
              rw [eqListN_eq, beq_iff_eq] at hsr
              exact dagAllNodesV4 hgm hknown hsub hgoals snd hnodes fuel (Nat.shiftRight code 1) saved
                (Nat.blt_eq.mp hltc) htr2 (Nat.beq_eq.mp hf) k (by omega) (hsr ▸ hlive')

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackListAux (data off w wMask tokBits tokMask : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | k + 1, acc =>
    let code := Nat.land (Nat.shiftRight data (Nat.mul (Nat.add off k) w)) wMask
    unpackListAux data off w wMask tokBits tokMask k ((Nat.land code tokMask, Nat.shiftRight code tokBits) :: acc)

def unpackCursorV4 (index data idxW idxMask sizeBits sizeMask tokBits tokMask w wMask : Nat) :
    Nat → List (Nat × Nat) :=
  fun parent =>
    let entry := Nat.land (Nat.shiftRight index (Nat.mul parent idxW)) idxMask
    let sz := Nat.land entry sizeMask
    let off := Nat.shiftRight entry sizeBits
    unpackListAux data off w wMask tokBits tokMask sz []

def m_0 : Nat := 0xf000f0
def s_0 : List Nat := [0x500050, 0x300030, 0xf0]
def g_0 : Nat := 0x100070
def ep_0 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_0 : ep_0 = edgePack 0xf000f0 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
theorem gl_0 : ∀ b ∈ bds_0, canon b.1 g_0 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_0] at hb
def cur_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_0 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_0 : dagCheckRootsV4 m_0 g_0 ep_0 1 bds_0 (dagTraceF m_0 s_0 3 f_0) (cur_0 0) s_0 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_0 : treeBlockF 0 1 (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0) = true := by decide +kernel
theorem nc_0 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0) i = true := fun _ h1 h2 => treeBlockF_at nb_0 h1 h2
theorem lb_0 : LowerBin m_0 s_0 g_0 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_0 kn_0 sub_0 gl_0 rc_0 nc_0

def m_1 : Nat := 0xf000f000f000f0
def s_1 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_1 : Nat := 0x10003000100070
def ep_1 : Nat := 0x4000000020000000600000000000000000000000000000000000100030001000200010000000100040
theorem epk_1 : ep_1 = edgePack 0xf000f000f000f0 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_1 : KnownBin bds_1 := by
  intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_1 : ∀ b ∈ bds_1, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_1 : ∀ b ∈ bds_1, canon b.1 g_1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_1 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_1 : dagCheckRootsV4 m_1 g_1 ep_1 0 bds_1 (dagTraceF m_1 s_1 4 f_1) (cur_1 0) s_1 4 = true := by decide +kernel
theorem nc_1 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_1 g_1 ep_1 bds_1 0 (dagTraceF m_1 s_1 4 f_1) cur_1 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_1 : LowerBin m_1 s_1 g_1 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_1 kn_1 sub_1 gl_1 rc_1 nc_1

def m_2 : Nat := 0xff00ff00ff00ff0
def s_2 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_2 : Nat := 0x110053003100f70
def ep_2 : Nat := 0x2000a400000042000000c600000000000000000000000000000000001100030031000200110050000100040
theorem epk_2 : ep_2 = edgePack 0xff00ff00ff00ff0 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 5, g_1), (m_0, s_0, 4, g_0)]
theorem kn_2 : KnownBin bds_2 := by
  intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_0
theorem sub_2 : ∀ b ∈ bds_2, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_2_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xc00180030005e04bb037406a095204a40148029005200a10742028405080a10138167004e009b030e521c0430186010c021804281781a533c0540001 0xf82e007815003a07801c01c00041a00020500582b400195600049d00024d80540bc02805a01382b008c14804409c02104a010023006c10800307c01a03d000c1700060b400303c01901d000d1e00068d000326800183c00981e00020d001003801005c00782a00380f000106800401c00040a00064b800325a001925005091005817802a0b4014056009029004413801a09400c04600582100060f8001074000836000c19000609800304a00181e00500e802005000802800715a0030ab001453800628400093a00049b000649800324a00182e000c16800605800302a0008140e422f871516c37c8ae1b7453000daf86c4d6c0036ae1ab353000da7868cd2c00368e19f3430ce12f866c96c3324ae1982530cb127865492c32048e18f2430c711f80068ec00346e18d233000caf862c56c3082b40019570c00ab05f054c00329e17814e0ba8a5800651c2e628616a142000c9f80064ec2c02740019370ad09b00064cc00325e00192d00b89580084a800324e154126000c92854417c2700bc13305b09502d04a015c2240ac10705306d029036013c18e09c0c204b05582502a011c0f408c06f043025821011c0fc05e07c00183b00041d00060dc00106c02d03300c01900060bc00305c00182d00b80f802407800403bd0c34fe661a5f238d1f5da687abc24fd0d925e7e491f35a48796b23fc6a11de2b08defa44676b014fb068a5d5fc51e94e2873fc13f99f09dc00c4dddc2266d6d12f65d095b1c049d580246a8004f501825a6e011d10a08684403f3bc01d9c800dcc580665ab02f24c015900009c73204634b01f12a00d873005c00202600001f 15 32767 7 127 11 2047 25 33554431
def cc_2_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe82e02e00e00e00d04d00d00c82c02c00bc1bc0bc0b423212c11851411401011000c10c00c00c00c0003000000000000 0x34a1f8283a8e0053478971da54034a1d0286e0a00c24014d1883868090052962486335a03d5a234a03d1a1a5e8296a02567c949ea4e72929c2466c9080e3e348f40d396a4c4052d034a4052503485985a03158043a030e40436030c4042d640a80c29600a00426010940c2101050d14c035100c3c5c0b0041c56051584852071304c4a111203c 12 4095 6 63 10 1023 18 262143
def cc_2_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1a0f40680d01a02f2de0bc1782b2560ac158281d00a01402519f63c0704e01061843004104208000800000 0x2f05401112c83cb6172d054b21300434a20b2b05caa150e83c9a0729054a20f004249c152683401053705eda177605cd216b4056ce1573054c014af84eba136e03eb00f6b83c010e80436a80d40434360ca982ea00b6781e980765154925224138014d00c48341000434488d00c543a8d22828489200444840a00c24 11 2047 5 31 10 1023 18 262143
def cc_2_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x940480a4011c1491a4010868404201f08f807423809b04d804892400f0c7803c01e00c0c6001860c006003001800c0060000c000 0x7f0547e03c7c240a645ea545aa24569f4529e35a9b3569a34e7034d00a4d3924900a459924197239952319414d0194990145019418f1398e1318d05a890568504e0184d0d049018458804287041860408503e8303981032800317d02a7b026760547904c7403c5e04c760445904c7404400824008145d15c781547706c750647304c018447203c7102c7001c6b0545b03c560346b0546a03c008346505c5e04c5a03c550345202c4e01c6505c6404c6303c008346202c6101c 13 8191 6 63 11 2047 20 1048575
def cc_2_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0a29289887a787170707070463938383838312220202019180a08010000 0x9d3509c1500084c8402c0182400a4c9812896028934589245000a4c912400184c040400094c8b1288c3508a3400424c0084c8402c8204c 8 255 3 7 11 2047 20 1048575
def cc_2_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd43a0711e20c4180700600c0168ec0d80ac3582915209c538260a54480900c31802c2580b01601c830460006 0x100a5982cbd2a9640f2c40a5d0489d0896c0f0021a02040b3089640e2c41442044008480105304ad60156bf29d7c50af09d5d936b90bd7016adc2b5a852b408d34116c01f0043a0086c420cabc175702dad03d5807406ae55150a9280be17268243c040a709001972912800d50a30a11611275a250a3800c69404d2282a00c34 11 2047 5 31 10 1023 19 524287
def cc_2_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0ae0ae0a8375a7406866616606416406406406405865805615605605415405215201fa1c11821610e4045021020001 0x374111b807800814830ad41055a04275001367f82f3f8175fa09cfc04d7d8262d4129f408cf804579022180109de07ceb03d7281e0020e80106ce20350041a08c0c9c205cdf02d6f00f36c075b22a00194c018a0318160ba0a0b4044321a2190d21a447000a3400c9c2804d1a2070018340052200251001088d745a6b22b354d79a86b4d3356681a930cd38ba69acf249671208028f59a47200a351b118b30525962829413d00c9ca404d403262ca049648208060f59007201835058189e411108088008240040a194170d60a81d03c0041a318571342a8c503c6201630c0717402882034 12 4095 5 31 11 2047 21 2097151
def cc_2_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x85c21e6f0783c18cc06030172b84e245207b3c1e0f05528140a049240b05028098402002 0xd4f944ee3c9d44ed3ce434f95c644cec3ce334e02cdd1cf544f74af646f42af326e844f138e634f028ee5ced4cec4400b4dc1ce844ea4ae946e72ae626e44ce344243ce04400a4 9 511 3 7 7 127 16 65535
def cc_2_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8828808808048008007c27c07c07a17a078145a4403e33e03e03a23a03623413213202091a31a0143102084080023001 0x14b91f0288e1240029101009001844004ae464060010b91403c93a2f4211764c6bad4359511aac90d464669b213450052e904964014ab202518f124c74906362ba019598d0aa806546302931714100c2e854164030ab160518a824c4c106220b90e0448601e3e41721c0a8ee05c8602a00209001028fe16c880b243c1721a0a90b04c00c224280f2120590801c7b8223a80f0100290505c7b01a3a40b1ea068e802c818aa3d0111e2078f0014798224040f1cc05808048 12 4095 5 31 11 2047 21 2097151
def cc_2_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa405202805400a004e096c2b01560a90928880540020010008004001f04f807421e70f0048c1c20e0070010a0800400008000000 0x27c0a93d0449d9244e8562688bcfe45da81aed3cd554c69b4e349a69a2b40d06964b34a25100526d249240148a3e241a40acd1c5463629a019498d0a28065068c0b5450599f82b50c1440309b4204aa0824d001227e08c0184509020cf00aa7204d1105400412464150010286404c4e8220900f0010693716c938b24d80f26a0593401c0041246415001029320569382acc41397009530046348214bc0f80107400836140194b80ba5a05b2c01e9580e81c5a0032c9291587f83649c162200a00085c8c80e1acd524a47000a345009a0060d0d68a122050 13 8191 6 63 11 2047 21 2097151
def cc_2_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xe43c0770ee08e91823042284108118220440598a0940242480900e2182284500810c21803002204008010001 0xf80493a05c00c1257cd68016ac00b4eaf1a1574968014ac00a3e0051ed704f40126b3905e800292ec128f608c0083ead81e8020b8010440181e00c0e8060b80305b5925a00d2b00693ab048400a3a00d1cd5c8e00146c01a3100c970284b40305d5602daa8160060780303b53168a90ac0065526e0d0fe0609902a195150ca6b93a034a6014002950030480095482822002152880780835c 11 2047 5 31 11 2047 21 2097151
def cc_2_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf80f61e0be00de1de0c2ec20c01ae9ae09aa9a09819809809809429409406b56626226206206205e246c4413e303e001 0x4014bf94c00d448513cbf134be92ca186c898640901c840188b0149a01000c4c00f5abdb56bb34e00f4d0063d0063500d3dbd1355f84a4284600c36bc83500c1e00c1d020146293cbb934bb12c6505c418540681c61818640143801000e5c00e3c3913cba1346485c400540581c380184381461810b901400638b702cb895ab815600d4e00d4d0053a00536b792d0192ab6926b61256c84d5f04a408465484500c2e00c2d0181d5f01ab58165501543014b3954188149f04c81840b28347402c00529b3921b304eb20425e83a3f8360042e2502d004250042200c1e00c1d3f044006380053800c2c00639b4a310055d0055ab415600555b1954b114e0054200536005350052d0052ab0926005259e05e810525e04a3e8460043e2483d004350043200c2e00c2d0041d0041a0041624015180149d824 12 4095 5 31 10 1023 20 1048575
def cc_2_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe0fc1f25e28e01da3ca8c81c23b28b20b20b20b01a279288c37a97a066a6606606606226206203192e12c12c0054002 0x61133c6b001b54a90ac0065533a0a93512800c925201b2300c80182c9a0140060921004008058038b4006593340d90912800c9251c1b22e0c80182c84014006092680400403000ca600c5032e088c412800c923301711e0a80182c61814006090e00400184cca2b464d580036b99235000cae2a8543220b87112800c9232c1711c0a80182c38014006091860404813800c9a0060d2d22902e12800c920d4130010880182c004140020900304001a6400d1e4d84f3182694506c8a8320540726803141014840080028e3100580195600caae2853ae22840093a0049b6244b40e25587126c3092d1817aa60bb29055830293041291a08c3303e160190060b80305a0701d8300d61405aa402b400144601a006110038bd7d45d00dace0cd44014ba00a5500d24806907042ba0195500c2f6041767e09d040426001d2240d80305c0182200c0f006076880b914054 12 4095 5 31 11 2047 21 2097151
def cc_2_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa5948288d10a034027144a7eafc1f83b4742bb168ad0582ac55820b3c4780e11c0380610c00cc14424440808 0xe226ce1a6000d6ce1160e086c5c06851064df860a785c908546b04c4d84400c24688145013400c34deb4800f44de248dda44dd14800d446804cdc848dc0443004000554a605c8f854004342101400454da84cda0441203c00c2400d64ae944db13800d34a586c8f0642304c004442083cd9838d90341403000c241f8140045cd8238d7a3400d64d713800d34a506c8e8641f03cd6838d6034118304c04400c242283c1d014d385cd3054004440e83cd5238d4a34d413800d346785c4b8542204c004441c83cd2838d2034108304b0441b8140044c00c24d113800d346705c4a8541b03cd0838d00340d830 11 2047 4 15 10 1023 20 1048575
def cc_2_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d011a02340438687010e021c0400780010001f81378f6f00dc05b8036816d00d2107268d811a0234004840881100210202000302040408001000004 0x1de458775141dc14c0025000184c758101da458765141d0230006531d8140006131d50407588e1d523079d5a1e6560006d71e43500069700d258006951e3250784921df24076c8e1d723073c5000185c750141d03447408c1d2348744d01cf2547384f25245f94116e4e45791d14c01b5f006d6c01b57006d4c01b4f006d2c01b47006d0c01a5f00697801a5b90096801a5700695801a538e494801a4f00693801a4b8c092801a4700691801a4388c90801a3f0068f801a3b0028e801a398688e001a370028d801a330068c801a318448c20415f80056df81577d054dec14f7a052dd314773450c0193f0064ec019370064cc0192f0064b80912d00617c0185b00615c0185300613c0184b00611c018430060fc0183b0060dc018330060bc0182e0060b40181f0060780181b006064018135500480181129c0506505c72c560019545401b123064298171ca058724150b5050190131720300065317114035c1709e054350131c70487181106904027011001824488150a30141ac1509d0447000f000834 15 32767 7 127 11 2047 22 4194303
def cc_2_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8720c0b00c02e292a409024084e1080600789e0781c24a920481203ccd2250901c8431002208002 0x2570030b9fa050fd11c6200b0034d81526800d327fc983fc4b1fd250fe11c7ec8c0030d9f9060fb9a47d8d03ea27800944f701c0060d3dc4716e02cf992c7c894003499f124800d2202c903e0471ef230f6824006113d6691ea340f489e7788e3b4461e2258f01287748e3b2461e5238ec1180028e3b046004020f1228002533c08a00184c 10 1023 4 15 11 2047 21 2097151
def cc_2_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc07e03f01e069d54e027013809c04e0270138090320a10007823a09c04c866402a215008884402200f081980c00600300006000 0x21f4710f2340029c43a4d21c07000c34889a7c42d2e2068f0db4382927c0692dfc48efba437c11fbd68eddb46ee9233002a780152c00a8e005430029f8014ec00a6e00533002978014ac00a4e005230062780312c0188e00c430061f8030ec0186e00c33006178030b80185600c2700611aae0880083e0041b0020b80104e164710aa348509c0034d21307000c34865a7c30d2e1768f0934382127c0492dfb48efb2437bd1fbd48edd746ee8a33006a780352c01a8e00d430069f8034ec01a6e00d33006978034ac01a4e00d230062780312c0188e00c430061f8030ec0186e00c33006178030ac0184e00c230060f80306c0182e00c138411c4128c0018a8005540031c4128c0080400054882ca240e1200188904948006a240c1200188903a388191841ed6001ea907268835300039720c4b000e54049284148e208461028580062a406d22026810093c 13 8191 6 63 10 1023 21 2097151
def cc_2_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81b80b61b60b6087884184080280076576074174045844042142042040140040040040034634034001a000000000000 0x19440071423f4598f91460d25d7f49540195e0065763d14e8c452a3c1468985080193e0024e8009360064ca3b12e0484a9ff1268e84880185d0061540181d00606401815006044019448dc910018448d492000a448a45222704800611001b5c8e117a364527cc935e12458d057a3315a8c855a31152006518019450064f80093a0024d8019328904b80d12a7c449a2512200613401845006074018190060540181100651001b508a84f0009348a44b22812489c060018148bd17a2e4527c8935df2458b457a2c15a8ac55a261520065380194d0064f80093a0024d8019328944b80b12a78c49a24122006134018450060b9580220060740181900605401811 12 4095 5 31 11 2047 22 4194303
def cc_2_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xd401a8034026800cf039a0b3406582ba2340695e4ab804f109e011c42380410c8200fc11d8439046814c811110210242007c10f801b08340400d0000 0x9781725d0540380f03a01c0dc070008349600725803c00205001a399988c66505e98816a6105698014a5f04e97012a5b0469681080183e9640f4018260060940181e95c0743001c5f456801956006539761420064e8019360064b40a12a006498019253fc1790805a4c81593405217c1387004a2d0118c30420060f80083a0020d8018320060b80182d0060780a01dd2117f4445bcfd15f38453006d7f3435b006d5f2f353006d3f2a34b006d1f24343c8897f2125bc8095f1f253c7893f1d24bc6491f18243c5c8fc01a3b0068df1623300657f1415b00655f1115300653f0f14b00651f0d1430064fc0193b0064dc019330064bf0b12e0064b4019270064941712300848b0a05fbe017af405bbb416aec057b6415ad1053b1014ac304fadc13aaf04ba5812a95047a2411a840439e010a7703f9a40f80183b0020e8018370020da670339580c8018270060980182505c07e5501e00807401a5c94c96001a548c4942382488bc902222388648c2462688fc98001a4c94492001a448b0902212388608c001a6c8cc9a001a6493c9822023885c8c24d2388508c0009388504c22912089c0421f2388588c2451588dc522281308784a2151208708e213230930d2001b449109a23e2608d89622e2500069324b2480069122624086c8e212230928522491449201200184400651245244006112432380028d22913889c0e001c5891916644451838975fe2550065580195590853a3314a90451a2c1420064f80093a0024d8019328e84b81512a83049a3b122006174018550060b9590220060740181900605401811 15 32767 7 127 11 2047 22 4194303
def cc_2_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xa44a02a00a009c29a17b07437407027006c26636226206015e15c15a15625221fa1830e50a20a00a00a0043040002000 0x27f078004348a0121a2070008893d8249ec260010b0008294192e00c9150417a810b5400569f82902213a7d09b3e03e0021d0010da5a064f18269e81299007a7903a00c48964200010d0134693b0280391a4e80a01349015848002220520a00184800d240029c0034900e4800e028006120018d2580513ab5a007ab003d3a736853925e9c52d4e095a6f4a53724e9b5254d891a6b48400e3e9651ecd44f401a6a00d2d0029480349400a4200c39006188010b4018520042500610cb04f001a6800414964a6003510018693402c0020e003090310393204c98c22084070130781f81c 12 4095 5 31 10 1023 21 2097151
def cc_2_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xa009849619609609609608c55f75835805805615604c54a14624604414214201761601411020e1026001000000000000 0xa7c1729e0540380f29801c0020b29b15ca685529913ca604d000814ab817aad05dab0172aa05aaa415aa8055a9c152a505203011a8f045a900faa103da800f00083a0020da9d0350020d25c0327c409a9c02521c07a9701d2180701105ca3c12287040006572912380028d2291382e80e001834002130b102800609000b400021329445ea4d16a92456a4114a8f34e034d3400a4d9b492400a45a389040194d894524019458905068d13da304d40184d1c0124018452b41068b039a280c68804c9ec1300082c0020527d15ca1c5500312ca180d28502c0340716e014 12 4095 5 31 11 2047 22 4194303
def cc_2_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8df03d0f81f01d0ba0458805002004007c2f81d128950081100200308600821002002104008010001000000 0xafd1c0018d22927000d341841c0030d000e8958840002224f6092c26bd60b5ab01ab57cd480b69d3eb4d0031ed7a8e400c6b35a31af0a6d7651401a7b129390069ac484c6ba0935c8410061e89e0e40186a61831ae00f00a04a880895881c00216562530008295b15ca3caa56a1b2b40c95984c006225640d2b00580581c03c2a5460f29f0694d81c03c2a5560f0008685181c0402e5440f29e0694d01c0402e54c0f0008685381ca8c2e544150008694c81c 11 2047 5 31 10 1023 21 2097151
def cc_2_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e19c19c09a19a063c6205c35c05825615605224474024004004004003a33a03623413403402e3093004000000000000 0x31400085cb700f2eb45e055176ea35db04d6692355ba4d46e8349b90d0400a5d9c496400a55b8c946e2249b849040195d8ec564019558e8546df14db785140185d420164018554b0146dd049b6c106da01e01804ad805cb580f2d301cb30172d60540020b2d3154002052d016cb5c592d504c006112d4034b480b01501c002152cc03cb3017000834b1c0701303cb180700082cb1c0f2c60340020501605eb40176cf04ea9412ace0469f810acd03eb2c0f6ca03c0020e800836b240d4008349800c9ff026b200954101eb140754001cad81627d0500301100501c 12 4095 5 31 11 2047 22 4194303
def cc_2_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x9208e28e08e08e08a257a5415215014464214204204204013e11f01641411210e20c10c00c00c0063060041040040002 0xc54bf892000854be80f01245eb4117709359c18d469434dc14d2704345af8d0702259c0094400a4dbfc92400a459bc906fd15dbf05540194d8ec524019458e8506fb059be41440184d378124018454d0106d80540020b000814bdc5b2eb16401c4b2f6034bd40b01201c6200500082c002052f312e01c48814056bac156f204eaa812af1046a0410af003e0020e8008369880ca0c026bbc0951601ebb80741606cbac162d70500180700085c03d152291380060d00f35cb9c8e2e6134b940e000a5cb80922d3048 12 4095 5 31 11 2047 22 4194303
def cc_2_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xb51646c8590b2137260c48827041c4b536a0aad50228440664c80cd126240480900c61802885008210011002 0xa1452001944af01728d0540061300d0480061100b0407380931c568c6d58001b5cc68d400195cac05400185c0341600185402c142bb04ca30111e90249a04e0019349a8130008440060f0008380020d00183000212266040006092fb16cb745917d12cc540f2f60340480710801837805015010006552fa05cb7015001a64be45b2db164c4c13001844c480f2d4034054071340184b005012010ae85728b154c400f2b203402c0707001813c0500d010ae45728a1545d84b30e03ca180d00d01c30c060ad01402c0400a12e0064b6f305ab6815ab804ea0c1080083a0020d80182600609401816c3005555014bdc1a2d006005015010354c208e30713404114303028002953011243c00a001824 11 2047 4 15 11 2047 22 4194303
def cc_2_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85702c9d72ac350a46444845045bd3706a4d05a02c8580ac5582b04ac88d102203e6784b41421542440c001 0x3080b973854c1c2e5cc15001879729541840a0201722927000c34cf9a4003d133d4919e244ceca4003513060d972064af826674123390893f040c0cae4ec4f000a68148140022a0260f0018499b9380069a6041b2e20c93a84c002224e20f3360719a83498818602170018580045cccd1c6648d3000d9708649bc1e6620e330069300300061665c8e32d4693683ccb01c6560d25c0613a13c0029a038053280b9938540381e0030932927000d349cc260011126b07993038c941a4b40c2fe0b970054c8dac003d52d22b000d54bf4365be190018b80a8580062a024141f504800d6cbd4b00031b0150d000c64048305f8172de0a900824 11 2047 4 15 10 1023 21 2097151
def cc_2_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4056606cc0492191031c0e340c6808c03140a240c3827524e805d003a007204e4019070acf15002a0044208800d081a001c3030106000c001800006 0x2804d2270380025336145ed8116b5f456d7914801b4e006d3400a4d00692400a4500690401a390068c49414d1c0524901452bc5075d139d704c75805a0061580184e0061340184c00612401845d44108018410060f80183d0060d7510320060a8018260061135a24800615001844d5c133570340028e00802c006113542300061535915e0065480194ad605180193e0064c97d12e0064b4018560061575604ed401080083a0020daf302ad5409801816d4c0540184c0028e00402c00652b511465d84b80192dd4016b4f0560061380184d0020e800836a0c0ab4e02600605b4d015e5917f9445be4515f8b453006d7c01b5b006d5c01b53006d3c01b4b006d1c01b43e2097f8625be1495f83253e0893f8024bdec91f782430068fc01a3b0068dc01a3300657f7015e00656c0195a00655f6b15600654c0195200653f6314e00652c0194a00651f5b14600650c019420064fc0193e0064ec0093a0064dc009360064cc019320064be5512e0064b40185f00616f5205a00615c0185600614c0184f0061380184b00611c01843d301080183f0060ec0183a0060dc018360060cc0182bc2c0a80182900609c0182600608c0182100605c018160060569405cd2816349054a941400f054d1c0f0008345c80730906cba0192c104cd1812345044a0410001854d0c9b342260d041b2aa068a4819340060 15 32767 7 127 11 2047 22 4194303
def cc_2_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x83020c08301ec87b01ec07225c807201b846d0590964018823e90f803c08ec13b008d823008c023008c01d187401c0411804000430100001 0x37f568df958001b5cdf4d437a24065c5700185cdf01437a354d909735c2540064b0c31282bc49001920de40600181400291001854d681200184400611001a4d0069140184dd681280184600611401844dd00a8018260025500181400717801c5dd84d3777349dd8d176634100697401a550029377524a0069277324800691800a4500291001a41dc85677115146c534e1149468515341410061775905a006158018550061500184dd641280184900611801845006110018410060a8018262804d22703800257001c5e0071776f35dda4d675f355db8d4400a5d00696400a5500694401a4d0069151b15d4205651a1554b85476d149db05040185d006164018550061440184d006117672380028d0621382804d2270380060d000944da8d7b6935ada0d5b66352006d3801b4d00692401a410028f401a390028d401a31d94527641412504f4531392404d4c3131006134018450060f4018390060d401831d8892000a440061100185c 14 16383 6 63 11 2047 22 4194303
def cc_2_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40346068c05082902287350c021803d0c7804d831b0036006018c0017812f005a08b40118a230046007828f001610260c4c00588080610000040000 0x1d823000205001929e7048401a39ea88c7a905ee9c16ba6056e841480184e0061340183ee800f79f02e9680ab9e02606c0880181ee740779b01cff117ffa45bfdd15ff1453002d7c01b5b002d5c01b53002d3c01b4b002d1c01b43fb497feb25bfa095fe5253f8893fe024bf6891fd82430068fc00a3b0068e400a370068cfd423100657c0195bf44568019570065580195300653c0194b00651c019430064fc0193d0024ec0093a0024dc009360064d40192f0064ac0192700648c0185f0061780185bf1c1680185700615801853eec1480184f0061380184beac1280184700611801843e681080183f0060f80183d0060bc0182e0060ae5602a00609c0182600608c1802200207c0081e0020776115c00656398154006543970580061500183cda453001948e545100194000613350040e4c5b001968d7c590019600061b392060188490a013489c0e390348006d138f248e389136614c0065238d1440065038c0480061138a358006d519a154e2416001854dc89b36d2640064b10812838449001920e1c060018146745b2f30680061937126cdb09900192c4d04a12e124006483840180060519114400613283040d949735d2540064b07012814c49001920e0406001814 15 32767 7 127 11 2047 22 4194303
def cc_2_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1d83914958c318220c40881101f1be07c0f05c1380700e01a1112184300600a1140280500a014009000800 0xef43c002140075df195a00756007550033a003360065e0065df144eec44af1046e84420063ef0c3df003cefc2e9802aef82608c220061eef01dee414ee448edc2ced824ed41cec83c00234eb41ceb43c00214ee95a007560033a00336ee05eed05aecc56ec45200646006450063eec03debc2e9702aeb826084220061eeb01d76024e701cea01ce943ce902ce8c24e881c00234 11 2047 5 31 9 511 20 1048575
def cc_2_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xde0dc1da1da0c4bc40bc4bc0ba1ba08998808615975425405405215205014e14e04261951421401400e30e00c1006000 0x1834002053df568f7958000b5cf74d43d6230006573dc1500061725c058006153db0500060b3d90280060901b020006133d734af58d1800a3e0028f7d315a0065580192df544a801926006497d005a0061580184eea81080183d9980e8018360060d40182d9980a801826006094018240020780081d00655001a39f4c8c401956006557d213d0024e8009360064d40185e00617401855f1814bba04a0061180183e0060f40182e0b00880081df180680181600205400814824093c901c0020d20923000205001929f244840184d006117c102d00609401a39f408c40195d0065540193d0064d401856006157cf04eed012bce046e9c1080183ef340f7cc02e9880abcb0260a00880181ef28077c801cf080f00081400617000834ef407000844006137c204a00611801845f040a800826 12 4095 5 31 11 2047 22 4194303
def cc_2_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9011c60b4107a8f05e03666a2d41a8341680aa948a81500821001c43626c0ab141262358608c00cc14402800 0xff80e7fe56001aa800c5cff42c003153b10a000c4cfec24003113a708000c34003b67f2d80018d9da068006327f01800186800414fd9a4001d13f5491fa244fcca400351001899f9048006227421000186800414fc1ac001d53ef2b000d540062e7dc160018a930050006167d80a001848140200061a001db3ea6c000c6c98834003193e90c0004143c00e7ce4a001a4800c2cf98140030902304000c34f91a4001d1001899f1848006224b4100b1039ebb40006167c20a00184810820 11 2047 4 15 10 1023 21 2097151
def cc_2_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xb401640ac805900ae09207a38145838b01120a24042848501060a0c03f847f00d651a80b4816802d001a0033026600cc0190132006400a4480688001 0x1224800101020e0ae41b154001268006052149ad000b568504bd09c94a131254242460014740028da118af42215a8422ad08054a0f8a741e14a83a28d0685080049f00093a00126c0024c80049700092d0010720060c400c1680182500303a00606400c0a80181182007800609000c2e41403c0030490480b00041241414a00128c0024ba0909100185c8240790409280052300092e78225b060d68005ab41725a0014ac0028f80051e80185e0030bb01012a0b02300083e82a07b04c0f00041741102d81e0580020940041140e01e20002502409000c1240805c8124910205620301e40502c8186b4002d58005a740b3428144b40029580051f000a3d80e0bd01014800c2300184500107d00c0f40041700082280403c2ec04a4a22fc9145b91c8af22114c005af800b5e0016b7204d68005ab800b560016a71f0d48005a7800b4e0016971c8d28005a3800b46001687194d080052f800a5b8bc4b400295c0052b000a5300149e00292c00523800a4300147e0028f80051ec5a15f8ae2b715055e280a9c4b14f8922970fc51e1d8a180093f85627a0024ec0049c80093700126a0024ce0c89880092f00125600249c0049180185f0030bc00616c00c2b80185381a0a400613c00c25c0104a00308e00611800c2180083f00107c0060f40041780082e0010560020a40041180082200304200607c00c0f00181b00302e00604cad009000814 15 32767 7 127 11 2047 23 8388607
def cc_2_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x9209209208288208017e17647417407406866806616226206206205c31ff1e01c11821611411400e3083061041021001 0x43e14c0012900025120d0a043d13c0012690f006000c0a0018240012b84708f00051a0080280030480024d21a92e4342541224780028d002014001824003048002910004a242d4500014980025321d12f43925a8704ad0dc94a1b12743324a86448d0c49080051f000a3a00146c0028ca180af42f15285c2950b05180049d00093600124c00249400c1695c02a00305200609800c1280182400304200607800c0e8018152b80250a80e00052200184400124800249212a28000a4c003098470920040240018440030280025400049a000938 12 4095 5 31 11 2047 23 8388607
def cc_2_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x9fc9a29a09a086a8608607a67a07a06e66c16c06a156a5605415405404484213283202a42622602222201c31c01c000e 0x2d78005ae800b558c86a5188d28005a3000a560014aa0028fa3091e80093985226200617800c2e80185c0030ab05c14a0502500184600107c0060f6300150018298be05000609800c1080181e2ba0244708c004010000b5c8ba6b0002d521b9a845c2580014a90c04f21409845b0580030a9164530004a400094484428116006000c0a000b6c8726d0002d922b1b000186c8aa0c00060922901442f24c84e48114c530004a40009448402811444f00049a00181c200020002912279ac44e350001699134d20005a243134089809000611000c1242e24c84c481128530004a400094483c2800060705d8084453588866a10b44f21289809123000804111514000526443450001698006132242b44475600016b90ccd60005aa446350888691108d000052e4412508582790904c000c2e440050 12 4095 5 31 11 2047 23 8388607
def cc_2_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc07e031b7881c405f0ed89681b20d806b835c076e3b01d80e427203805b82dc06e0370188cc015a18c845822811208708302006 0x5aec6435a0016ac002d540052f000a5d90049d1d492a3f92346824200147d1908f40051d000a3600146a0028d00051943712d8fc2531f44961009080185d0030aa0060b400c14801825003042002910005a247a14400308918c96235924227048003088006090005ae000a340012891ed17a3ca2946235a0016ac002d34005a2c7825e8ee4b51d895a3a929000a4600148a0028f80051d000a3600146513c536220a2c3312d8e82531cc4960f09080184d00308a0060b400c14801825003042002912380a20018240016a11ac8f00051a46a1288d224889c0a000c1200094c0014702448c00201047145e8de8a4002d34005a2c6e25e8da4b51b095a34129000a4e00149a0028f80051d000a36001465138536210a2c3112d8ce2531984960d09080184d81609400611800c2280182d8160540060a400c1300182500304800608400c0f15e012001468006112319ae00185c00306800617000494c2a12100309a002114004173c102d 13 8191 6 63 11 2047 23 8388607
def cc_2_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0398032c0e482c7054a8942aa7814f009c05105220044007c18f801f00380c6c08d801b0034046800a061400280048109001200210600840000000 0x9240012800024f018818000a380624612a497a5412d4a52569484a528c93a5112549f24693c4840028f80051d000a390014700028d80051949b23193a2952705180049d00093900126d26c4c40049700092d00305c0060b400c148018259340440060841801000181e00303258404800c08da945fb4a8b768515ecda29800b5f0016b6002d5c005a9800b4f001696002d1c005a1d9725fb264b763c95ec6929d8924fb0e4975fc91ebd921800a3f0014760028e40051b800a33aec46200657c00caf00195b0032ae00654eb60a900194f00329757c52800ca38019460032860024fc0049f00193d00126e0024d40049980093200325e0064b800c958019270032465804880042fd5005e0010bb4e41700042d80085a0010af4541580042acd50540010a600214800427cc304e00109600212800423cb80460010860021080041b80083600106a0020be5501700082b00105400209e4c81300082300104400207c00c0f00081d0030492580a0005ae4973580016a91d4d423d9a447134092a4b000295000c2e40405000169924cd20005a246d340924090006110005b64773680016c9240d8000c3648f0608d646089c0823d1244702408f26b11bcd40005a648d3480016891a0d0246124000a44916291228512448240018448d647121c4e24309a2270380014704708c004010000b5d0016aa0029580052ac8524e8ee49521091a36921000a3e0014740028d80051943912d9062532084961109080185e0030ba0061560c02940c04a00308c0020f80041900182d8300540060a400c1300182500304800608400c0f15f012 15 32767 7 127 11 2047 23 8388607
def cc_2_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xa84a04a009e19e09c16d86a16a06625e45c15c05c05a15a05a05a05245012181841801801801041000c20c00c00c0006 0x14b93005725f8a83b50508d64700028d1dc81c001834001288002d026122f4c145a97c8ad2f5148005a7000b4d00149a00292400522800a4100147a0028d65e0a6caf14993e28b2ec5065d09ecb913500309a00612400c228018410030720060c400492000a4c96c0804709200052202b0480030880a40600049c4ae45895a8a024490000c2601c01896e4952d49180051d000a369682bd2cc56a590ab4b115296029d2bc52a560a34ab14200127c0024e80049b00093200125c0024b400c1480182100303a00606400c0a8018112384900029101f82400184494e6b9298d400052e0420500014680dc0e250a2c4a045000149824490000c2603a040 12 4095 5 31 11 2047 23 8388607
def cc_2_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xf207903c03e00f00760bb01d41d06b4d1a00cc16603301980b46580ac01486a01500280120890044121050800210000000000000 0x4dd02c9b40333600466c0100009299be24337813a6e02100183600306a0020ba6d816cd902c00104a00208a6b80f0bd012a2869f444d2e861a3d0734300149e00292c00523800a4300147e0028ec0051b800a33a0829f40452e7e0a3cfb1439f027f3dc4ee7909bcef13300125e0024ac004948009270012473a048400c2780184e00309600611c00c21ce004200307e0060ee6b01d00183700306c0060cc0041780082e00305a0020ac0041380082500104600208800c0f80181e00303600605c00c099630127500711ac8e00051a4d11389a0268e880e000c1a000b4400149931c4826682000094c9948b13251404892000184c98e488e700e000c1a4d435e9a66b5348d5a679a9000b4e00169a00293400522800a3d0014720028d400518cce14d99828b28c4f66589ccc81359562620024a663090cc504a00309200611800c2080183d9880740060e5cd81c00183600306a0060c400c0f162012 13 8191 6 63 11 2047 23 8388607
def cc_2_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f83936c3d81b03225e3bc1706e05c09cf38260c82901202404808c310528221440881101e23c070416801 0x1400d727f9a8000a5c9fc4a00061727e8284ed2300030385900427d11c000a349f20700060d27611800181c17a0213ac4827b22c4f54500014993d09027509000184c9e60813c40b27800c0018149d66800060b2771274ed2429d84753a88d80049700092d00309d39c10a6f81d00183600305c59c08800c0f00181d00302b3a404a7100e4e40199c402338808000494ce712100309c0061366e01d4e603600105d3940b671816000825001045384078b20094d801c 11 2047 5 31 11 2047 23 8388607
def cc_2_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc0de02f01741a06d0027833c098199ccb845c02c09408a00500280140070c3801c00e00700206100080018a0c00408008000000 0x138807271010000929a3c24200613800c26d1803aa3a06c0020ba8e016ce302c00104a00208a8d80f1030129ba0594641328c02051702c0018bc0031769c1aecd335997c6ab4d4d469a1a6d32349a6068b4b0d040052e800a590014aa00294400526800a4900148a002906958aecb315994a2ab4a8546940a6d26149a4828b48c50400494d221210030bc00617400c2c801855a420a4006145e402800184e00309a00613000c24801845a3e0840061068d02051603a00306c0020b800c16800825001044006078b400900184c9b808144c0b28901c0018340014b9440942878ae50e1500030b94341428591c000a34a142714244d28401c001834a0c4900029127709050504800308940c0b28100c001814 13 8191 6 63 11 2047 23 8388607
def cc_2_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2061030816c6b6033a1902c806402d15584a814e1a70110a8804402200e0c6433009800a084c1201900058a2420c1830c180003 0x53f458a7c8a00029329e92000184ca7808153cd3ea71a5d4d347a9068600293c00525800a470014860028fc0051d800a3700146751453ea20a5d43147a842875044fea009dd3b137a742660024bc0049580092700124600613c00c258018470030860060fc00c1d8018370030660020bc0041580082700104600607c00c0d801817003026003150005aa46b238a6e2714d84d000c1a00184ca3008144c0b0005ae5330380030680031400052e5102500030b94c41428591c000a34a5e2714b84d29681c0018340018a847092000c22000954a0c49000291294824001844a060580025729380c0018140018a00029727f12800185ca4a0a0006070818083c905000309947810000c26000840a4005800617000c2652002c 13 8191 6 63 11 2047 23 8388607
def cc_2_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41e40e40e40e40d05cc1c81bc3bc0bc0b81b41b012a2280280280280280280280106100100004000000000000000000 0x62a000b54a9847156c4e2ad09a0018340016b80031400062a547248003088002550004ae000c500018bc003176af1aed5d359ab86ab564d46611a6d58349aae68b33cd040052e800a590014aa00294400526800a4900148a002906ab0aed55159aa82ab54c546548a6d52149aa228b2c450400c2e8018590030aa00614400c2680184900308a006106a611c000a34a962715284d2a481c001834a8e490002912a3024001844 12 4095 6 63 11 2047 23 8388607
def cc_2_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x920c78e3c10e8860c20a04700165db10d842bc35d0ae81512a615112690d326233101788b825632a09484a404091f08e8874001d 0x278844afc4f278054038052be9280034929d06c9de1925582c0010a2be024001082760549d41526383c9d255000c3c06205018820af4d2abcb460018f80063d00357aba952ad652800d460034f8b49320034b800d2d003496bc1220011740045aa44158004559d01526304e0011080043a9360dabb82600109400c1e0010768f154ade0b1e4814a3a1528e154001071e08149c8112b9129ade4840044d00112a9004600111671844ae2098004259c4112b7930a3615000554003171e083c0010d000639aea8c40055d00156a8f9560015568d1540014d80053500317800c5dace12aba0460010fab983dae00f0004350010cab702e2040880041d00106800416ada055e40149be552b102c7380528c854ad41126e844a30552b403c7fc0526d9549b4112b2929ac44840044d00112a8b8460011166c844ac8098004259b0112b11309ae15000639ad68c40055d00156a8b1560015566b15498a5380054d001514005420014d800535ad217ab385200311800c450010fab303dac60f0004350010cab082e1780880041d00106800416ac0055cd814 13 8191 5 31 10 1023 22 4194303
def cc_2_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x8214009f46e2c6f13689a86c0a5f0ae0d6c2a68520a8093c28aa4311da0e827023801630ac240b2000f087803821a10a94448011 0xab40b94b8152968aa3a20140016a91ac8e000c1a5a034800168967c922cf12259d1480032895641b2960324cf04c0010916701100042054705ca0c0a94a45501f80a000c54238490006112cd1ac000b54b322b0006552ab0365280649520b8002162cc02a000850a060896584f29382a0290140012b96544a000c9255506ca4c0c92cc0b0004145940240010413f8152928aa0420140018a0002db2c91b000196cb222c16401b0004344a50640010c15501729202a0009541e00200064b08109055306ca460c92c40b00041458e0240010413e81527c8aa037014b18690002d12c58a4001944a820d93e01926702e4ba054946098002122c50220008401620215e8d0000c960bc120a800d93dc1925b81e49d03495e0580020a2c40120008209ec0996181129f026584044a7a0b93d01529e0ae4f315499a2992d84b01d00a4f6458a7c8a024490000c26585568b06ac0002d72c11a85792300032b96045429d8364f2064b000b80021624f82a0008509980992e41125a81649c024 13 8191 5 31 11 2047 23 8388607
def cc_2_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xb6036c02d40da80b5015e1abc05780ae035a06b40499a90071c0a38047008b071209d8994cd27043e207808d831a02242044087820e0208280810002 0x649000c925bb458b748a00029300712000084c00808000694000d1c5c135eb806b56fcd5adf1a95bd34eb786956e4d1adc1a1000a3d0034720028d400d18db715ab6c2ad6d453ada0a100193e00327a0064b800c9100083d0030720020d400c1880181d00302af088d000c2a41403478449000211000caa001854784068f088c000c145b235a0036ad6c497800d29001a4ab6048c0068f800d1edaf12900324200615800c2a80083a0030720020dad7018801826b5a04b04c0931422fe2645bc488af87914c005af801b5bc366b4002d5c00dab001b5300169e006d2c005a3801b430034bf84497800d2d801a5a0034af82095800d29801a5200349f7fc93800d25801a4a00348f7d491800d21801a4200347e0068f800d1edee15fbd82b77a055ef20a9de214fbc029776851eea8a180193f0012760024dc00c9980192f00325a0064aee1094801927b6624a00648c00c9080185f0030b76b016800c2b8018560030a600613c00c258018470030860020ec0041d00183900106e0020d800c1980183100104e0020980041280181f00303600605c00c09800c547fc080006572b38a855e06ca680c93081700042c5aa0540010a144c112998aa5a803c750028002d72d38a4001944aba0d94c819269826000848b4c0880021028802a53115476a028003140005b65a43600032d968c582d103600086897c0c8002182ae02e530054a980b942c152ad82e52f054 15 32767 7 127 11 2047 23 8388607
def cc_2_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xa004f0668534086543021030028003821b82d816c03601a04c436203101880c405a22d01680b405a02d0138c9810910010000000 0x1c4680028f0020185df568bbcac0002d72ee9a85dc25c0034b16e495000d2800185cbb60a17641100e91a5d8028ba04716d08d2eb8a600094400327970c4e2eb09a0019300030a8006492e2922001924001488006520040245cc14cb962880904f00040a5c7458b8c8a000293000ca05c51300080800744f2ea1ad001b56ba64b574895ae89275d024200347c0068cae78af5ce15ab9a2ad72854ae48a75c814ab8828d70c50800c9f00093a00126c0064c800c9700192db5e0b40061580041d00183900106c0060c400c1680182500103a0060640040a80181102649000291004024000844 13 8191 6 63 11 2047 23 8388607
def cc_2_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa2aa0aa0aa0aa0a24a01a00a0069c6426216205e25a25a046a4603a63a03a0381288261260241148140086080004000 0xec892000422000a34bf62717e84d11381c001854bfc8bd7f516afe22b5f945200369c006d36fc12d001a5600149a00692400522801a410034720068c6fb8a6dc8149b7228b7d8506d802d00185600109a0061240042280184100307a0060d400415000826be46a804c8d000e2a5f22480030880029500402c5f43580016a97cc9b2f89325c125c0034b17c095000d285ef0580030a974c8e2db91a00193cb9c2717b44d000c98001c50bd64d80069a2df932001a60bd44b97a4952e90945b6124048468404092f38a60009440032797284e2f309a001930bca030006052de926001a48bc6488006902e88945b51240032797204e2f089a001930 12 4095 5 31 11 2047 23 8388607
def cc_2_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x94324438f09d5a7501d407309cc07205c026e09b416d011e646050c342050804200fc33b10e812068800200080020008001a186801610016 0xc46690002d130c13660b264c0449800692311122001a40c422918805130f8240018440030a8f040a000c123c12340010a9854d7800dae801b550036a4006d2afc1a3000a560014aa0068f400d1d001a36c3a46af008d2ea09c8019310030bb6c816800c2b0018550030a80020d80041ae1c02a00305200609800c10801b54c3226800714000d2200084478409000611000cae001c5e0038bb868d670c1a8dfe34dc2e693858d17011a0e1525a0034b200695800d28800a4dc28494006925e0124001a4600148a006906f98aedea155b8229b84c527090a2dca1410030bb6c416800c2b00185500109b6c412800c2480184600108a00211000c2080082a00104c0071500051a227038003068006d730691c60c1340030688249600052a0080580030a800655000e2f001c5dc206bb818d66fe1aae0f351c1c69382cd040052e801a590014aa00694400d24801a41c142bb738566df8aae09151be229b7a45140042e8018590010aa00614400c2680184574a4700028d30209c60313444e0700020d00051e1d82300030780100c3039af60635ac0a6ad808d4800da7001b4d0034920069040051e801a3900146a0068c6de89ee01139c0026b70c4c400c2680184500107a0060e40041a801831 14 16383 6 63 11 2047 23 8388607
def cc_2_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xa201400a8004f029d03282640247818e031c0238046028b02e661cc039017200ca346a58c811900300440408000a0c14001820202020404000010000 0x2901663e0240a20598f00900040a05013cc802698fc1b31e8320c905cc760980061131d01600b01c0034b800695000caa00185c44e02889c121d901e0008340010298dc56800cab00194e00329a006517190a100193a00326d8d817b1a82d634056c660a400611800c2280183e0010740020d800c190af02e01a0547c40983801100181ec6403a89c05000ca3001945c6025c2f848b1782d62e05600309c00613400c1d00183600302c0060540040a71e45fe3a8b7c6d15f8ba29801b5fe226b6006d5f871a9801b4fe1a696006d1f861a1f0725fe084b7bf495f7d129ef924fdee497bc891f78921eeb23f0034760068df7411980195fdcc2b600655f718a980194f00329b8e052f168a5001947dbe28c00651400c9f80193b00326e0064cc00c97b4c12e61a25600649cb989196a122dbc0bfb3017b6382debb05ad740afa9015b4c029e7b05200309e00613800c26e7a03fcde07c0060ec0041d00183700106d9b40cdcd01966c02fcba05d9680ad3c015658027c8404d8e408c2581163801fc6203d8b4075d911a406024c566b0002d52ff12e001a58c544a80069431482c001854c344d983899303126001a48c4e48800690312936001a68bf84c8006983069aa3a523400146889c0e30c8ae60c154 15 32767 7 127 11 2047 23 8388607
def cc_2_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xce04d6a6032c18c2c601f10f807423a01d00d846a0b20d786bc05a12d01680b405612a05500a41500a8014009820718300006000 0x335a5acd495b34a4ecd090b3323ecca8cb3195ecc456b30956cc054800d4e44a5284814600350b2f93e0014e800536cbc4c86192e0a04b5870290e408400c1d15a06400c150e0047208240010532e13c4f44d15c85ccb60b06181c003d232cb400034f0b59302d84802983c4f40a320020cae9200064414e12000c44003d400065cca894051850450490ec23c0740a000c243b04f000c3cc8a0c00053cc880c325b50450540005380014a000638c8a8e322230cac97b2aa5aca695b2925200393912a4a12091800e42ca28f80063aca08e4006380018db27a32c9c8c726a30c9856b25156c9253b24142c8e4fb231324f44b80592d69c0b800c2d01a0a400c25c860884382110c081a701e50c064b68122e80471f054c780f32082c 13 8191 6 63 10 1023 22 4194303
def cc_2_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xb80ae5ae08177a37817617036c26c06c06c068264264031a2c22251661411401401211201010e10e0045040040040002 0xd020f340034cfe0b33f0240010534b85ed2c1774a84ed281374983ed220f74803c0010e800436d1e0d4004347420cb4702ed160b74502c4fc0ab44826d08097418240c008b4101ecfa0773e01c003121d00400010d1d2a340018d1d2a487721200044476a0a000c2403a8d3398280015100e93ccf2d6800f56003d3b3c342cee97b3b25acea95b3a2520039380064a00191800e420038f9d023dce44f400d35ca24b738929ce04972f1210030e400c310010b400c2900109400c210030d00041474053000d440031733702c001070b79300034b05f120cb80e0280303c60903112400149333828001493322480019103114817412000c441620a000c24 12 4095 5 31 10 1023 22 4194303
def cc_2_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x942508ca3084a106258054d504c9304c0e5380a4280a028064180601806018060018000000000000 0x1a205cd3a2a69b15000429a596cd44b26a11734f89800644d3c1e69c0d34d059a641c0012a6920f34404800244d0e1269217000469a342cd0c12681071d2879a302cd0a1268007346879a30344501267f073440b9a1c4cd0c1e6850d0310599f81c 10 1023 4 15 9 511 21 2097151
def cc_2_53 : Nat → List (Nat × Nat) := unpackCursorV4 0x9239209016d26446216206206016006005a35a05815805615415405405024e14e04c14c04a14a00fe0e0064041040002 0x1471afc8c0b9010000814c5e295b14519a8097171122d880adae4157618276c204dd8207c0020e80041b3a7032d8005ca040ab5f013069022d7a03daf00774b8366b9058d440a18b80700042e000b5cd6a471ad04d34d81c000a5c0030881ac553569246ac0480d68a00021735381e6b945ed328bbae0d7400daceb73550036a3ad8d27599a0800a5dcec4b200295759128eb1249d60483abc577310ace53155d5c2a3aac537550a280185dc6a0b200615754828ea8049d4c0838b80eb5281b34f01e2e0025a8c1735001e69d024d360380021134902e6a0054 12 4095 5 31 11 2047 23 8388607
def cc_2_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc7b83706e0d07a0330e41c05802e15c0b43682d05a0ac55811d2013c2704928660c01042002100200000000 0x365834696060d880a8002d536e11c6db134db2050002951ff0140018240ca8a9b54920328ae000854d9e079b2117b4b22eedd359db46a3ae0d3400da4eb7345003683b609676b928800a4ddac4920029173a120ed415dda62ab958537690a4ed1145cc0283b401676702880184dd9a09200611719820ea3054001088002051d281e0008340c40588a00911380e6cb16cd722c98bc4b36502e6c902cd90039b181311381c000844 11 2047 5 31 11 2047 23 8388607
def cc_2_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xda987308610ba9562a0d13a214428850192f061ea3d07a0e51c0aea5a2b05242403726c0c18db1a03406800d 0x6b054dfe0780020d11401270346ce048c00065b3808b070006c5020d194c1937f0306d305cd540a99a80b32501266002cdf8051bec0903001065b148003288006130618240018440160819a40b3248120040100032582f84837c01200184cdecad1bd558000dae6f43500032b85ac5437982e63a1280032499a00f32401a00182c0160500060906181067303c00106999c0b01d00a6ef05cddc0a80740f000412001824de02700064d339026000844ca2079bb40e37601a25a030ccc05991c090004161d8130001090ea81033281e646034cbc059ba80a37481201b020d942b9b9c553680366a8064c6e0598d40736400c6cd014d320200065536782e6a70540034c9a84573728aa6e414c003289b381b35303263301cd32031aa405364008001b4ec6469a006527710a0ec505ad4a0ac00613b70826ee004c00307c0060f400415000826 11 2047 4 15 11 2047 23 8388607
def cc_2_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa3362684c1945282413cc726e41c8354682aa948a9046c884d41822c4544a08aa1222401b03002400400000 0xe3e153649480035136e86cd6c19000c4cd9012000c44d321038e06cdb81735a854db61735a054e34d2000f44e329238c244d3452000d44db41b3598640031334c84800311364040db21700043476a0500045474a0f38a82ce2809000c24e2c4e000d34db01b358864cf213000444cec0f389838e240d1d38300011736b86cd601933a03ce200e3878347420c000c34cdc4e000d34cf0130004440030f0004380010d000c30daa17356854d58150538140ca17000c44e16d6000f54e1456000d54da81b355864cac17384858e101513f0500c40b33583cc980d33102ce0c0a3828240d208000c44c9609051814 11 2047 4 15 10 1023 22 4194303
def cc_2_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa035402a40d480a5090a82140420184010606080bd087a00f009e003c007506ea01c81b900651aca0194031826202be0d7c02f015d029a400268000 0x2012000ca809d144e762780024d000c0a74025ee7e4a5cd492b96123001a3a00346dcf857b9e8ad73c156e742a4250538380a50b41464482840064f80049d0009360032640064b800c96f2405a0030ac00613b7102100183a00306c0060b400c1280181d00303200605400c08f3835c0012482081339b12e7352500182b800656000caa070150e68030006053978ae72d150e5e8a000293000ca672d450003498006133992b47315600038b803516000e2a0b44500034b9cc0943970a672c140e5226000617395828729244e502b80061139311c00185400306800615113926001c5ee4a8a4006d3b1b9a6801a49003482006527920a08018560030aa00613b91826f2203ed8a0640020a800413001c5f0038bc00716fba22d001c570038ac00714fb622976735feca6b7d80d5fad1a9801b4f00369d8c4d3400d2f801a5b0034ae00694c00d27800a4d00349600692400d23800a4500348600690400d1f801a3b00346e0068cfab0aff5215bea02afd2454c00ca7f4114d00329600652400ca3801945003287ce45079b89ff3313be5426fc9c4cc00c9780192b00324e00648c00c2f80185be420b400615c00c2b00185300309e00613800c2680183f00307c0060ec00c1c801833dbe0640060c400c1780182b00305400609c00c1300182300303e00606c00c0b801813 15 32767 7 127 11 2047 23 8388607
def cc_2_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00a00a00a009279019009007ca7a17a07a06e66e066466062262062060160048c4804804614603e43a23a007a022001 0xebe6b9d788e000d1a75d138eb8269d6c0e000c1a0080300038b9d6516000e2a744450eb04b0006953a18a6740140eae0b000615000ca2755568ea8ac1d4c57000cac001954e7a2a00071b3a3a34001c64ea28c000651000c0a09d340e9ead1d39583a112e73f250e9a2b800656000caa73a150e98299d2c513a500c0018140032b9d148e00051a00803800306800691000ca274835ee8e6b5d18d5ba21a922434e01a694030d184a1a1000a3d0034720028d400d18f4315ee842a5cd852b970a300193600326a0064a800c9300183d0030720060d400c1880181d00302a00691000c22001924 12 4095 5 31 11 2047 23 8388607
def cc_2_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd2dba03700ed81d50d7e59ca6b9007200da154cd29804d0c92112009f893f007c046130c0016042c0058007080d02140c2800481090012000440001 0x78625e78525a78425678325209424e001a4a001a4622424278223e000a3a000a3678123278014a77f14629c12e00d12d00182d00b0290018250c80212b201917701177d02c0008140ae13c77c1340be12c08305477b02c00d01c00194d63214a00194600194500192e17612269705e69905a6c40566c805200184e00184d00183e00083a00083600183205302e00b02a1e30260c302200181e63201d84345f84245b84145783d453001b5f83935b001b57835353001b4f83434b001b4783334382e25f82a25b82525782125382024f81f24b81b24781a24381623f001a3b001a3781023300195f80e15b80915a00195780615680315300194f80014e00194d00194700194563814362d14200193f00193b55f13a00193740113600193300192f30f12b0019271751237fd05f7ec05e7e805b7e205a7e00577cf0567c80537b60520018470018460018457b503f7a403e00183b00083a0018370008367a20333ab0327a102f79002e78902b29602a78802777e02677a0230ab02263801f77901e62d01d001b58000a3c77623000183c00803076b45d763455001b56001b5577234e63534a769346773342001a5d001a55000a3d001a39000a35001a3175515974f15174713d77713977513573d13100185d00185500183d00183900183500183146b238000a342291380a0134227038001834000a34001854726038001834001844001a4d001a4500184d72604a00184600184500184477002a001826001b5076a45d762455001b5e001b5d77334e63334a764346772342001a5d001a55000a3d77123a001a3976f238001a36000a35000a34001a3175415974e15174413d76e13976d13573a13100185d72505a00185600185500185400183d72503a00183900183600183500183400183100182a001826000b5400185476b46876a460001c5c769458001c5463345076805800185400183476635c00183c6c5030000b5c001c6c635468001c6476446076345876245000186c761060227030 15 32767 7 127 11 2047 24 16777215
def cc_2_60 : Nat → List (Nat × Nat) := unpackCursorV4 0x8017847807807617417407406c46c06c06a168168031c2c22c02c02c02c0282169103100084080061060022020020001 0x3ca044f3c92000644f2615000c440c206000c24f30573cb954ac40e00e018f284e3c984cf4092bcfa46f3a57bce15af3655bcd15212853800d4a00351912142f324f80053a0014dbcb1320e04b85712df2a16bc9056f2213b18042ac20ea010366200a4628210030742781900305461811efa093c581cf164b000414f1e4f14e134f1c1b3c6864516153c604c003113c502c0e00705783c5380a3be020f0e920006441a212000c44003d701b82800309000540 12 4095 5 31 10 1023 22 4194303
def cc_2_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xd2068072098c1c60630318184296b451a2030437e13d09d84ec07603b01c06e006a1b309902c806012f046c42c20c28210082001 0x26e844f7e12bdf046f7a0aa028267640f3dc03c001053e395af8a55ab393a8084db1b05ef88177b2046f86117e103ef800f7de03c0010e800436f760d4004347620cbdd02e54a0abdc82616a08b6681ef6e076b3148ac04e000534003121d80400010d0004447648d000c54f680a00063475a0a1d9248001111d4028003093d7128f5a491d102801c4d1ce038f560600054caca0e0072300010e3d38240010e3d9b5a003d5bd934a003d1bd8a5ef6096bd7a56f589480064e00392800e4600190800e3e7608f400d39f544c7c112df524a7d4125f2c487d305a0031580043a0030e6b18380010d800c310010b7d282a0030a5cd82800109800425003085d683c001051d814c00351000c54f460b00041cf1e0e0570303e20931801c001493c5840 13 8191 6 63 10 1023 22 4194303
def cc_2_62 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008007c27c07c07827807806e56e06c16c06a16a068135a3403022e12e02a22811a71621601220e20c1063060003000 0x18a1f741400052e7da02801e8a9f5c9200052217204800308803c5700042e7d103cfbe8bd8d517400daef733590036abdc8d47ef1a6fdc3450014bbec09640052afdb251fb2493f60907eb0aef9c159f082abf54547ea0a4fd31410030bba6416400c2aebd051fa4093f40107e702e7cb03c001099f04173e582a000814f882d9f34593e602a7ca04c003089f240b31a80e7bf03c44e029f18173df016000854f82078002132b401c4050347fc051f041700041a7b801c 12 4095 5 31 11 2047 23 8388607
def cc_2_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xa804e1a6833409a04b0a50324192048064011c18c0c60230110288043051428414009e08c8a6013001800c00582107080010c002 0xffe2d1ff856000caa7eb068f880c18d01500062a408034ff405000295000c120101540208a1f181100042a7f003c44e6b98cd17be222effc35dff66aa006d37b99a4801b45ee4683fe4967fc128800a4dfee492002917d6120ff6159fea2a3e18537fa0a4ff3145f34283fc816bf882cfed056fde0a2006137f7025682049cf8091fb411800c22ec8041ad205501c09be702a00084cfba2a8002053f58b67df164fd40a9fa40b31980e00084cfba2a80020531a02b7df055ed208df9c117f301f00083a00106ced00cbf28172aa02afc804c2e008b5480f7e301dc5e2d0006593f08ac63606cfbe0b1f341400042e7dd01c 13 8191 6 63 11 2047 23 8388607
def cc_2_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40e40cccca1c81c80c61ba6b62b60b60b03b009e99e08aa8818808808805b75815803523403021ab1a01a000d000 0x81e56881d560001b5c81c35000195c78a15000185c00d05800185407005079f02c77f02473802403701400182481913800193478203c81803881703425c0307ab03c01c01481405c81305400e03c56b1488151280019247aa04c00084479602c812028811024021020001a64001a547f116c7d216480f05c7ea05463301c6990186820146350106c60347f215e7ff15d7e11557c71520019460019457a613e3ba13279512e0c112200185600185580d04e80c04d80b04562f04200083a0008367c701d62f01a7fe01680a01567c014001834001c5e63745d001b59808351000a5d000a55001a49001a4100185e80705d7ed04e7c504200183600183500182e00182279201e0c00127f005c7d10547ef16c7d016480505c7cc05480404c00184463702c63501c6c80186bd014633010001b5a80235663234e001b4d000a3d000a350018460018450018368010356e003479101e0bf012 12 4095 5 31 11 2047 24 16777215
def cc_2_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe161e935029e30f210c11820e25842d35a0b05602b14708c101a0034c644c81903204d89091122026040808 0x840348001b4483f24883e2447fe1480019447660440009547fa05c7da0547b403c0008343a80140008543b203c00182400196440a14483c1380019347f906c7d90647b304c0008447b003c83b03883a0343b40303a201400085c0019648381380019347f806c7d80647ac03c8370388360343b10307a31380019347b204c00084400183c0008380008340018305601380019340018340d1014001844832358001b5483115800195478605c83005882f0542a505000f05482d03c0008347f606c7d406479c02c82c02882b0240b802000184482946c82846082706c2aa06878406482606006101401005c8241280019247f506c7d306479a02c8230288220240b502072804477b1280019247a003c78003400182c00d028001824070020 11 2047 4 15 11 2047 24 16777215
def cc_2_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8017002c045800b0014e26980d300a6014a069405005a00140027c0c29a8501021204040017f02fe01f80be817d00bc7c4e58588080600200000000 0x86056885f5606f835c001a5c85e25085b14000185c85d05085b25485524884624400194c0c314801114400194085a018001814001924000924854248000a4400194800804800184406414c85825a85725685624e855242001a3e001a3285315e85215a85115685015205f14e22514a0901460c314200193e00093a00093600193200192e00192d00182d00182500181d00181900181500181184e248000a4400804800184400185c001934001b50000a4c84d45e84c45a84b45684a45222534d00b349090345011341000a4d001a49000a45001a4184915a84815600194e00194d84713e84613200192e00192200184e00184d00184c00184900184517a04200184100181e00181d00181517a01288445f88245b88145787c453001b5f87735e001b5b001b5a001b57871356001b53001b52001b4f77934e001b4d001a5f001a5b001a57001a53001a4f001a4b001a47001a43001a3f000a3d001a3b001a39001a37000a35001a33001a3186d15f86b15b86815786415386214f86114b85c14785914300193f00193d00193b84f13900193784513500193300193100192f00192b00192700192300185f00185b00185700185300184b80004a00184900184700184600184300184100183700183600183500182f00182b00182700182300181f00181e00181b0018170018131780127c91580019547fc06c7de06400185c63505800185463305000194c62f14075f04400196c7e916000186c6350680018646330607fb05c7dc054 15 32767 7 127 11 2047 24 16777215
def cc_2_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60d60becbe0bc1bc0bc09168e18c18c086386053a501500500408400346340340248221220220166160068003000000 0x87a46c875464001b4c6c83486c3344001b40880238001a3487f13887e13487d038001834000b54001c5e001c5d87b35987a3516b834d6953496b73456c8341000a4d001a49000a45001a4184d14d87914987814585014100185d00185500184d001849001845001841000b5c001834874258000a54008058001c5e001c5d6b835d6993596b73556c3351876349875341000a5d001a59000a55001a5187315d85215984b15587215100185d00185900185500185100184d00184580203a00183600181e17b01200805884d35c001b58870354001b5086f258001a5486e05800185485824884924400194c85214886c14400194086a36c001b6884b364001b6085713884813400186c86906006434486715c86615400194c850148865144001940001b4c00b34805f344001b408561488471448630380018346f314400181c0bf010 12 4095 5 31 11 2047 24 16777215
def cc_2_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4076802c815900b201600ac005800b0015616a01d400a605343260149069004ec69d8039837202dc11b0136005a24173c2808481011000040000000 0x89a04c89704489f03c89604489d02c89b03c89a03489803c8970340e002c8960240f701c00183c0008340ea01c89303c0008148a014c89e1440df13c89c13410612c14306c89905c89505489404c00184489202c01201c001954001854001a6c001a6400196400186c89004c0018443c203c00081400195e00195d00195588e15263714a00194600193e00193200192e17d1220018560018556c304e63504a76904669904200183e00083a00083600183212e02e01502a20c02610802200181e88e01d00083800083400182400181400184600184500082a4120263c203c00081400195600195500093a00093600185e00185d7c704a88c04688b03e88a03d88903c8880353c603288702e1060220018160018150008149b745f9b545b9b34579af453001b5f9ae35b001b579ad353001b4f9a734b001b479a23439a025f99e25b99c25799b25399724f99324b98a24798624398123f001a3b001a3797b23300195f00195d88f15b88615a00195797115600195500194f80314b0019476e314300193f00193b56c13a00193740d13600193300192f31112b00192717c12300185f00185e00185d97004f96404e96004b7b604a95f04795504694c04367b04294b03f93203e92803d8ee03c00183b00083a0018370008368e50358cf0348cc0333bb0328c902f8ba02e8b102b2c402a8ae0278a20268910230da02288f01f88d01e88601d71c3546c603487b46c876464001b4c699348695344001b4088303800183471f36c 15 32767 7 127 11 2047 24 16777215
def cc_2_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80c61c03be187c8037c27827427407407406c45a95a05a05055005005004464213e23e03c13c03c03a10b80a0005000 0x182400195c56f03802901800184c8c825e8c72528c624a8c324600195e23b15a11a1560019528c214e8c114a8bf1468be1428bd13e00093a0009368bc13213412e0df12d88705a8bb05656e03a40e03631202910a02100181d12c0190018151080112fa05c89f0348b501c8a103c8b401c89d0248b301c00183c0008348b503c8b40348b302c0008148b914c8b81448b713c2c81342f906c8b604c0018448b202c13401c8b004c8af0440e103c2c802889c020093458001c50000a4c8ab24000184c0a3040228124042028001824000948228140001a5e23b25a11a256001a528ad24e8ac24a8aa2468a92428a823e000a3a000a368a72328a615e8a51528a414a8a31462c812e01212d00182d0150290018251160212d401917e01114405c89b04c8980448a103489301c 12 4095 5 31 11 2047 24 16777215
def cc_2_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa04f1a7812c49604b025812c09604b025812c0960451a28076834198088104002000a184822010e087003801420808400200004 0x8e1238000a348e01388df1348de0380018348dc248000a448b40480018448d54588d4450000a4c8d324000184c8d20408e434f8e334b8e23478dd343000a4f000a4b000a47000a43000a3f000a3b000a37000a338db14f8da14b8d91478d81438d713f8d613b8d11378d013300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300082f00082b00082700082300181f00181b00181700181300185c0008343c201c3bd03c00081400196c3c314c0019443c612c00186c8ce04c8cd02c00081c8cb04c8ca0448b70380df0301ff02488701c8b30480009240621248c54508c4040062138093458000a4c8c024000184c 13 8191 6 63 11 2047 24 16777215
def cc_2_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xda06d03681a05d006803305941c80e402d15584aa0d4065932033571a00d006413201900c806402a200540000000000000000000 0xd5c8fd2a91e20e23f00c000c14001a511f2090007a2000d38001e9c784d363e91cc7c2318f729a0015140069c800d318f607b1ea0d4006ae0005340018b8003151390222710448f22531e24840062680044a52008c9ca11538c2200042600084a0035500062a1e081c92669f24ad2e491a3c8fb4361449ec3a92c00723800e4391c47f22e8ee4591bc89a3391129f22052e43ca3c8714390d27f2184ee4189bc8293390225f1fe4ae3f893c7d92300189e00313624025c4484a00188f1e811800622c6704300187f0080ec0061bb7203300185f1e60ae3c015000c2740f04d1de08c0060f98981b00182e2fe04e3b01e47483c8e80591ce0923780e000d5d8882b4003558006aa80053a000a6c0031780062ec7684e8eb0951d411a39821000c3e8ce07a7800f23281745c02a8af04d13c0880060f44401d 13 8191 6 63 10 1023 23 8388607
def cc_2_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8f8eae8e8e8e8beb8b8b1a2a07d78716260606060606060363030291a181803 0x91e13891d134001a5c91b25491a128919124918028001824915044914028001824001a489122448f60548b50480018448f504489301800181490b45890a45090924c90824000184c90704090404490302800182490114c9001448f2038 8 255 3 7 11 2047 24 16777215
def cc_2_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xe20ef0b703ac3d606b0328d940ca06113003743616b001704a84540270d3809c04e022145ae2c012108044002001000704380007 0xec9201d40280018492081100911a49e0280018492745723f4aa0099343c90712720600060a49b94c9362880484f15c81c009a300008a80010e00021a000f5e61d6b4003d5a529a9000f4e947694003d1a515a1000e5e000cb4001958007294a124e93f49527c91a4f521000e3e3c347b2764f40069c800d359382631504b64d494c9a1258bc24200317622c2d000c560018aa0030f40021d000c395700700010d80061aa078340018620010b64cc15000c293c805000109800212800c219310b8003131470aa000c5c000868001071fc02e474834927038d9e1723b01a49582c92a049240070006aec4515a9302ac0035564bc9d2089360018bc0031740062e49704e92d09525811a4a421000c3600186a0010d232c1745c82a8b004d14008a2400f44501d88903924e1200062247d0548f90880038e248d1a4911389212691f01524801c000c34 13 8191 6 63 10 1023 23 8388607
def cc_2_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41b40b02ae1ae0ac1ac0aa1a8171c7006a36626226205a45a05243cb28a2042002001651410e30e00e0083080080004 0xb4895d13494e03800182409d14409d340001b40001c5e77345a6b7456001c5295e35e95c3527c334e63334d000a4d93f249000a4595b24195a14d8c11498aa14595914195813d95713588c05a95605600184d6350490018456a90417cc0396e503157402a41602695404c95002494e01c00183c00083492b03c8e803468704c95004492a03c8e703494e04492003c8de03400081469415c95315492914c8e61446ce06c95204c00184495103c94f03494d02c63301c57314841114456d13800093400186c0018480018443c304000083488b01c000a340018543bd02800182494925c91b2543a52349480280018249150443b22349460280018243a5238944138943134001a5c9411289401243b5028 12 4095 5 31 11 2047 24 16777215
def cc_2_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xe62e03de1c8bc61c41c21ba4b81b23b01ac2ac07d87257207206e26e06c16c06c06826616605c52d82a12432020ca006 0x93903c02901401303c00083402b01c00093498026c97f26457514897e12800192493804c0008448bc02c97d02897c0240230208fa02c00182c8f901c9792389781340018348f802c00182c9762480018448f602c8f502c93102c001824001c5e88e45d97a349977341000a5d000a55001a49001a4197514d97414500185e97305d97205c00184e00184d7c503a95603600182e93002d8f402c0018250018228bb01e10401296305869405076404492e03c8ed034000b4496e13406434496a45096904006414c093458000a4c96624000184c17204096f45e96d452001b5e77335a6b7356001b526c834e69434d000a3d96c239000a3593d23196b14d9681458ad13d9671399651358be1318050496a104100183d6bd03900183569903195404400183c0008347bf01c92703c00081496315c7c315492d14c8eb1447c712c7ef06c96204c00184496102c6c801c69505c7c304895304092c03c8ea03488c01c 12 4095 5 31 11 2047 24 16777215
def cc_2_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xce3ce0c64b2ab20ac3ac09c89c09449408488027657607226856046005843903803423402862611e41a2162068022001 0x91004c8da04499f02497415499d06c90f03c8d903489212800192490e04c8d80448c703c8a503400182c01202800182413402006404c99a03c00083496b05c9580548ad04c99904899804427e04090d03c8d703499603c00083406202c0ba01c90c04c8d60448c603c8a40348c102c9950289940240b502090b03c8d503496a05c00184490a03c8d40348c502c90803c99003496914c90713c8d21348c412c0a3014093458000a4c90824000184c09d04498c03c000834228024992568991560001b5c98f35000195c98e15098d05c2a50588aa05498b05096804c95704490603c8d10348c302c8a302498903c00083490504c8d00448be02c98802898702406002090402c98515493c03c00083404201402403c000834000a3400182498413800193493b04c0008448a803c98303898203426003000185493a03c8fd03c 12 4095 5 31 11 2047 24 16777215
def cc_2_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xd2019c133806681cd018231c28b30a6600c4118802f835c06b409542a30f3e106828c8118812f04580cac0908a200238106810c0210101a0c0068000 0x6b1549be13c00093400181406b4509c346c9c24609c126c9c02609bf16c0019680019649bd1609bc15c9bb1549ba018001814001c5f001c5e88d45d001b5fa0035d001b5b001b59001b57001b55001b539fc3519fa34f9f634b9f23479ec343001a5f000a5d001a5b001a59001a57000a55001a53001a51001a4f001a4b001a49001a47001a43001a41001a3f001a3b001a37001a3300195f9e915d00195b0019590019570019550019539e51519e114f9dd14b9d91479d71439d113f9cc13b9c41379b913300192f00192b00192700192300185f00185e00185d00184f00184e00184b00184900184397104200184100183f00183b80603a00183700183600183300182f00182e00182b00182700182300182200181f00181e00181b00181700181318001296115800195400185c6c805800185463305096f04c95e04492603c8e403497a1649b604492503c8e30349b406c92403c8e203497915400183c00183492203c8e003497815496e04c95d04492102c8df0249b2348001b449b12489b024497716494d14800194496d05c95c05400184c6330480018446c804091f03c8dd03400196441714456d13800193400186c61d04c0008440018340019648cd13800193400186c94a04c00084400183c00083800083400183000185494903c91b03c94803c3b50143a503c0008343b901c000a349ac36c9ab3649aa13800193494704c00084493f03c9a90389a80343b103091502c9a615494603c0008343a80143b203c000834000a340018249a513800193494504c00084493d03c9a40389a30343a103097615400183c0018349a1358001b549751648b215800195400185c13405800185401205091103c8db0348c802c8a6024 15 32767 7 127 11 2047 24 16777215
def cc_2_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc378d8760d82d9b0693a42819c6709c1f8785e0745d0561503d8d2304c0300c00a8200441000400 0x9e026c9df26001416c0019680019641081609de018001814000b5c001d6c015568001d641325609dc15c9db15000186c9da0609740400018449d816c00181c104010001834001a449d636c001b68001b649d53609d416c9d31609d20380018340019440018449d046c9cf4609ce16c0019680019649cd16000181c0c001009245c00f4549cb248000a4400404800184409235000403000f35c9ca46c001c68001c649c94609c84589c7450001a4c9c624000184c9c5040001944001924 10 1023 4 15 11 2047 24 16777215
def cc_2_79 : Nat → List (Nat × Nat) := unpackCursorV4 0x90022c56a85a41660d98065059405c256c15b016c053214815105440500540048212004704a1f2800a00231425a08041c107000460100001 0x92350001b40000a3c9fe2300040309f845a9f44566b835e69935a6c4356772352001b4e001b4d001a49001a41000a3d001a39000a35001a319cf1499c21419d513d9ff1399fd1359bd13100184d80804a00184600184500183d80803a00183900183600183500183400183100181e1830120018349fb46c00184c7c5040000b449f946c9f846063436c001b68001b6469936097a0509f7038001834000b5c001d6c635568001d646c45609f535c9f435000186c9f30602270409790409780409f136c9f0238001a349ef1389ee1349770509ed03800183400195c23a45e01545a01445611b4529ca34d9eb3499ea3459d5341000a4d001a49000a45001a419e015a9dc1560019460019459d413e9c113200192e00192200184d18204a00184900184600184500184400184100181e00181d001815182012092450000a4c9e72400019400040409df25a9db2569d324e9c0242001a3e001a3211b15e10815a13215623a1529e814e9cd14a9e61469bd14200193e00093a00093600193200192e00192d00182d00182500181d0018190018150018110080109760409e446c9e3248001a449750509e2048001844000924 14 16383 6 63 11 2047 24 16777215
def cc_2_80 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc039607182e300be117c02ec1dd80bb016a1ad405903af075e02b415680ad015806b005600aa05167e2c0450189030815a8d0dcf1b00340400d0000 0xa08024000814a1e13c2ef1342dd064a1d02c10801c001b48a1b34000193c18513018612012e03c2ef028a07020a19238000a340d1038001c58092450000a4ca1624000184c0a704020923c03f02800182420913c00183ca0c03000093ca0b030000950a0c238a0b23011b25e001a5a001a5623a252a1824ea1724aa15246a14242a1323e000a3aa12239000a38000a36a11232a10231a0f230a0e15aa0d1562ef12e01512d35502e00182d012029001825a0a02214102114002035501e2f601918701218c011a0802c00081412d13ca07134115064a0602c01501c00195d88e15a00195600195500193a00193600185e00185d69504e63304a7640466c804200183e8ce03d3c003c00083a0008360018350008340018320e102e01202a1ff02613402200181e88e01da7f45fa7e45ba7d457a79453001b5fa7835b001b57a77353001b4fa7234b001b47a6e343a6c25fa6b25ba6a257a69253a6524fa6224ba5b247a57243a5323f001a3b001a37a4e23300195fa4a15e00195d00195700195588f15388615200194f80e14b80914a0019477211466e614300193f5ac13e00193b0019370019333d113200192f35212e31412b00192718b123184122001857001856001855a4904fa4204ea3f04b7e204aa3e047a38046a340436bb042a3303fa2b03e00183b00083a001837000836a290333c7032a2802fa1f02ea1c02b2ed02aa1a027a09026a0502312a02288f01fa0401e88601d001b4c77245e63545a6344566b84529f935a9f5356001b46001b45000a4d001a49000a45001a41001a39001a319ca14da02149a011459cd1419d01399c313100184d00184900184500184100183d001835 15 32767 7 127 11 2047 24 16777215
def cc_2_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xe06e00de1da2da0da0af6ae0ac1aa1a059279019008e18e08a28a08a05b85434673a63813803803803423212e22c1016 0x7c715800195480b1486c305c7e7048a36040000b503fe0280018246b845e001c5a001c56772452a3d35aa3c3567e734e63534d000a4da30249000a45a3b241a3a14da24149a15145a3914100184d6330490018456cd0417ea0396e7031a3704c0008146c215ca361546a8064a3502c63501c3d214000193c3c61300018640018483cd040000834000a34001a543a2028001824a3235a001b56000a5e001a5a001a56000a52a3124ea3024aa2f246a2e242001a3e3cd23da1312da2d129a2c125a2012100185d00185500183900183100082d0018290008250018213c213c0018340008145ae24c0019643cd14c001944001864a2a02c00081c18913000192c106120a1e03812d03020c02400092409245000184c0610180f0028001824001954a2725aa2625611b15e00195a00195623a152a2514ea2414aa23146a22142a2113e00093a000936a2013210812e12d12d31502913602100181d0de019001815134011 12 4095 5 31 11 2047 24 16777215
def cc_2_82 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc1c82c80b4ab21b20b20a66a41a40a219669419219208e278b7807807805af4e64c14c04c04c04824800fd0c10a1005 0xa701409245000184ca61568a60560001b5ca5f35000195ca5e150a5d05c2aa058a15054a5c050061014a5a128001924a2202ca59028a5802406902003f014001824a56138001934a1303ca55038a5403426203000195400185c20913002b010a5226ca512643d314000192c02c1200008483d0040a2002ca50028a4f02402802088e45e001c5d001b4da4d345001a49001a41a4c149001941001856001855001846a4b04597204400082a00082680c15880a148001944a410586c2050769044000b4409245000184ca4845aa474566b835e001b5a001b5677235269934e6c234d000a3da46239000a35a2e231a1813da45139a44135a2213180d04a80f0497220466ca04100183da4303a68203967c0387220360018356c803135601e18a012a37044000814a4115c7e71547d2064a4002c69901c 12 4095 5 31 11 2047 24 16777215
def cc_2_83 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf13e2784f09e121df53a4722e05c03715f0b85702d14ec9c1129a82503cc708e01c02184007102c00400000 0x146a520006a252405ca3d0a80031318d424000c446990800035b2900b0000c6c6350d0003191a643052384ca3c0894f8d20007a253da48a7a489014520006a24fd8445b22994544e00069a000c64a320980011100061e0004380008680030c00069e1e31300018c80030d0006aa000c5c3b90414ecdb29d5b2000d3c3ba2614600f29d01c5398343b406074405000612538938001a6945c0f29c01c5378343a70614dad60007aa0c2958001aa93b015281894000d24a2707941c0d00061600a828001848210080006b650e9600018d802a1a000632084060a2605941a090006960831209e40481a20529a0a4000d44a180994ce122998221408400ba0200034b03049051202ca640514c60902e010000c44 11 2047 4 15 10 1023 23 8388607
def cc_2_84 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d05360a6c0409a81010201f423e017c00f801f003b067600e60dc4138806b0cd601ac034036800d00190232005818ae055c02b015600a0180e68003 0xa89144001934000b5c00193423b45d01245911a455016451a9f35da9a359a8e355a9e351000a5d001a59000a55001a5100195e00195da9d14ea9c142a9613aa8813600192a00192600185d00185900185500185100181d001815001b5ca9a358a99354001b50001924a97258a9625400195ca95158a94154001950010354a8c158a8a15409335800403009345c010450000a5ca8f25000185c004050a8c450001a4c00184c001b50a8a340a8925000193ca92468a91460001c5ca90458a8e454001c50001a4ca8d240a8b158a8815400184ca8704006545406515ca8516ca8416400195ca83158a82154001950001c5fa0445e001c5dabe35fabd35babc357ab7353001b4f001b4d001b4bab1349001b47aac345001b43001b41001a5f001a5b001a59001a57001a53001a51001a4f000a4d001a4b001a49001a47000a45001a43001a41001a3f001a3b001a37001a33aa915faa815baa7157aa515300194f00194d00194baa0149001947a9b145001943001941a9813fa9313ba86137a8113300192f00192b00192700192300185ba4a05a00185900185700185600185300185100184700184600184500183f00183b00183700183300182f00182b00182a00182700182600182300181f00181b00181700181300195c7c71509f1054 15 32767 7 127 11 2047 24 16777215
def cc_2_85 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe8fc1fa1fa0fa0fa0fa0e2ce20e01e00e00d65ab6a81a61a60a6073a7207205ea5c15a15814884424214013c201e000 0x1c5c633458697454001c50ab6358ab0354abf0480018449b43549b646cab5458aaf454001b5c6c8358636354001b50abb238001a34aba138ab9134ab8038001834000b44093358000a3cab323000183c004030ab645eab545269735e77335a6b73566c8352001b4e001b4d000a3d001a39000a35001a31a9a13dab4139ab2135a8313100184d00184500183d001839001835001831000b5c00183477345d6334596b7455636451001b5e001b5dab034eaaf342000a5d001a59000a55001a51aae15da95159a8e155aad15100185d001859001855001851a4d04a00184600183d00183500182a001826001c5c0124580ff454001c50aab248001a44aa4158a9d154aaa04800184499d15499f46c105044aa3258a9c25400195c134158016154001950aa6018001814001a44001844000924001938093458004040aa425eaa3252a9724aa8b246001a3a001a360ff15e23b15a11a156134152aa214ea9514aaa1146a8314200193e00093a00093600193200192e00192da4c05a00185600183a00183600182d00182500181d001819001815001811 12 4095 5 31 11 2047 24 16777215
def cc_2_86 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd01760aec05d01b8056c0a70d4e009c01320e6404c0198012c0a540c9829203240248049008e091809e893a067400e605c80b9005834a4180688001 0x3702800182400094c00093403103803123c001824ae825eae525aae4256ae3252ae224eadf24aade246add242000a3eada23dadc14aadb14600093a000939000936ada13100092600092500182dad902a001829030028001826001825001824001821ad734c11c134ad6038000a34091134ad2038acc038000a4cacb028000934acc23aacb23600092e00092d03123c000824ad535aad4356ad334ead1342ad024aacf246000a36000a3500093600093500093400092e00092dace03aacd039aca038ac90362660313d514000192c01912000084826604000182402905001c03800195e97e15281514a00194600193e00193200192e02e122ac605ea5005aac505697d052ac404e81204aac30466ea04200183e00083a00083600183200082e00182a00182600082200181e01901d57814801912800192403504c00183c00182cc6a45fc6545bc61457c5a453000b5fc5735bc4635a000b57c3f356c3c353000b4fc3534ec3234b000b47c2f343c1d342c1a25fc1925bc17257c16253c1224fc1124bc0524abfe247bd2246bcf243ae923fac823d000a3b000a3a000a37000a36bca235bc515fbaf15eba815bb9815ab95157b82156b7b153b6e152b6b14fb5b14eb5314bb3d14ab37147b1f146b13143aeb142ae913fad813eac813d00092f00092e00092d00185fa4e05b00185797b05300184f81004b0018476e804300183f00083b5760390008370018333d403100182f31602b00182718d02300181f00181dac701bac2019001817001815ac10130180117c6044 15 32767 7 127 11 2047 24 16777215
def cc_2_87 : Nat → List (Nat × Nat) := unpackCursorV4 0x8407a57817617607607036e16e06a26a06a06436406406406406405c429a2611a61a01a01a01241200c30a10a00a0005 0x2c04ae58013caff2595fc0600060a000538000a895f25500029a576814000a995ec5500029257a15caf32a8003052bbc2e577054aed078038072c4926d88a4ab0f48d61a916c30af58595db0a2b960e56ac18ab582955b022a95fa54abf0a757d94dafa27d5f04f6bdc9757a92d00183b5e406abc40cd78018aec02c0030540060a00d811000c7000192000322000634000a595d40e00061a573a4cae64880840a00061208e23c03f0500030900029a570a5cae04a81228f00e814000c24 12 4095 5 31 10 1023 23 8388607
def cc_2_88 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c2128420180200801e2745d07413a48502400e2380d1340a3280a0280731c025080200080000000 0x163c532c609e58e14cb184880014d00029258eb54afb4b9636952c68b658c964b1729962c4f2c549658a018001828001512c10aa000524b032a9620532c38a6584954af40315de052c24aa584018001829602572be49e57b12caf30315dc052c109d581936 10 1023 4 15 10 1023 23 8388607
def cc_2_89 : Nat → List (Nat × Nat) := unpackCursorV4 0x9406d46c06a16a06626605495405404e34e04e04c14824614604604414404404404214014003e13e03c13c03a13a001d 0xb5235ab51356b5034eb4f342b4e24db4d245b4915eb4615ab45156b44152b43146b2f145b4213eb4113db4012eb3f12d00181db3e019001815021011b3a244000a4cb3a230000b5cb3c350b3b340000a58b39254b38248afc15cb2f148b1b140b36248b35048001844b32250000a340a013400094cb2d35009124c000a4cb2624c00094cb2214cb3445eb3345ab31456b30452b2f34eb1534db2e25ab2c256b2824e000a4dadf249000a45b2b242b2a241b29240b2823eb27239b25232b2423109414d000949090145000941b23139b2113100184d812049001845b20041 12 4095 5 31 11 2047 24 16777215
def cc_2_90 : Nat → List (Nat × Nat) := unpackCursorV4 0x8408218204db4824614604604033c23442862422402212011e11c11a11a01a01241201200c30c00c00a1062041021001 0x3265b535eb696b56d0d5ad95a95aa34eafb69b6c8926d8d2080063db624720018d6b7518db094ab602936ba51ad7ca084a13db5e2740014e40029c5ae93609026a0014c40061edae03900186add40c4002a65ac13cb1c2896b09100029a5ab838000c88001492c04ae58495401c030003052d69aa5aca5cb2f4a96ac532d549e5aa12cb4c2b96964d2c989a048934b22288001530006225a6258b4b491694120006225a412cb47030003050245200588280018480014d0002a2000524 12 4095 5 31 10 1023 23 8388607
def cc_2_91 : Nat → List (Nat × Nat) := unpackCursorV4 0xe05b8751605bc3782e0d63a83502a05029c338260cc05a0a85409692c0504a0140280218400610c010410801 0x29a5bf838000a480520600060a5bb26cb804c96fc532df49e5be12c11c2696f2570471240158480018880015503c014000c24000a68001492de9ad5bc356b772bd6ec576dd4a75a214ab7428d5fa50adcc9f5b913db7125d6e04b40060edb781900182a046046ce92258f244b6d6a0001d32b45a05b6258000c91672912d64ac57d950b432880014e2d9d1c000634000a701404d2d981c000c34000c896204d2c38a2000544 11 2047 5 31 10 1023 23 8388607
def cc_2_92 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09629229209209016946806615a65a05435405404864804614604604604034003e13e03e03e03c13a103c020001000 0xb8c154000924b9415400181402901cba724aba5246ba4156b93155ba214eb4614aba1146b07142ba013eb9f13db9e12eb9d12d00181db9c01ab9b019b9a018b99016001815001814028011b97038ad5368000b64b96358b7716cb93158b8015000095cb8c12cb94018b09354000a34b851440a0134b91038001834b09450000a5cb8c128b8b02800095cb85250000834b9345eb7c45db9235db69359b31355b90351b8f34db8e345000a5dae5259000a55b8d251b8a249b8924111b15d00095911a155000951b88149b87141b8613ab8413600185da50059001855b83051a5104997f041b8115c 12 4095 5 31 11 2047 24 16777215
def cc_2_93 : Nat → List (Nat × Nat) := unpackCursorV4 0x860c109f84f427a03d01d84ec0740ba01c04e007003801a864a32010f046843401a00b0820e0c106002041000800208100080001 0x1844001854bbe028000a54001854bb5048bb104411c35c001834000954bb524800184402b34cbb1138001934bab45eb7645dbc335dbc2355b3434dbc1349bc0345b65341bbf25abbd259bb8256bbc251000a4dbbb24abba249bb9248bb8246000a45ae3241bb7159bb615111b14d00094911a145000941a5205998005100184dbb404abb3049bb2048bb004600184500184497d041b81154baa018000934b8c154000924baa15cb94154bae26cb93264bad14cbac13cbab12cba9018001814ba3124ba614cba3138000934 13 8191 6 63 11 2047 24 16777215
def cc_2_94 : Nat → List (Nat × Nat) := unpackCursorV4 0xa84a80a23a209e29c19c09c09829809618e453e5014e13aa3a03a03a03a020d1e11a21a01a00a80a0062060041040002 0xbe2450be1140bdf120bd4040000b44000a4cbdd23000194cbdb120bd7240bd7340bd513cbd5120bd9450bd824cbd6230bd414cbfd459bfc451bfb34ebd034dbf825abf6256bf324e000a4d000a4c000a45bf2242bf023ebef239bec232beb231be3230ba515ab84156bde14ebdc14db5d13eb5a139b0f132b1d131adb12eacf12dbda04ebd30425790293d6021b1823c000924bd1354b1724c000a44bd023cb5f15cb2115400092cb15128000924b54120bce35a000b56000b4ebcd342000a3eada23d00093ebcc13dbcb13c00092e00092d000839001831001844001854bc9038bc8368bc7358000b54bae168b76160ba4154bc6058001854b01454bc4248b0135cb79244001844 12 4095 5 31 11 2047 24 16777215
def cc_2_95 : Nat → List (Nat × Nat) := unpackCursorV4 0xab682912318c23084a1080600801b560d80589425014048911440e3380d1340d03403a0842008002 0xc04568c03560000b5cb3c350c02340bfb248bd1240acf23cc0015cb4d148b0d14000185cbff050bf525cbea240bf425cbe9240be215cbd9050b5823cbfa24cbf9028bf7250bf5458bf4450b3a23c00184cbd8040000a4cb3a230be114cbf124cb3a23c000a4cb3a23cbee24cbed028000b4cbe824cbe014cbd7040be8340bea349be9341be723ebe623dbdf13ebdd13dbdb03ebd6032be502abe4026be0130be0340bd5030 10 1023 4 15 11 2047 24 16777215
def cc_2_96 : Nat → List (Nat × Nat) := unpackCursorV4 0xe43abda81a809e58e88c18637687227206c35e74aa4a04a04624604414403e33e03a23a03a0099080080061060003000 0x1ce23cbe428983e0930b1ad615b56000e9c001d3705526e0524abec48d804916f8d22568a3dc2a4758528db09d1adb694db4f29564a51aceca2d6893db4f27584c4dacf09ad94934000a5c0014b70881d610839c2007183c0d8ea818800644bc76b0001d53070aa60d8580018a975a930003225db96cb882c80014b2eac94000524b7c240238962b55b4000764c182d96fc930003225db16cb872c80014b2df094000524bab241674913050a2000740c144801228c3055a800074cad1681672912d38ac589150c132897f6d52b41a65ab24c000c896c0572c8caa00052cb54250001492c549060834cc0f0717dc8d2ce9225f8a34c0b0716b09130241c60735ac0d6ad818d3b029a159ca46bfb48b8108f40031d000636c0746b74e56ae18ab5b094eb6c29b670516c44a156e13ead027a0014b6c4495603126000a4a0014915e81c9eb831c01298001d1000326600a30 12 4095 5 31 10 1023 23 8388607
def cc_2_97 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e29e08c98c08c08828808047e15935235203ea3e03c122d2202201e21e01a2162160141102100100100084080004000 0x11c1343c9038c3e34cb7d238c3d234bbc16cb89164ae313cb7c138b8d134bab13000093cc3a03000092e00092d00182ec38022000a34000b5ac3b356c3434e000b4dc0c24abf0246000a3d000a3a000a36c39235c37234b5014ab28146000936c3613500092e00092d001839000831b3a24409113439c038c3434cbef254b55238c33234b6415cb27154adf13cb54138b62134b15130000a38000c5cbeb254000a48b16238c31234b6315cb24154add13cb15138b2a134b54130c30038001834c2e134c2d038b3a244c25038b3a344c24028c2813cc23028c1f024be5244c25238c24234c23134c0b23abed23600092e00092d 12 4095 5 31 11 2047 24 16777215
def cc_2_98 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc06e03605b00c456202f874cca60510a8033c19e04e066053009804c024871838c03c29e00e823501a00b865c02a11500a02014 0xa340a0134c60348000b44c5f248c5e244b6514cc5d148c5c144afd140c5b048001844000a38bbe15cb8b154000c64000a48bac238c59234bbd16cb8a164ae513cbab138bba134b7c130c58038001834c10248c56234c4f038c4e028c5213cc4d028c48024c4f238c4e234c4d13400195c001924000854c0f23abf9236bc914db9714500092e00092d00184d4e70458f101dc4a0153c923cc48024000b56000b55c5534ec2c342c0e24abf8246ad523dc5423ac53236c51235bbf15ebc815db96155b7a152b5214ab2e146ad513db7a13ac50136bc7135bb913400092e00092d00185d001855c4c03ac4b039c49038c470363d003100181d001815bf7244b2d134c45038000954c43058c41058000c5ec3e45d000b59c44351c4225d000a55c0d23abf623600095ec4015dbb814eb78142b5113ab2c13600092e00092d00085900185100181d001815 13 8191 6 63 11 2047 24 16777215
def cc_2_99 : Nat → List (Nat × Nat) := unpackCursorV4 0x890302220403f827f00fe01f80be817c02f801f00378d6f00dc049649280220644007c18f8017102c045408a80140218202c085800a0204200408001 0xc2823cc81358c80350000b4cc7f348000b44add340c7e248000a44adc24cc7c14c091230000a4c000b4cc7a568c79560000b5cadf358000b54c78350c77348c76340000a5cc75250adb13c00185cc74050c7214ccb845fcb645bcb2457cac453000b5f000b5e000b5bca535a000b57000b56000b53ca0352000b4f000b4e000b4bc9934a000b47000b46000b43c92342000a5f000a5b000a57000a53000a4f000a4b000a47000a43000a3f000a3e000a3dc8c15fc8a15bc85157c82153c7d14fc7b14bc73147c7114300093f00093ead813d00092f00092e00092b000929000923000922bca12100185f00185b00185700185300184f00184b00184700184300083f00183d00083b00083900083700083500083300183100082f00082b00082700082300181f00181b001817001813bc415cb36134c6f038b0115cc6d018001814c6e358000b54bc316cb8f164b3415cc6c158c6b154b44150000924000a3cc2e230000b4cc2c340c69248c68244b6914cc67148c66144b07140b32134b09154000b6cc64360c6316cb46168b31164c62160bc215cb8e154b67134000924 15 32767 7 127 11 2047 24 16777215
def cc_2_100 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa5aa0a81a80a807987807807807807806c63d83823423213203201ea1e01c11c01a11a0181069060060022020001000 0x11ad2400064422929193e1200062264e924000e9a001d172792f64e25ac9b4ad93494800323000645000c7c0018e80031b000632c8129b8ee5140029f000532adf25a4484a71fc9291292100185a0030a400612800c2146b4780018d08a49464a924c94050003090003a6800745c984bd92e96b2592b649a52000c9c0019340031f00063a000c6c0018cb200a6e3b145000a7379a4c6b7496912929c7824a44848400616800c2900184a003084003aa000c54000ca800315047118648b68c906c0001d7323dac000754ae36a191c9600032a6468580018a99165300032e62923c000ed95cada0003b2644b60c886b190ed4000336643260c842a190899320ca6000644 12 4095 5 31 10 1023 23 8388607
def cc_2_101 : Nat → List (Nat × Nat) := unpackCursorV4 0xff0dfe034575a9c62a6c4017822f00580cb0015c0ab80510c9e093c027804d049a01046200140007a0cf401d0339023a707400d821b00340400d0000 0xcc2458cc1450000a4ccc024000184ccbf040ce134fce034bcdb347cd6343000a4f000a4bcd124a000a47000a46000a43000a3f000a3e000a3b000a37000a33ccd232cca14fcc914bcc8147cc6143cc513fcc313bcbe137cbd13300092f00092e00092b00092700092300092200184f00184b00184700184300183f00183b00183700183300082f00082b00082700082300181f00181b001817001813c3e35a000b56000b4ec34342bd024ab39246ada23d000a3a000a36000a35b7715eb7c15aba4156bab152afc14eb1514ab43146b5414200093eada13d00092e00092d00083900183100181d001819001815001811d6945fd6745bd62457d5c453000b5f000b5bd5535a000b57000b56000b53000b4f000b4e000b4b000b47000b43d4d342d4a25fd4825bd47257d43253d4124fd3e24bd38247d36243000a3f000a3ed2a23d000a37000a35000a33000a3200095fd2415e00095b00095a000957d1f15600095300095200094fd1214e00094dcf714c00094b00094a000947ce3146000945cbc14400094300094200093700093600093500092fcbb12e00092d00185f00185b00185700185300184f00184b00184700184300083f00083b00083900083700083300183100182f00182b00182700182300081f00081d00081b001819000817001815000813000811000b5ccb9358000b54c9a350cab368ca4360000b4ccb7348000b44c97340c9d258000b6cc9c368000b64cb5360cb416ccb316046b230229120caa258c95230ca9368ca3360000b4ccb1348000b44c93340cb0248000a44caf148cae144cad048001844000a44000b44caa14400184446b238229138ca8134000c58cab459ca9451000b5d000b55000a56000a55ca724ec9c24aca6246c97242000a3e000a3a000a36000a32c9115dc88155000939bce131ae512d23a129c8f12523b12100185d00185500182d001829001825001821000a44001844000c50ca4459ca3451000b5d000b55000a5e000a5dca224ec9a24aca1246c93242000a3e000a3a000a36000a32c9015dc87155ae312d23b129c8912523a12100185d00185500182d001829001825001821 15 32767 7 127 11 2047 24 16777215
def cc_2_102 : Nat → List (Nat × Nat) := unpackCursorV4 0x94250941f67c1f07c1f061d805c5705c0da340d0340761c0700d0300c03004810040010000000000 0x65ccdf4a19bc573374a8000c5ccdc0a19a89633691c000634cd92719b04d335c1c000c340018699aad27351a0800646000c8b9a68fb34119000c4d00188b9a40a80061366824accf48c0018f80031ee6702a00184d9989200032266584800188998e4f00029a66213c 10 1023 4 15 10 1023 23 8388607
def cc_2_103 : Nat → List (Nat × Nat) := unpackCursorV4 0x8501fc67f01fc07f01fc07a154a8510540150013044c01186430d0814200f843e00f803818dc13700d033304c42310016c05000c2000c000 0xd01458d00450000a4ccff24000184ccfe040cfc15ccfb154cfa13ccf9018001814d1134fd1034bd0f347d0a343000a4f000a4b000a47000a43000a3f000a3b000a37000a33d0714fd0614bd05147d04143d0313fd0213bcfd137cf813300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300082f00082b00082700082300181f00181b001817001813000a44000b44000a5cb4815000185ccf4050000b44ce925846b2380a0134cf2038001834000b48ce2248000a44cd0230000b50cdf250cde15ccee150cda238000a34cec138cd8134ceb038001834001834ce9450ce824ccd0230000a4c00094ccc413ccf645ecf545acf3456cf1452cf035ecef35aced356cea352000b4e000b4dce725a000a56000a4e000a4d000a4c000a49000a45ce6242000a41000a3e000a3d000a39000a35ce6232000a31ccd23009414db15149090145b40141cc513dce5139cbe135ce413100092e00092200184d00184900184500184100183d001839001835001831ce2248000a44cd5258000a3ccd0230 14 16383 6 63 11 2047 24 16777215
def cc_2_104 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00ec1ec0ec0d85d41d40d01d00b86b80b022a2280280280280280280280106100100004000000000000000000000000 0xb44000b44d0e238d0c134d1b038001834000b48000b5046b238000a34aff1380a0134d16038001834000944cfa13cd1e45ed1d45ad1c456d1a452d1935ed1835ad17356d15352000b4e000b4d000a4d000a49000a45000a41000a3d000a39000a35000a31d0314dd14149cfd145d1314109413daf7139090135b5413100184d00184900184500184100183d001839001835001831d0e238000a34d0d138d0c134d0b038001834d09248000a44d08048001844 12 4095 6 63 11 2047 24 16777215
def cc_2_105 : Nat → List (Nat × Nat) := unpackCursorV4 0xee9ea2e62e22de2da2c4bc21b28b20b20ac3ac0ac0ac0a82a42a40a219a477276076074174072139d380323301300018 0xd1425cce5254bd023cd3f14c00094400092cb15128af7124000920d0115ccc2154d0015ccc1154cff14ccc0144c1414cb3a12ccfe14ccbf144d3d568d3c560000b5cd3b350d3a340c1315ccfd14ccbe144b3912c00185cd39050cfa14cd1325cce4254d3714c00094400092cb54128b40124000920d3534cc52134d34038c28134d30038d2d028001824d2d13400093d00093503112e00092dd3335ad32356d3134ed2f342000a36000a3500094d000945d2e136000935bcb134ada12e00092dd2c03a001839d2b038001836001831000a44000954000c5e000c5dcf634dd29349d28345d15341000a5dd2725a000a56000a55000a4dd2724a000a49000a46000a45000a44000a41d26159d2515111b14db7114911a145bab14100185d00185500184d00184900184500184146b238ba31380a013400095c000c5e000c5dd2335dd18359cf3355d22351000a5d000a59000a55000a51000a4d000a4511b15db7c15911a155b9e151d21149d2014100185d00185900185500185100184d001845 12 4095 5 31 11 2047 24 16777215
def cc_2_106 : Nat → List (Nat × Nat) := unpackCursorV4 0x861c209e18ee1760bb01d42e816c42969480a024f0a70530496147218d8bc45a226393007142c61600b0050412b0808118080002 0x74446b4701404d346ca6675944d61690001d13581246afa44d1a2b99d4553454a6000548d5e28800150357424000c44ce82682384f3348a2000444000a7a0014d4f249700052d00189a0011140020eeab815000eac001d5756da76a9b42d3347bab48d749caf000552000a9a00152b39ca3000545cd1289ab24d80029ae1f12e000a5a0031740062aeac03a001873aac0e00061b000c3100083a003057340a26aa038ccf2681224f0003a2000c24cce2880014f40029a9ce12e000a5baa6d6b549ab00074e000e9ba849374e922e97a3dd5146a001534002a5673146000a8b99a5135409b000535c3425c0014b753c1d000c39d4e0700030d800618e8494cccc289a1053332ca26a6358000ea983055341ca6665144d4b0b000315349936690a64d064b9992953524a6000544000a596f84a2dc492000520d336d0001d935192860e16cd0529999051331ca26a2838d466c9a4a9b34813268225ccc64a9a88530002a200052cbab25173c49000290600944d426a0001d334bda068195ccc52a9800513310a26a0038 13 8191 5 31 10 1023 23 8388607
def cc_2_107 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4016802c025800b0016002c005800b0016002c005800a90f5202a00c028790e553ca80140227023e207410a88140226044410801061408080810002 0xd7e248000a44d7d148001944d76458d75450000a4cd7424000194cd73140d71030d71144d8634fd8534bd84347d7f343000a4f001a4b000a47001a43000a3f001a3b000a37001a3300194f00194b00194700194300193f00193b00193700193300192f00092b000927001923d7c04fd7b04bd7a047d79043d7803fd7703bd72037d7003300182f00082b00082700182300181f00181b00081700181326634c25713800193426a04c00183c001824ad901cedd45fed745bed3457eca453000b5fec635b000b57ec4353000b4fec234b000b47ebe343ebd25feb425eead25be9825ae97257e8a256e85253e77252e7624fe6a24ee6324be4824ae47247e38246e33243e24242ae923fcbb23eac823de1e15fe1d15be19157e18153e1414fe1314be0a14ae00147de6146de414300093b00093ad2a139000937000936ae9133ac813100092700092600092500185fa5305b00185798105300184f81604b0018476eb04300183f00083b00083700183300182f00182dde302bdd302adce029d9b028001827d87026001825d6f024d6e02325602100181f31701b00181718e013ce2144d6c038000b48d6b358000b54cf615c000958d6a154000950d1e14ccf0144000b44000a3c000b4cd53340d1d15ccef154d1814c000948d68144000940cdf144cde134cee244b48124000b50000b6cd66360d6526cd64260d6316c000968cf3164000960d1c14cced144d0e14ccda144cec244aff124d0c14ccd8144 15 32767 7 127 11 2047 24 16777215
def cc_2_108 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40541a982a6a5202901480a404c1a60130090244122011008803c21e00f007413a01d00d841950c006003001800c00600300006 0x36802e6cf854d9e0780010d199c16000424001859b9ad3f731a5ee5b47dc568600193f70d25800647dc04860018ff6f51d800637dbb467b7053f6dca5eda947db4287b644ff6c49ded6137dab2675b24bc00295e95929000a4f5d448eb2890ed504fda9097b5011f69021ed183fda2077b420df6741981902f00085600109f67011800c1f00083693405c12009ecc94cd98289b2e4b35f89e6ca12cd890880010d3644ae6c8154d74279b1e4b36309600044cd89079b3457b658ad6ca956d932a5b2453b638a56c6946d8b2840034fab249e800d2ead925a0604b3628256c40460008740030e40021b56483100082c00105760d1c000634d822700034d36041c6c0034 13 8191 6 63 10 1023 23 8388607
def cc_2_109 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0c2c0b2b0b09490908280807269686868683730303029212019030000000000 0xdbf128dbe1240b1028dbc024dba248000a44001848db9044000a5cdb6250db3238000a34acc230db0458daf450000a4cdae240acb120dad04c001840da7040da602cda6044da7154da503c000834 8 255 3 7 11 2047 24 16777215
def cc_2_110 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00550ea03500a804f167813429a04b0a484cd6640b009782b811520a005002801400a0050028014004182000820400200004000 0xdba479b8249365c12000534ddb4b9bb49536b91e6df124d8c049b668f363c1256623cdd6248001532b2c966f125eddf4b5bbc95b775296ee24edd9495bb091b75d2157523eace47b5948f3754a56ea146000a75a584e40029b567131000a4c00149400613000c2500184807e120108284c28400370700741000071cd66a31001abd4ac568006ab4c2152001a9d032528006a3378142001a7c0014e80029b000d32001a5c4d04a800693024122dd20bd4aa16b7442b4c1852dd009d03012b73c2337684200187c0010e80021b000c3200185c0010a800213000c2200183c4ae0777291c000634dc9271b904d371c1c6e30340f0051b88093708946e0924 13 8191 6 63 10 1023 23 8388607
def cc_2_111 : Nat → List (Nat × Nat) := unpackCursorV4 0x8238208207c37a17627227206e26e06e06e06e06266206015e15e05c15a15a05a05a05431fb1c1125085080080080004 0xdfc25cdf315cdea050dfc45000094cde9040df224c000a4c00094c000a4cb3a23cca814cdf713cdf4458df345000094cdf214000184cde8040df024cd8901400094c00184cdea450de924cde814cdff459dfe451dfd34eadc34ddfb24e000a4d000a45dfa242df9239df8231df615adf5156df114e00094d00094c000945dec142def13edee13dded135dec132b3912eacf12ddeb04ede7042dd401ad88016d71024de5254c7c134adc12cdab038d70034acd34c00193c001934257130001834de124cde0244db623cd94024 12 4095 5 31 11 2047 24 16777215
def cc_2_112 : Nat → List (Nat × Nat) := unpackCursorV4 0xb6cb03ac2ac0aa196a9038c28a18a074b6a56a06a066266064162160160044e4023843043003002c22c0282242031001 0xe23358000b54e2226ce20264000a5cae5258000a54ae3250e1f058001854db8028d7c024c83134db7038d7b034000a34db6038000c50000b6ce1c360000a6cae5268000a64ae3260e1b25ce1a254db5028d7a024c8b134db4038d79034000a34db3038000b44e17348000b44e1625ce15254000a4cadf248000a44add240adb144db2028d78024dfd254ad0240c72134db1038d77034e1224ce11124000934df0124dd6018e1025ae0f256e0e24ee0d242bd023ead023dadb146dfd14500093a000936e0c126e0b125dd502ad8a026db0028d76024e0625ce03254daf028d75024e0534c000a34dae038d74034e06450e05240e03350000b40001828001824e09568e08560000b5ce07350000a5cadf258000a54add250e0424ce02244dfd148de5140acf13000185ce01050dac028d72024df415c 12 4095 5 31 11 2047 24 16777215
def cc_2_113 : Nat → List (Nat × Nat) := unpackCursorV4 0xb02b00ac2aa1aa0aa07b87a07817617035ca5c05c05635605604e44c14824614604224203e23c1116084061060041002 0xe40238e3f134e3d25c000a4c000a4ce4645ee4545ae44456e42452e4135ee3e352e3c34eadf34d000a4db15249000a45b42241e3b239e3a23100094d225149000945224141e1513de0213500184d818049001845e39041e3724c000928ad223c001828001824e2c35ce36354ad134ce1724cadf23ce35124dd7038d8b034e34028001824ae724ce31028001824b6723cc95124e2e028001824000a44000a34e2902800092ce2923c001824d30129ad212103712ce3225ee3025ae2f256e2d252ae224ee2c24db6223ee2b23de0d14adec146d2f139ad1131e2a126c7812500182de2802ae27029e26028e2502600182500182425a021e21354000a34dba038d7e034000c54e21248001828001824 12 4095 5 31 11 2047 24 16777215
def cc_2_114 : Nat → List (Nat × Nat) := unpackCursorV4 0xfcdf83b2760ec1b93706e0c8b902f1de0bc1782f0545a81502a0540a81310fb8e81c0304600c004a00400000 0x570254ae64896648f32749272f8280018495c297395d1e729028e4b0495c2972cd91e72d028001849cb0d7395daa000634e51071c940d3954ae00052ce50031ca69739492a728a3ce50248003093930ae725954e4a2780744b39892f730a5de604b9cbc96b9752b72e255e5b4a9cb294ab792371e245b2a47dcac8f6ca51e72a126c7f24a0030b793c15727029e4d051c9209800612800c2425c0435c49738f12471b240adc2b00015537b4a26ec028d8d0495ccd12d2d1c000634229271c860e00061a573348 11 2047 5 31 10 1023 23 8388607
def cc_2_115 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40d40ce3ce0ce0ce0ca2a539299209019008e18c18c08067e17a27a07a03df3633602e42a22622220cb0c0006000000 0xe7e23ce7d124001824e7913c03f12cae825ee8425de8324ee5924ae82246e2d242bba23ee8123dbb923ce7f126c8912500182de7c02ae7b029e7a028e78026001825001824260021e69258e2c250ade244ad323cdee154adc148000944ddc028d92024ae7344000934ae7350b00238000a34229138000934e70038001834000944000a44000944e7545ee74452e7335ee7235ae71356e6f352add34ee2c34de6e249e6d241000a3dafa239000a35b54231e1614de0e14adef146e0414500093de0e13a225139e6c136000935000934224131d31129ad312100183de6b0390018356ed031e6825ce37244e0523ce6824ce3d244ddb028d91024dda028d90024000928dbe028001828001824e6935ce3c354e6726ce66264e0724cadd23ce65124dd9038d8e034e64028001824ae0254e3d244e5823ce55124e53028e4c024 12 4095 5 31 11 2047 24 16777215
def cc_2_116 : Nat → List (Nat × Nat) := unpackCursorV4 0xca4ca0c62c60c60c038da8068007c27a17a07247017007006c26a16a068131c3002c22632221090c20c00c0063060003 0xea124cea0244e9f23c001824d34129ad6121e9b14ce9a14404212cae4256e95255eac24eeab24dea924ce5e24aea8246ea7245ea6244e30242b8d23eea423de1014adf6146d33139ad5131ea2126c8f12500182de9e02ae9d029e9c028e99026001825001824262021ae826ce95258e88250ad423cdde028d95024000a5ce9624cae0454000a34229138e93038001834ae035ce90238e8f134000a5c000834e9545eae545de9435de72359e44355e92351e91349e8e341000a5db7c259000a55ba0251e8d249e8c24100095d23b15900095523a151e2014de1a145e0f13adf5136d32129ad412100185da55059001855e8b051e8925ce2123ce8025c000928dc1028001828001824e8436ce88364e2324cae523ce87124ddd038d93034e86028001824000a54e80124000a34e7e028e79024e8015c00092ce7d018 12 4095 5 31 11 2047 24 16777215
def cc_2_117 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0e9659609609229209019008c28c05d85825804e54a24814232ac2431861801041000a30a00a0043040002000000000 0xe6d35ce3a354c3434cadf23cb54238b42234add230df8154ec1128e35124dbb038001834ebf028001824eb3268e84260ae4254de2028d9a024ae1354ebb134ae1450000a54e80124ae345ee8445debc359eba351e4634deb9349eb8345e6f341eb7259eb6251000a4db73249000a45bab241e2215de1b15500094d23b14900094523a14100184deb5049001845983041e89254eb224ceb225ce96254ad723cde1028d99024de0028d98024000928ad623c001828001824eb336ce95364ad534ceb125ceb0254e1c24cae323ceaf124ddf038d96034eae028001824e12148df7144ca8134e96254ae6244ea523cea3124ea1028e9b024e1213aeaa136d35129ad7121ae724cea0028e9a024ea534c000a34e9f038ea314c00092c 12 4095 5 31 11 2047 24 16777215
def cc_2_118 : Nat → List (Nat × Nat) := unpackCursorV4 0xe20d28d20ca4ca0ca0c81b4ab40b40b02a469a59a09248a48627a67a076257056056050336d34120a1c206b060060003 0x72325cedf4b1dbc9539652873aa4ce41489b9a0a361812570254c2e479db80a00061200053cebc4d9d229939c92676da48eda489c60903b64a476c144dcc051b0a093b5414000c24ed64d9cbc9a39113276a260dcb051b08093a41aa720344b00469b940e360c1a570a5cae7499da20a000612000634229271b8e0e00061a6e4828d81049d76573a3caa71f944000a79b900636000a6e3828ecc049da4d20003a275d26ce8e4c9ce89738f92a737a4ced0491d9e9138b520767148ecd289d96120006226e2828d7f0487928f03c014764024eb76d9d1ad930f9a6571a3cb7c4716e68d2b9518764928eaf249b860e00061a763828001849b840a3ad9b6746364ae54797568e2e811a571a30ec5251d0e4937001c000c34000a89b7e0a39b9ae71db54add47962a8e2be91a56fa30df92a9d864a3994926de8380018687388f02c414760024 12 4095 5 31 10 1023 23 8388607
def cc_2_119 : Nat → List (Nat × Nat) := unpackCursorV4 0xad015806ac0c99892032402440c88091012006400480085170015fc0be037b02f601e412f9a5c06b801641ac805900ae095c02a824c1207240c00003 0x94c0004923c14969e084acef524e781126bbf4915df8484adc23e5e81193c04579e002b4eff15677f0a90240519dfa28ab4213e00049d00024d962a26422412e77e096800607415a032001815038008bbd8530452248ef613477d1233be4915df02b4ef715677a8a73bd0535de627cb11132112893089049400124836415c42a89e030c4b1de005000182477480a3bc04b009824000182403082415f80e0038050a5a15a4dd0ab2168538c7428457d13a21e09b0de44b80e2244eee05e52c82d3bb41593100a401104e000c250006118016084eec03e00041d00020d87b20640af02e000c1500060980e00440c301e02600e813c4b0003038ee801077302a00060d1dd203804e01877300a013406000302804c1287740923b9c1b1dca0c80cb05c7720263b8c110cd007800182c800a2fbff916dff88aeff64537f89afbfa0d6dfc86aefe13537ef9a7bf74d2dfb668efd73437e892fbf3c96df9a4aefcb25379b927bcb0935e0c496ef224a7e1923bea4919f2448ade423f69b11db1c48dd79e466f9115f7c10af3df456dee62b4f721577b00ab3d4c54de702a4f3714f7970a73cb0535e5627ef1613e78909d80024e9e2226e000936784099abac4c9e0c25eefb12e779096aa0417d4ae0b69b90574c3029a16413d03409672704737882197540fcaf607643b0371ec0198de00bc6300561cd0270c7811bbc407c00303aeef01b77580cbba805c00302aee2013025808ab98911dc0050001824 15 32767 7 127 11 2047 25 33554431
def cc_2_120 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a60a41a21a01a009e19645be5435405024654034003a33a03a03433213202e218b1610e40c10c00c00a1005000000 0x1e3a053c711858c1305d9058bb04f3c642e78c05401d079e52d6bca1ab793b4ef25685e4697bc852d790256f1f4a55c493800325000646add4856a88fabe11ef8f14def3295e3651bc68a2e9b939b172620014b6d0094800525b15242bae0f50f41a800c2df17052003094f6410e7d14cf10269e284b3c509e000524f1549800191344cae78993cb542595f45300029c787930f0d2a9e204f00060a57c93cf0d2696084b00029257693c001a69624972be126787a44b11479e1c5b3c30b25af95cf0b2780014b3c280c784814f03299de8d73be5aa783a54f022b8452493c0ca25a5a48000c884525202e824000c44 12 4095 5 31 10 1023 23 8388607
def cc_2_121 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60b60b60b60b60aa67d77447407407406a56a06816616413963802691c51c01821801611410e30e0083080004000000 0x1e7a173cf02679d83c001869e740b01840e7a915ef512bbea053bd3ca6fa713ef4c27be964f00029d000536f4926a0014d2bf4997a412ef4525be884b00060efa001af3f033e7c063ce40b000c150018280c0047bd12c796a54efa489dea4b2d9d1c0006340a02681a20e00061a000644000a88001933cd9af79ab5af346ade66d48891a779834df32493e629040031edb1239000c6b5ba8c7bd4a5781149f2f28de60507cbc9b04813500187a1900e40061a805831f2d48de0e914250a3112145000a89e3c4fac489978112eef425be3c573c54a457c140000a69de64b2c011a795024f14271e3a0d00031a78e144f26049600923c9024000c44ae74996904a3c8814000c24 12 4095 5 31 10 1023 23 8388607
def cc_2_122 : Nat → List (Nat × Nat) := unpackCursorV4 0xa5281a028098a6090a40902408899964163581334c130394e0380952409024045100401004001000 0x7af95cf5b269eb24b3d540a000544f4a2b9eb6553d64aa000524f3d2b9eaa553d45367af264f5d2b9eb8533d68a27ac13cf57259eac063d500a000554f4a269e7a050002a27a693cf3c029e9a5300029a7a392cf43031e76053d28ae58013cf46259e840600060a7a393cf46268001493d040c79d014f43279e844d3d0496000c14 10 1023 4 15 10 1023 23 8388607
def cc_2_123 : Nat → List (Nat × Nat) := unpackCursorV4 0x9258668608418408218018008007e17e05f05645415024e14e04e04834614604414214204014004003e13e038301c000 0xb0013c00093422912c061018001814f8126cf71264ef823cf8015cf7f13cf7e12cf7c14c229138000944000924ef824af7b246f7a156f71155f7914ef7814df7713e00093a000936b07132f7612ef7512d00181df74019001815069011f5216cf71158f5e150ef712c00095cf641440a0134000b5cf6e234f59138f6d034b09254f6a044b0945000095cf6425006b054f6203c000834f7145ef5745d6b835df353596b7355f70351f6f349f6c341000a5df21259000a55f6b251f6924df6824511b15df0015911a155f67151f66149f65141ef713af6313600185da59059001855f61051a8404d9bb045 12 4095 5 31 11 2047 24 16777215
def cc_2_124 : Nat → List (Nat × Nat) := unpackCursorV4 0x9009009009008468408408408218208207e25554e34e04e04e04834804804424404403e33e03c13c03a107a041021001 0xf9e458f9d450f9c24cf9b240f9704cf94040f9704cf95450f9414cfa8459fa7451fa534efa4342fa025ef9f252f2d24ef3024dde523ebd1232f9a14ef9914df9814cf1a13eb0d132efd12eef912df9604ef9304237a02d1cf025f81168f51160f7a154000b54f8f234f8e034b01454f8b044b0125cf8802800182400095406505cf7e45ef5145df90359f8d3516b834df8c3496b7345f33341f8a25df89255000a4df87249000a45f1f241f86159f8515111b14df8414911a145efe141a8505d9bc05500184df83049001845988041f5f154000944000924 12 4095 5 31 11 2047 24 16777215
def cc_2_125 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4190f205e3b83702d0d62ac1582b056094d282504a09032024048084655c908c3180208308600c018001800 0xfbf238f64134fbe034fbc450fb414cfac040fb314cf1d02cf1c13cfb8024fb6458fb5450fb414cfb3140faf04cfab040faf04cfad450fac24cfab14cfc2459fc1451fc035efbd352ef934eefc34dfbb24efba242fb9239fb7231f7b15af63156fb214efb114dfb014cf2f13ef2d13df1b12eb0f122fae04efaa04285b03d729035f9e15cfa635cf9d15cf95050fa6450f9c14cf9b14cfa3248fa2144fa1044 11 2047 5 31 11 2047 24 16777215
def cc_2_126 : Nat → List (Nat × Nat) := unpackCursorV4 0xf83b3ec3a1e4790d8eaca4690a06809c6168418960162580d9340d0340d0340d0340490c40300000 0xfb9254f3215cfde134fdc15cdf012cfb8144f2603c000834fb7254f0b238fda234f3115cf2514c000944add13c000938000934b54130fd9038fd8034fa3244fa2134fa1134fd6358fd5354fa0244fd4154fd3058fd2054f8025cfd0254f8616cf66164f0513cf0012cf7e128f84124f57120fce16cf0412cf9f354f5d25cfcc254f8516cf65164efe12cf57128f67124f7e120fca568fc9560fc835cfc7350f2d24cef9248fc615cfc505cfc4050fb615cfbc25cfb515cfad050 10 1023 4 15 11 2047 24 16777215
def cc_2_127 : Nat → List (Nat × Nat) := unpackCursorV4 0x95128248c818c5182304336dad45a8350664ae150aa0522a05312604c0908c6180300510640c018021040008 0x3dfd247ffa44f902d9ede593cd4a67bf148f8c289eae503ff4b67dfa44f8f2b9edc553ef8a27c705cf6d0a9ff6d23fe9a27dea54f58491ff2913e34b67b6164f33299eae523dc0a27bf140ff8091fee112c04ae7c585cf6a0a9f145b3da4b200055cff52b1fe8550002a87f9858ff20a95ce512d209270892cb002797464b3ca81e000434ff06b9fded53fb91c7f6a34f29298001513c849e7f6138feb26960e4c3fa81c7f4834b092a80014d3f980c000c14fe72d80015a0002b27f2960f892b9ed0553ca09e000534f1f279fc64e3f889a57e930f13491fc0910002a65aa148ae2288001503c9c9e000534 11 2047 4 15 10 1023 23 8388607
def cc_2_128 : Nat → List (Nat × Nat) := unpackCursorV4 0x990132026404c80990132026404a05940128025004a009401280250047068d031a0234046808d011a021c3438087010c0579401db030002080400001 0x101b45880d228406493203048000184c4b4826404c1120240790110344620164040090f1605900c05c80582a13341320140884b602c8048120ac413208e69f04634b8219a3c0f4d0e07449f03724b819123c0bc90e05a47f02a23b81491bc09c8ce04629f02214b80f8a3c07850e03a27f01c13b80b89bbf104cdc0225ed3912b63a093affc48e02c09f01504b80a023c03c10d0ba07f00e03b04401b85ac0ce01a05f00802b803813c01808c6f803f00501b32180b82a804e6728bf32945e99122dcc7916a6368b330245897ea2bcb9115a5b88a72d2452966a28cab914254e6bf2a335b94e1abca24d4e1ec69f0ec34e77d9a6c9d897e4d04b725c257928929c93893e47849c000a4d919926489092dc90493217247000522c83890e3f04851e62418e292046f08fe3664771a62398d011bc6588ce30046316215f8ae0adc51456a2702af1141568860a9c41c53e1f629cf2e14d88389fc3ec4fa1ec2770ec1397e1899bea44c9f24262e0012f6f309734e04ad8e624ebfe1235e90912a1817d4b60b69c40574c5029c3a013e19209c00184d85c826429012c52c093093047000c22c22010e09808504804180202021700fd03607672a03737901997680bcafe05643f0271ed0118dec07c6320361d30170c8009bf009120042a900013c 15 32767 7 127 11 2047 25 33554431
def cc_2_129 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0b6b0b0a2a0a092909090907470706260525050424040323030301410101002 0x821238820a3482013881f93481f03804603481e04881d84481c82881c02481b35c81ab5081a15c8199508189288181248171386f413481612881592481402803e024813248812a440b9048812044810b5c810350 8 255 3 7 10 1023 24 16777215
def cc_2_130 : Nat → List (Nat × Nat) := unpackCursorV4 0xba05a0ec83640ae15702b03484a4052027873c09a14d02681340902c8013c29814a0a40414408004002001000020000000000000 0x106045082f92641785320b668105b34082c89e416490207e6a105c34082d12841604f20ac8a000424c82a8a6414d1400082990514588282280010d3000329904f14084222f420d16a1048b308145883ea2b41f114a0f68a30794508291a74070d360ec49d07524d83912641bc9260d648b068242833920c1989020c847306123182e8ad415c55a0a829d01d14d82a09f41484e5f54264f931316f38972f4c48a09c09d04d04d000c26029c1201460a003a0285438af297856938a2ac98e15242e8a71e28528e5628c16b1422ed89f16044e888026c3dc1321be0970ac04a83a824c0aa12282582f297016a0940ac98b052000c2701c012816808c00184282481f00020e800106c3db032000c17002c0a83c604c00182200680f0a5c07608a2b9044150 13 8191 6 63 11 2047 25 33554431
def cc_2_131 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc396d8f06bc65a94250815b56c1b04e1304c0e5380e0380a4280a01906018060108310c00300000 0x406d1720426b908025c83f92841145720fc0b906015882e0aa40fc4d20a68b901b35c83b92e41a49420ac2b905005c82d9a041949260c648305614e8298a4beb4509f2a28306013a83d09b37a84b97b224507845883ba2840609320aa29800184c65f9a24188901bd0268de912c5ec09041888f60e846b05f14a82c0a341544f9f58264bd812a83989341c49720e04a901823c81589200060920dc8b106d45080c92641b01320d48b106945080c926413c1320ca8a0cbf24c5eb898418d1420c4698bd6130 10 1023 4 15 11 2047 25 33554431
def cc_2_132 : Nat → List (Nat × Nat) := unpackCursorV4 0xcdb30cc2d6b42d09da709c2708d15e54150541505415054150541052208020080110400100000000 0x1e245c84f9ae42709721324a072f15c82802e42751621388a009124c000520000613211808109a45884ca28000293012248000184c845820425d16212c8a109524c827826428d5a2144ac10a046884f23000351703c26b909b25c84c128000693212848072e15c82702e000613211208108e458846a28423093211648108a04c8492b442455821206b908f3508268ae0a5c5621122a800185c80d22e421c92210c48908504480d1ae41e09720d44a105105c 10 1023 4 15 11 2047 25 33554431
def cc_2_133 : Nat → List (Nat × Nat) := unpackCursorV4 0xe607303981cc0e604ba23890c47e23b11b0ad806c0360180cc00600300150ca805402a0120c9004801e1881c2860830400008000 0x6d3c003696001b47000da1c32093e18e4970c624786112180068fc003476001a37000d19800653c003296001947000ca180064fc003276001937000c9980064bc003256001927000c91c2fc13e17c0970bd04785e02180060fc003076001837000c19c2ec0be17405704e0277e2811800607c003036001817000c09c27c1121560790a703480d80e42841121540790a603480d00e42cc17215e0a909503480c80e42c817215c0a800183480c00e42c417215a0a908a04485481600060901268b009245085992642c890216209829b040049a2c024914215e4990ae2408568260a681021568b10aa4500005260244902152098299040853a2c4299140001498091240000c260a60102170ad10b756085b1ae42d4d421682b829715085803642b01900030a828c04485401e42940d0efe04901701c0491ae024cd400034b9097250000c2e42381401266b8092350000d2e42589400030b908d0508509ae42749721344a105105c 13 8191 6 63 11 2047 25 33554431
def cc_2_134 : Nat → List (Nat × Nat) := unpackCursorV4 0x8203f09f80fc07623b01d80dc46e03701988cc06603205804c005e0af01684b015608a845002801400a005002800830400200004 0x10cf02a86f01343711621b68a101934c8278a643645721b02a906c14482789643591621aa8a101834c000ca60006530003498bdb020867a28430cd4219a2a000194c000c26439917a1ca8b50e4459871a2c438515a1c08a50df45186ea28405cd3a09a69a08634c86512742e89361b429c00194d000ca6435c52400328b0d41428698a0c3485021a22530d012186702d433015a19609d0bb04d86581743280a5f5c044f960216f580f2f6804800349835724486289400064921880510c3024000da44304d12180290001944 13 8191 6 63 11 2047 25 33554431
def cc_2_135 : Nat → List (Nat × Nat) := unpackCursorV4 0xa81a80a618138008008008006ca6a16436406025e15e05c15c05a13533403403402482401c41c01441401400c4082004 0x10fd23887e918441916620a8a30ee34e77a9a6c41096a2064ac09024e04a1268002931df447cf2d23d8808a7440050a1fe2730fe13187e094b7b048619609d05404287d2b443e55821f06b90f735077a92e43b8931df2480efa12c85d02e40701401262b90f335c0490ae414c1421e68a000094c0488a63e885716b02610f545987a228c3c8d3a1e26850f025a87792b43b8939e0449adfd23e5fd919024053844a29a00094c87689f2d344c9e0e25cef912d865027414810a1d6ad10ea560043a2e00069721d24a10b4058000c2a41341420a08b907e3448738a400065120368b905025c86e0ae43585420a28b908535c000cae438854219e0b10c302480d22e41449721b62b90d5150 12 4095 5 31 11 2047 25 33554431
def cc_2_136 : Nat → List (Nat × Nat) := unpackCursorV4 0x8627e47e07e07a27a078178078074241a4003e13e03e03c13c03a128928028028028014a1210c3082080080023001000 0x111f34082c8184484d4224068111e25082c0184470d422364a111915c88b928445854226e8bd10d45d8991af4410d6626c6a51353518999a844c8d3a26069312e3428961a0c4ac97a2084b312a252894928c48c9421de47cf0423d6fb0acc48854623a27d11a13288c094c45448619807d057032887096024d16221c8a11135688892b04444d722206a0f9f2408878ae44344b21780b901e050885ab44429581e048b8f0734c88492e44209421dc290f2d14085d82e40741401266b809235c8810ae4158140140498f6423c88122800029320aa08009124c 12 4095 5 31 11 2047 25 33554431
def cc_2_137 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0353d4350ccb3097a418c5c7701a2645905c9705495045101400f13c0d2340d03403a0481000400 0x89f22c44ec93204008113c35c89d9a845111b1e6a8d11434648a123045051622808a113f36c89e9b044e893227248113715887789c42f413203e08113445089a22e44c516225a8a0f642308908a6447050218609903f04089a124c4b49041406b91314508941a8443917225e4b912d4508939a844805320b8080f6435c800126447c5320b60811283498939a0c4988fa24a47b11e13e88d89944904a622c2430cd03e82d019445c8c222c26111f340 10 1023 4 15 11 2047 25 33554431
def cc_2_138 : Nat → List (Nat × Nat) := unpackCursorV4 0x9409218097c27827616e46a26a06816806616606036005e15e05e05a25a05a05435215015002371850e50a2062060003 0x1248a11615688b02b0457cd722bc6a1137264878124457457217c0b902205088722e44bc51221c6b914b15c05009a45489722a04a10cf05c83002844b44da26826b15635c8aa1ae454914229429905f0408a82280280d41ec84a114b4588a50a6417810221c8a022924c8ada2f45691662b28a51584518aba284554d662a66a30f034e7829a6c54493a29e48514e2398a6918c53055a26e2ab14914e8a40a6c51c4f9ef626514612e5d2891433813a0ba08409245c59b124000291014e090001844049a2e00029716644a000185c0518280248d422682b113e4500005ae0002d22278479021030 12 4095 5 31 11 2047 25 33554431
def cc_2_139 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0db97706c1d43a83506a0b8f702e05c0a0d4024248080900200400801001a3340680d01a026706408000800 0x22f88b0000b548bc12c45cc9522d80b11660540499ac00028f185c46000183c0b901845f11400016a11794588bc22845dc93185c480fa313086002640981000016b11753508ba1a445ccd0000307902503000052445c49122d609000184461712445bc9122d40911640448b6a2c45b11422d649916a2408b482605c81022ce6b1166350000da44594d000032791641307d081045fd1a22fc8c114445c8bea2c450d151e668a117b3588bd1aa45d89622e44a917024c8b71204530551f402611680588b182a42fc132046081134244 11 2047 5 31 11 2047 25 33554431
def cc_2_140 : Nat → List (Nat × Nat) := unpackCursorV4 0xd02c65c60c60b87b80b80aa78cf8828048008007657036e16e06836236015e15a25815615604e44a24a046240309c004 0x233605119802400051e00024d17dc24000183c81401846711623368a0000a4c6119202fb44800030990280408cca2c4661140001498c1f240000ca601f0501f7006119f5688cf2b00002d7184c6a118a3488ce92e43f8531f6e280bec1306f60962c3c4800030b90270508cd014465c0923266b8bea1308c91ae463c9717d22610630508c9a2c464914167427000184c8310200002d3231c498b3a1305f4090463d14231c480be71200005a600025117cc260000a4c0005a600025321fa27800094c8c180a461c55230c298f1c13c8c10120002d317ca26118304478e8160002d317c80611820108caa2cc65114632269c000b4d0005a60002d1632068518d24e8c6126c62c8fa31447b14d15a88a8ab43f8539e6229adf813e69d09cafac4c9804262be31308c489746204a630a244b0d121868027418410a3080551810268bc92c45d09522da0b1167054 12 4095 5 31 11 2047 25 33554431
def cc_2_141 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60ba6a4ba40a029c29c09c096396090372f7016a36a06626416406025e15a25a058158023b2202202202011e104d002 0x470116237e8a0000a4c8df120000613205c0811c45688e1ab04708d72354698000a5c8e092846f44e1be2268bf0120000c2e40b41423702511b512400051a46dc4e23708a11b724081602046d514000128102b0408ddab446e95800016b91b93508c51a000029715be4b0000a5458a92843fc531f722811b61288da09200061720540a0cc225c8d69ae33049720ca0a0000b4c8d812600028f235a8a0000a4c6601a60002d31674260b2214c8d922cc6c514635e6b51ae3568d61a70002d3400168b1ab34265f1270002934001498000a455a692146a88fa31447b14e15a88c0ab43fc539e6429adf913e5f789946a44aa3502531a71265a6890c34413a0c8084000b4800052646951a23488c0adf45c00062c00031516868a118b35c000526468c9023442b91a1150000c2640a4102338051199024 12 4095 5 31 11 2047 25 33554431
def cc_2_142 : Nat → List (Nat × Nat) := unpackCursorV4 0x84342021010028004001f04f807c03e01e04ec17603b01b0ad806c0330d980cc06603301884c4062009a03841420418008000000 0x8f111c2cb48d23c227111c1348f001c477c0d23ba0911dc0448ed01447640923ac2511d51248db89647491623a28a0000a4c8278264060101c0a4991cf0288e701247281723920a91e534f8f21a5c78cd1e3bc6871db24f8ec125c75c91e3a84871c123f8e991dacac8dd84c46716e14f8af0a5c4e451e22028710813f87b89dc7404ddf8e2671cd12f69d895c73049d678246a8d04f52f825a71811d31e08685e03f40e01d9cc00dcde80671cb02f8e4015c71c09e38c04637d01f18d00d879005c3240271c01486fa0a246fc521be62880912305f8898000248237c270df2134 13 8191 6 63 11 2047 25 33554431
def cc_2_143 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe05f02d0b584aa0d4059c2cc06603109880c405c1ae01604b00521a9013849814a0a50128088301100000000000000000000000 0x47f91623fa8a009124c000c264064101980688000a406f909a0002481980298df214c90522f482516a4108b3207458901a2b480914a4028a31ff4508789a743dcd363f849d1fb24d00052647e88e632046314f15a88d0ab440053a21029b10013e87889cbee84c9f482631f912e5f9091435013a1d209b0d204c85a824c2501160d008508f04183302047dc1223ec088b362348fa01c47cc0d16644691d613859b12447bc1200030891ed028000c122cc894192a2491e905c8f402a00380f23ea6bd1f235a8f89ab47c0d4a38269d1b934a8d19a33098d0a3dc4bd1ec25a8f592b47a894800149cb1524a5a192300029095be47ce5623d70389eb4ec4e58ea26ab3c13156e89680024a58f024a0009212ee81e96080e488206a3dd031000c16c79c0a400304a3db021 13 8191 6 63 11 2047 25 33554431
def cc_2_144 : Nat → List (Nat × Nat) := unpackCursorV4 0x8648608607a67a07a06e652e5205205205205205205204852902802802802042001841801801801801040c2044040002 0x487cd723fa4b921c05c90c8284874d624386a0004348000da000024f242226121a45890ca28000293242048000184c002020488d5a2444ac122046890f2302b7d1718ee6b91fc25c000526483c9023442b921b05c90c02800061320d6081214458909a28484893242209921004090b2b448555823f66b8e563589079aa46acd22320680000a5c5a692446a8901bf4278bf21306f60962ce44821a60b90670508e8a2e483491241809120b0448e89ae47f89721ac0b906a0508e922e481897240a0b92040508a80ac44704d23a46b91fd25c86a82e41a41422a0275200136 12 4095 5 31 11 2047 25 33554431
def cc_2_145 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f026857985e407901e407901dc27701dc0711916c4110ec63614d803018c002a18a802a00a8024189002400786103828604181000010000 0x48fd16247c8a0df214c000c2641cc1024988bd24b45a92522cc92516248e8ad246452922a28c90d1421e469d0f834d8e812747ec93565249919123d92011ac54456a23a2ad10114e8848a6c4044fa1e4272fbb1327d2898afcc4aa47a24d0da04e000c26800613216c09200184583b02142401060e408123915c91c0a800028f19d046923612889089248d40a000304923b34f91d1a5c8dcd1e468686000a4f000525800291c001486000a3f00051e80028ec00146e000a35000519c5c053e2be29713a1478888a1c4244fe1f02771fc1377e409980024bc00125600092a000493800249800124600184f000c25800611c00308600183f000c1d80060dc00306600082f000415800209c00104600181f000c0d800605c00302721f2448e911e48ac0a244e048e0325491092247448f236a24922a02891301248bc97245a4a921223491481400060901268b009245091792639609021b2099071040049a2c024914245a498e5724086c02641c01024568b122a4509149263944900003098004040913a2c4899140003498e4a240000ca60010502464ad12315609181ae3958d4245c4d922c26400052a38089123a04791b412486b82e41bc1424500512250240491ae024cd400014b9214250000c2e41b81401266b809235000052e484c9400030b906d0509109ae47f897243a0b921a050 14 16383 6 63 11 2047 25 33554431
def cc_2_146 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0e63c70c60c03bc2bc0b06b00aa3aa0aa0a248ac8247665705604e44e04643e43e03262c32061e10aa0a00a0005000 0x24bc8b0000a4c81982049991b00018d0000c64932a3049911624c68a126236c9301b000029323e24811ae23892f8b649745817ec24000184c81902000029124ac2512541240499ac00028f01268b0000c500005262cc890000309925804092b228475890206208125445064a8a0494c4c206008125b56892d2b00002d723e06a125925c72c92c495c9523d44a1255128929092000617205e0a0cc24548c992837d05117ea240cc14548d692c4648941be6288dfc12c5fa09049415a249eac0b2a35c8d51a632f8d124604b0000a548fd92846b0922322480b391386f889a37ec4b17e624000185c83a82847f517240c48924d048000c224748d723fa4b90dc05c83c028464cd3648468abf513a91f89b47f91722786b920d25c91c8ae00061724900a11521588900aa44844921e68b91d135c8ff12e44085721b60b907705088f9204648d3648268b10214e8798a4bef0509f4c282bf413a91f09b45484aa48824d242458920a283300930003099074040 12 4095 5 31 11 2047 25 33554431
def cc_2_147 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01c00c00b46b40b40b40a868908237e27077006466406406405675605605604a62b02a01e61a21431400e30e0064003 0xb4093ea2c49f11400014991f7240000c2640f01024f46b1279350000da449e0d000012791f61309442344a1d1800018b928645894222a00031425046b128135400052647d49024fe2b127e15493d82c49dc15000309903a04000052249c00a24d804926f0289358120248d42360490000a3c65409a2fe848000307903903000062c0249140001498b36240000c2649c81024e08b126f45000052647d09017f224126e04c81c82049b11624d68a0000a4c8f992000065324d428127556893a2b00002d723e46a11af34893992e39789624e24a91ec2505fc09837d84b174a24000185c81b82849b40a24d204809245c57022a0244920001489267048000c220248d401224612614505701ae4978540001690000a3c81b0184985160001498bf712081a8200002d60001279034030 12 4095 5 31 11 2047 25 33554431
def cc_2_148 : Nat → List (Nat × Nat) := unpackCursorV4 0xce190ec652698d15e284507cef81f0386700e0193320640b19602c04ae5bca10f51682c02b05006408410002 0x4a791624704990440408a22363c011a22868c92a2460950a2c4a8114246e4991e324094f8b64a7458218c09904304094c11c4a548d252427113113494781c4a300d252e47129423494889c44b44d251c07128b0340499ac00028f23c446115415811489800060f207c06129845894ba2833a09323c4480fbf130862826410810252a8b12944500005262cb490000309904104094922c4a4514246c4991e1240862026410010251e8b128e45091a92647809006ae09903e04094622c4a2d14000349808c240000ca6477c501f7c06129b56894d2b04a64d724684b91de25094b11c4a4c8d22a62d0fbd14094809c44d44d21840b903d05094681c4a280d24fa0b127a054941a2c2b84d525002b127c05893c82a024cd6012246000183c81e018024d1715c28a0000a5c048928000617250a0a12834500005260002d425008a0000a4c 11 2047 4 15 11 2047 25 33554431
def cc_2_149 : Nat → List (Nat × Nat) := unpackCursorV4 0xc006003001800b435906b855c0aa15502a81540aa05502a813c64b5250118488144021050024cd260130080618a0a08308180003 0x8be1ae4af88e257a46912d13495e01c4aec0d226827113423e88711eaa304e256e26896a05c95982a4ac80f25620688c502c9580124a94d3e5986972cb34794d1a1c70c93e3744971a42478cf121cb188fe5864772c2237960119c42853e1f22972bf1477e48a1cae84fe2c027715713a95c89bcae04da224266e0812f69e095b1e449d80624685f04f40e8259cc411cdea0872b603f95a81dcad00de55e0665de02f2c1815911c09c7bc04637e01f18d80d879805c326026000b549550ac024d1625548a0000b40956a344ab11822888b92ab4588a1a2a3bf91424764991e52409548ac4aa0551f802610c804c8238200248d422ac2b00a01349532b44a955825486b923a25c8f212845545a2208278f7b13086382e41181401248a0000b5c94f0a80002d62472279045030 13 8191 6 63 11 2047 25 33554431
def cc_2_150 : Nat → List (Nat × Nat) := unpackCursorV4 0xf82fc03819c00e007003801ac5d60680f3839817d43915b84dc062310847823c01e00f007803c012309004801c20e00700284005 0x12e335c97112e4b849425c00b92df05096bab64b415a25bcac92dd35c92312e48089422b02d112c16488689c44d44d21c00b907c0500005aa4b6c9625b44a92d905896c02a2b849725ac0500018248871ac00401725588bb2a545995022aca691462886bd2d735d3b99a73bf8d2a54468c77234294392ec9d09664c64ab25a25100051ecb548e400146b1ea2318bf0aec56456a2c02b31571588970ab45005562242a2f3313d8ac89d08ec4e65a826d14213589989a08e84c55220baa600594e382aa64414400307b2d3039000c1aa62c0c41246b91fe25c8e912841441720360a110e14089889a449cd022624b924415c9000a843781720f40a10f445e87ca2ecb44d7a5a06bb2cf35c92292f493c9764864b923125990f12ac80494a42a4a31ff2508d8924c65090620a2bd10a15d8828a743d0525f82284fa71418ac09d4b384d9bfc25cbfc12286f82f43a81761ba0b90b705984f02ac1ec14a1220a30790509550964a0cd725946a928013896489a4b200e258e0692c502896201249584a258224809335c8fe92e47449420a00b901a050 13 8191 6 63 11 2047 25 33554431
def cc_2_151 : Nat → List (Nat × Nat) := unpackCursorV4 0x8866ce6255c35c05c05c05065004844804804804234204204203a43a03a03a03a03a02e62e02e0017000000000000000 0x25d88b12df4509241264810900003098004040968ab645111b25f88b12de45089f9b64c049b26004c124724c9019204a7c5b25fe0d92fe06087082641f41000016b92f925c97b1284bbc1725d80a0000b5c97c12e4bac1416648b92f935c97c12e4bc85700030b92ea05097b22e00029725dc0b92e905000062e4bc85725d00a00a345c9779ae00065725dc2a12ec45c9759ae4ba89725d24a12e815c000c2e4bf117a5ba8bb2cf45c97d9af4be8d765ee4bc000a5d00052e39789640014ab2f525297a128cbcc9425e22bd2f015d97682f00061740030b82aa059000c2acb9c14a5cc0a32e5050 12 4095 5 31 11 2047 25 33554431
def cc_2_152 : Nat → List (Nat × Nat) := unpackCursorV4 0xdf16d0b5852a1920c9024812408a245022811408614302181042800c0020010008003c11e00f007803a09d00e802540c1830c006 0x12ad45d95322cca851565368a314335697e1aa9dc8d39e006952ab3463b99a14a209764ea4b326425592d92880028f6642472000a358f6118c5fc5762c22b31411558898a8bcd44f447427317d13511d898aa481754c20b29c80554c902880060f663e07200183552e018c4384ea25a26d13125c89412643d517a1f48bb2bf35e9681aecc74d724944bd25025d92492e48c89664404ab20825290b128c81c9423644931952418830af442c57620c29d0f51497e10a13ea050663827d15a1326ff8972ff448a1c80bd0eb05d87182e42e01661400ab082052849028c20414253c25926135c98c1aa49784e262e26931404c9898204c440a262004913e35c9869264c3090261609930a04098381e4c180d253669f31a34b98c9a3ca98d0e38849f1bb24b8d2923c67c90e62c47f31523b98911bcc3c8ce21629f0fa14b9688a3bf2850e61c27f11313b98489bc5844cdc1225ed3d12b63d093b01048d0c009e81e04b3990239bd810e61007f30503b98201bcc0c0ccbbe05e58502b2240138f7c08c6fe03e31c01b0f380b865004c1226b0000b5097c9a44b88d0000307908003097b22c4b8514000149809124087102641fc1000086b0001b509779a44b80d00003279205130 13 8191 6 63 11 2047 25 33554431
def cc_2_153 : Nat → List (Nat × Nat) := unpackCursorV4 0xd137106b81ab06a01a10e82060807a11e807a01c847005c007001c006811a006801a006010b992e00b802e00b80241480208301810600003 0x13fa45f9fca2dcfdd15e7e28a73ea35f9f11adcf70d5e7ae6a73d534f9e99a5cf44d1e79c6873c925f9e392dcefc96a77c4af3b82569db129ced493e75e49d3ac24d87b123c3b0915e0c486ef224270991fb8288f9a7c476c7b237608919b0148ca74a2bf38e15e9c50adce0856a7002af3771569b90a9cd9454a1ec28f3641468760a2cd844fe6a627d35013b00049d4d3c4dc00126d34b13359e8993c184be69425cef212d54982fa98816d3980ae993053430827a07c12ce6608e6f70432f001f961c0ec89206e3e00331c00178c740ac3d004e1950239a480f800607668e0373430199a100b800605667e0260ab01199422c4b6d140001498091240873826421c10264e6b12da3500005a40244d0000307908603099322c4b6514249a49920c240000c26001010264a6b12d8350000da40010d0000327920b13095fab64c911a25ae8c11434548bd1aa4cf49626784a924c24c9051204aa05526760b133a05487302642101000016b92db45c0005224cc01226560892da35c59b1a64cbc0e0003068000b4c96ca2e4cc092265e48800184496c1ae029cd32656270001934991a2f4b5d17663a8b933834699b9a2800293666c49533524999a1244ccc91800148a000a4472c920c56c56a2642ad3321469988a2800613665c09532d0499960244ca811800308a001844152820cb8cd526504b132725499302c4c9415221c2b00a01349922b64bf15925a0ac132335c92592e48249422b42d113016488209e44344c21ca0b908305057012a003c152640078000834 14 16383 7 127 11 2047 25 33554431
def cc_2_154 : Nat → List (Nat × Nat) := unpackCursorV4 0xf20f20ec3ec0ec0e44e40e21e20de2dc1a5ca029e19458868808618417865144654413e33e03e03e01360c30c00a1005 0x5732449ae828000c245a5a3c57f9289ad028000c24000c246a01295ab92105892c9b034a9afb469af25e9ae25a9ada569aca5200064e56fa4a56f24600064258aa3e5a0a3d9ac14d87694569f9395ab13100052d57b9290005255aa121000c2d9ab82a9ab0299aa8289aa026000c25000c241f08216621449a71340005249a924c0006446729549a893c58a92c56e24c603240603a305a114c0005389a69309a713c0005245a6a545a0a4c9a6a445919549a613c00052c79824d77e24a77d246783a457a915e7ab95a7bd1567bf15204a14e79814d57d13e00053a0005365aa13211292e77e12d000c1d027819000c150618111ae95439a93c03812c9a4028000c249a08149a412c056120000c243bd94a39a1461c092e0621229a305e53205a9a28564ca852000c4e00684a006046000c429a203e00043a0004361f083202982e000c2a000c2606182203801e05601d05692c000c1c9a00109a081c0561289a01240478543d003c000c2c 12 4095 5 31 10 1023 24 16777215
def cc_2_155 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc06d07603b00d60eb03581556aa054069834819a2cd026032c1940ca024832018e0c702285101880324864c2c11600224082001 0x26fc8b8000c500004ae4dfd179e008bb2fa35d3b99acc50cd54ee46a337d34d9be1a280029766b84b2000a559bd928846c575eae2b211a1557bb0a8cde85266f228200185d53202c80061566f00a337615c0004a600024926d64d93752649ba0aa4dcc4f1e002593711440490a208a44926da2b80009540004a64da40a00030480009249b822ccdbd1466dc4b536c2567808af4dac57654428d36a1459b409f00024e800126cb441327c20974d9c4b400303b366019000c0a82d40462888bd2dd45a968a2ccb3d1622868ad32345295fa28cc75141dfa69c22534d8fe1270002934001498adf249000522c740909654482b292408c591cc6a88c621a2b514c1567978a70250535e5e27cefd13977d0993c1c4c55b625cb39122827027000613400309800d049000c22c05c10810e08208604060491830209015b8478b112308768aa4d485216822800009349b181c4d880d0001468b2624c 13 8191 6 63 11 2047 25 33554431
def cc_2_156 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0d602a83540aa05112803400a0050026093009804c026012044b1a4051828813a29c04d826423201900b845c00e8070008c001 0x4db45100012a939b2489cd1224e5412272008822935c9cb9244e5891272a29000184405d1a64e444e000326939003877f22f4dad1767486bb3a33558a21a69dccd2666e68a772341000526ce8892a7424933a02489cf92300029140014893592419cf0ad4e745667302ad39c15108d8a6ce64529e90292f441489cc0a30468515efc28200184d9ca0254e4c12672409138f046000c22800611132a0833761540004a6000249271a4d937f2649c60aa4e2c4f1dfc2580931449bf0a2000253270a2593852440004924e251667108a2eff1569bf8aacaac51a70e28b38613e00049d00024d968c264f6712e9c2096800607670603200181505c008bbe09a1e084c93812587808b64dfc5626ea2a000095c 13 8191 6 63 11 2047 25 33554431
def cc_2_157 : Nat → List (Nat × Nat) := unpackCursorV4 0x88710211420841045ae350592a4d40a80500a01401db3a0740a4940280500a01402802a84888108810020004 0x4ef49621de488fd416c7b20a202804d1f442693bd45e782a2eced0d667786a2e102599dd928cee857a7722bb39814e9b60a145304da1de26b39c26c9bc9324edc5726e82a8f0513c7800963df84a1eec248efe12087712a3bd0941f8c2890001349da1ad4eccd59df869cef434d9d911cb8348c5e5e28d0ee1459d889b4ec04d5f602690ee24677e922ceb851a75a28af981449ac09f2d384c9e6025cef412d9d59ac4ea8d527524d13a825878212a4e345a26d62c0eff1549d382c4e981500018a937145c0005224e6c52272e0913910445a59ae4e684e272c070001834 11 2047 4 15 11 2047 25 33554431
def cc_2_158 : Nat → List (Nat × Nat) := unpackCursorV4 0xb23b20a099e19e09e09e092692086686074974064862162050950050050050044644030a2e12c12a12a02a02a02a0015 0x52a4f7c1600030a93e126c9f013030348c27bc2d80009680004b24f74580001270b5113057f8924f6c8e27b446935913c9ec89c4f604d1688260c062489eb12230308c233a2880009385a80984d308e27a846918b1549b00a600025115be27800093800049a2c544c27a44b935125056f0ae00025600012a8b151509af89e00024d1816460c0a24070691e2c448c23542a80009485a78a047084d27a00713cf0349e69ac4f30d51e084a8fce1549e582c4f2815277a6c90f03549ce9364de89927902b938c15477f0963d5c4a1e90248f001208aa1224558911ef82693c64599e2a28ce7897a7524bb3812559b7129443491a1e048af041569de8aacf1053a78629b3c214577c0a14f044f974e26536e12d77c0954ea049a78024af44124 12 4095 5 31 11 2047 25 33554431
def cc_2_159 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d031014f659e8035105e18bc0138827004e009c0138027003a287008e001c0038007000e0014102800481088111001e083808700011a02000008000 0x27fe0782791489ff0a20af0170003098649024a5322fd29116e9468af49d453a4e1afd258d7a9266b748d35aa461abd218d5a8fa6a746a35279b9a7cd28d39e5869b46325fa2e12dd15895e8a64a745124fa28125d12892689248f445243a1f120d0f08fc00147b43923ba1511cd0a08dc00146b421233712118d06057e82a2b740f157a058a9ced452e75e2953ac1498838a3c3ec519e6e286f2c14188389bc3ec4da6c826ae1412f6a0895b1f449d824246a9805f53282da74415d32e0a686204f4100259cdc11cdf208740803f000c1ed0140ee802073400037000c1acff40cc4f00625e202f2c4815912c09c7c404638201f18f00d87b005c32c0273732589fd92a4e905b26fa2c914415c7800ac4be8551dfc2a13c62689da1263be09027122d137016094c8a24fe09b27164c133716c7800b4450c591dfc2c13a315c9be0aa4fd8d227ea6893c52689d41244fd09127102d136f1609520a24fcc1227e40880009249f812c4fbc9500012b93ee1589f68aa00025427d80b13eb0549f492230408c15cc298b4b2305d1890303c8c27d06b93e735460712038408f174e4600009485a90a04d704f27cc2713e51345a30984f900e27c6068000924 15 32767 7 127 11 2047 25 33554431
def cc_2_160 : Nat → List (Nat × Nat) := unpackCursorV4 0xa61a41a40a40a40a408cc8a18627e47e07a27a07817616496406216015a35a05624874804423e33c13c03a107a003000 0x62a50391728408b141f454a0f1b65074d922886b8f353589781aa3cccd428384b141b254a0d02c5064150126289134244a090a2505d1a282c8c110d2448878a20002d11ec828941245c00062850511b28268c133136c79a9b4450cd91e666c141135ca081aa45304d281c288092144a06a3450311822ba289407028000c1207c8d7001669940a238a0491a211c4d280c090001844a0391a4ffc0d280c298279140000c22034412006e050a6815a4e90ab218c538cb628458b13a22609b0a144a83da24d40405e53382d500c1593320a405f04e000c25000611818608540203e00041d00020d87c606400182e00681507c409800304400b01e13c80e8320d300030793fe030 12 4095 5 31 11 2047 25 33554431
def cc_2_161 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b59628c58a18627877807427407407217206c36c066366060360060060029c2801c61c0182161160122120028001000 0x169b43b34aa149a30002d1400149ab1224a6819230002914001488f3223ea2211ec3f851a35428ad4213960a898d10c4aa884253441126589090d1000aa87e04c000a38a1a89c3200d715ba69943a24800052250f44d21fa289427234a1a89a50ecd42874698e2b34079912c2c489400014890fc1445b391a50e00a286a268000a3487e8a250cc0a16ce491431048000c22327449285e050001824a1b9ad50d8d5a86869d432342a1812f50b896a85a4ad42c25257e127000292800148cb5424256e91f38ac8f67642950fc14670b89eb1f84d55be25a00092963f8928002484b180723e4031000c16d0ac0a400304a3e302179922e340d1416c46b942924000051e50988c284e49942402800049c38a48e2848468e2b348a131a23858970001498dec144a12892508c0a2844048000b44 12 4095 5 31 11 2047 25 33554431
def cc_2_162 : Nat → List (Nat × Nat) := unpackCursorV4 0x945281fdbf07c2f81f03b3652c81902e45c096511a20440881102112b84c8909022001302003104208008801 0xa1c11c00028d289e6b14373480005a2518893285c49146124471812051804a28be24945e028a2e8120002d10001469458038000c1a516d1b28b48c145936c0005b40002d928ae6c144e248a1b11c00028d28aa49942c248a2a12238b4901e626b8add34c0005a42bf0d1000168143424800052251484e287a2694443507ee12243fc55000128944f35aa271ab0002d3400168b44d246a26122bcc48fa88847b0ff1468c58a2d12c4a569c242f3245c7ef1ae2c404d2866470000a34a221ac50c8d20001688000a4c5aa12400029115ba4810fe154a24094509449288e0514460248c30a22c38510001488000944 11 2047 4 15 11 2047 25 33554431
def cc_2_163 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c07a97817616e46e06e06646606605c55c05c05c05445405405405404c41b9181180180180180180088042040021001 0x28f88d9484464a101ae3cd4d32906471482234a4009a51fc0e28fc068000b540005a200028d28ec269473038a3681a2d9c8f28ea249472028000c1200028f28ec251475124a3881451b00928e6471472234a3889a00060d01a247946d128000c9251b0091e6c6bd47c35d7c61a751ecd3400147b47a23aa3c91cd1e08e28ee46c000a3500051a38b48c682c2b340c151a3a09b45084d626626800183da3801d51bc0e68dc07146b036000c1a80060d04fc062000b44a34a2c51a11500016b9467358a331aa0002d428ca0b14640545b391c32a04d174c268c9d138 12 4095 5 31 11 2047 25 33554431
def cc_2_164 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20bacb43b40b21b20ae2ae08368017e17266e26e06e06a26a04723e43c13a1381380380098080042040040040002000 0x149a46ca44a323cd4d31efc690f793447999a052888e29424694a0138a4009a527c0e293c069495368a3e1b03cd0d500016a9499028000c123ccd17a8f88bb49b359a4d1a89ae0d35ea06926b73457bf1a08002936930492000a45a16120d0785768222ab14414d11d8a4ccc451447428200184da4b824800611533208348535400051c52551b29168c941335c7999a64410512928268000b44a480a25240930001478f34356a459aabdc0d3a92469a000a3da4891c80028d5c60463417159a068a8ced052a20828d48f1368be89a80060f691c072001835140818bcd8db29166b148435088189a0002d700016b9481134a45a2f3cd5174d706baf5735935b9aabde4d4691469348934100052ed0b89640014ab4882519780ae88ec5662862aa23a151a0e8a6d040516766275103136000c2ea99c1640030ab487051a429ae52044d29026a8000a38 12 4095 5 31 11 2047 25 33554431
def cc_2_165 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a013402640cc8098031a2e202c381840706060c041806934cc0d98031836300c60184130805f04be0158485cb0a0212040440001000000000000000 0x297a28910e450a60a2cd30114697e4ad4be255a5e0af52ec5766dc2954ba14611d89308e849400124837116c55189e04d04b296e050001824a5800a52dc4b01b624000182403081c2a985791242a482414a3a50a317944f87ce26438412e08489100581780030b400185600902952d41390460954b404637e02152cc0f80010740008361f301904b80b800305400182608401104d00781b603a0de12c000c0e52bc04295a0894ab03ca5800e037406295a0280dc018a5580a036c4a295e24814706ca5702e52b01529540994a904446381e00060b2afa8bf57b45babb22cd5d115eadc8a7562451aaf1afd568d6eaae6af555353aa81a7d520d2ea8668f53e343a9612fd4649769924b74b925aa9e12bd4d895aa624ab40b24f9db125c43091df96486e1823f6a191db2088dd82c46752c15fa910af5464576a2e29f50d14ea850a5cd9452aa0e28f4fa146a778a1bce050a9d827f4d913ea6809d80024ea99e26e000936a65899adb84ca99225f4c212ea5c896aa9417d4d20b69d70574cd829a19013d04209674904737d02197900fcb1a0764500371f28198e0c0bc63e0561f40270cc011d2e007c00303b4b601ba5900cd2c405c00302b4a801306d008bff4d51ef826949b46ca452323cccd31eae690f5034479a9a052944e292826900236c 15 32767 7 127 11 2047 25 33554431
def cc_2_166 : Nat → List (Nat × Nat) := unpackCursorV4 0xca3ca0c81bc6ba17fe7837807807427217207206e25c95635605415214854613e43c13a13a0381361341058040021001 0x22909a00021500480780e802c6a2894adfc4869ba09b4dc04507381691480941e02594ea35ea749a9539cd2a9cc68cae825e00052d00029595c64a54e524ea71925538891a9c0484bab23e5b911eb5104e56fc26200092d5cf09480024956f82425e703d22881a80060b69be0554de029a6d814536809800304a0018241f3010d35851299c2694d2014a6b09e00024d00012494d213c00049a5360930001488d2516ca6b8ae53545529a8278bab12ca6980c53440516e6298000938a6689853384f0001248b7224ca669222ed85b299827800092ca630ae52ecdb297c6c94ca264a628b6024c5122684894c61540004ae00024929908b34c7451a5e12f53149769884ab4c325278292544349182342ad4c41557bc8a73c0052a55628cf571425d009f00024e800126cb7c13211d097530c4b400303a12c019000c0a842004621c2894bd15c 12 4095 5 31 11 2047 25 33554431
def cc_2_167 : Nat → List (Nat × Nat) := unpackCursorV4 0x94049064812014f0a7011888c042121010807c23e01f00e84509280140078a3c01a10c04600282140070c3800c40600300084001 0x29fc04809d0448a222f1dcd16aa0a8b26b7456991a294b2d14663a8a150635ea829acd408d4aa026a336a34e77f1a680029369c6492000a45a80120d3fc8e69fa4634ba15aa7e0ab0250535e002920901457b38a0cdd04e5f9826200184d41182480061169f608286603d3a581ad3e45329ee2794f412ca7880a3d345329ee2894f41440004923cf05329e2288f4f25ca7c12a3e145b29ec2994f5144a7989e3bf84b29e40314f0014a6c0a42dc85000012694ee038a7681a2de49129d6088000a34a7412e2c008d1600470ba313800049a2b849716902514e4028000c1253840a0003048001824 13 8191 6 63 11 2047 25 33554431
def cc_2_168 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a098196196092278d7806c66c06c06c06636606606226206012da2a12811c61c01c00e70c10a10a00a0043021020001 0x151e2440040aa546c920003089521459a06228d480d6aa3e6ad51d256a6512a846c5584742aa000954a6289752ec4b6a380b551a056a8c2b054251a28188c150c1587a78a84a88510001689515238a8a01a0002912a2204806404ca8b22f544d149e6c6bc77335a35b9ab3cccd49efc69cf4f34da89124d44090400147b50f23900051ad3808c676e292f5d14104a09ebdd84e412026af571314338269d3011400307b50e039000c1a9bf00c69f2288000924a8612e4da89526dc47939c16ca8589e3df84b2a12ad1112560a842303d405726d42914f8140a5d0960002d201246b9504238a7a09c540c0d26e26b8000a4c 12 4095 5 31 11 2047 25 33554431
def cc_2_169 : Nat → List (Nat × Nat) := unpackCursorV4 0xa08a009a39a09a09a09a09a084b8408408408406eb6e06c16c06c05c85635034e14c14c04c046346040309c080042002 0xa880ae53f45529c0279542138aa089a2bf44c2a8007153f034a8e92e52f8962a7a2d94be45ea61a2ed4ec936a7448b53915ea9c0aed4dc572a5029d51d14d9b609d53f04da81a8b3535451a8e92f54a4975a8c474c84236a9a0af54cc576a642b94c412ea5f096d478912a606b152f354a5d934547499297e4a94bc12ca9702c54b4150001489527048a920220470d72a4c0700018340004aa0002d72a4e491526244000c220020d32a4827000193411d22f54a517628869af8c34999b9a2bcccd0400149b52b24a5dd124aee4922a5448c000a450005222b8c9069782b54c5159a940ab54a4546a5028c11a145000c26d494128282092140048a91823000611400308801204108e0aa546c152a3c488000944 12 4095 5 31 11 2047 25 33554431
def cc_2_170 : Nat → List (Nat × Nat) := unpackCursorV4 0xf6fc1f03c0dd770d0f04c02889c6709c261819e2781d1741d065190370d0304c02c4380842008002 0xa9d9325350962ac24a800095c5d58ac2ba05500012a14ea13c00049a5580162abe0a811c2300004a42de8502aba26955c038aad81a0002952ab20b0001854a9d12a55605b0001270b78130a6611c55588d29d229800094457189e00024e0001268bab13000049200024d2aa84915532440004a65548522aa22880009405708aa53a04f169024800094458009e552c06000302954f36caa71b255348e2a9846951215ca7f8aa539c5300012894e313caa509c55244d168826000094400049a551d5a2a8cac154515c0004ac0002552a882a14e613c00049a0002532a220994fe044 10 1023 4 15 11 2047 25 33554431
def cc_2_171 : Nat → List (Nat × Nat) := unpackCursorV4 0xa219099008a388186186086072a7206e26a26a06a06a06624ae4a04624224014003a33623413403402e3055040040002 0x225e29957a56ca8592c55f89522882b8f7e15879b0aa3bf8542a2c299506144ab6ab053049a2af82880921440498a655e917aada8bb40d24dabc922cdc056aa0a2ad578146abb8a2d3204ba98225b50956caba8b65454532a0828951404ca8182255b55a2ae6691572344a6013453cc922ae248951315ca810aa3ccc531dfc2913231447bf0a055c0122ade089297144ab282255a48d2528269291144ab491a44b44d2ac806941214c89a0964a38512aca47156413494581a542517aada8bb56c34aab59a35030936ad4495568246ab3922d4605766de2b5501156a840aad0305366de29529a1468890a2cc7451298e25d4c012dab3025558c11a9d6058000824 12 4095 5 31 11 2047 25 33554431
def cc_2_172 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf015e029c45380a603460e8c05082a00326363c247018e01062e001bf817a0af401e013b027600da25b4036806d00d40d9c1b3806602ca052cd004b 0x53155b29948b95a0248acf9225648562a3a2a159e048ace8220470d7000149951e23cacc0140020d72b30268001a5cac922f52f11742346bc11b35d0005ae52fcd3aa3a69b13223dacd91ad6684eab3226d59703aacb01b52f09b2b244b94be250a5f89644d091282e8b3593451ac912f531497677a49513724608d0af08ec5740012b94ca12ea5f09684595b2b1e0d0001864ac302a563c5b05dc2c000186416f02a28340900030b9588050000c2e561c14002aad81fe46cac69b65630d82b164d958a2604ee0b60006172b0a0a1588350ac392e56181705dc2d1585164000c36028c100084050a1d15a4ed0ab21a4538e0228459113a22a89b0bd44a83f224c00185e08402d04c81580030a558304e4130255608118dfc08558103e00041d00020d87d206400182e00901507fc09800304401501e17700ed65117eb228bd4c245db061afd820d76c0c6b748d359b009abcb90d56bf86a75f8351afb1a7d7c4d2ebd868f5e5343af212f8002976bb84b6e98259aed92b8002956bb04a75d4251ae8127d72492eb8a48f5c3243adb91fd6cc8eeb5c46f5a1233ace0afd65457aa442bb59c14faca8a7565052eb2229353c143a9b0a154c450681e27f3be13b9dc09d44e04de22826cfcd13370c897b51c4ad90a24ec17123ac802f8006176b1c0b62ed059ac482b8006156b080a7580051553827a9a812d3b208e99c04343401fa0940ecea006e6fd0332f4017963c0ac8a804e3e80231c280f8c8006c3f002e199013 15 32767 7 127 11 2047 25 33554431
def cc_2_173 : Nat → List (Nat × Nat) := unpackCursorV4 0xe1371dc370dc370cd29aa0680a023588620846106d983601715c1254811144101400e23801d04001 0x5739a800029700030b95bf050adc89a56ecd72b746a0000a50adc8a857091b2b828c15c036c0005b456f8d900016c0000a6cade93056f04e2b70269119134adb13639789a2b6a4c95b426088c0a22b98d115cc690000c6cad92340003192b628c15b036cad79b02cc88d222e2895a40285991282c2495222c288c95124ad501400060916128a0c9515000052e56909400016d95ad360ad613638c09a2b564c95a9260ad412e569c95222a2895a6128ad2892568c0a2b4404951e130 10 1023 4 15 11 2047 25 33554431
def cc_2_174 : Nat → List (Nat × Nat) := unpackCursorV4 0xa62a609498a58a08818238017e17c145c4404404403c43823803613603223201ea1e01c11c00a90a0081061022001000 0x15df25c74f928578cdb1d486c0000a6470d12a5784932bc04895cd124aef01457740915caad8c8846c00052e5764942b8e2d95da25c7521b45764d900014d80009385991200002172b9e6b55c8356ade9a756b4d080014bcb7c25a5d212b000294abae49d5b424aaeb12356a49095ca47cea423d9dd8a54488519c3827ac8613557189680024a591224a0009212c901c8fa80c400305b5d5029000c128fa4086ba68d953b150ae902457441100014695cc0380004a80002972b984a0000b6cae79b000029b15ca4d0000a645be13057384a2b9a2495cb028ae501200031615caad8000d680006b22e915800014b95c8250ae38b65718582a742815c426cadd89a2b9cd12b74288000940 12 4095 5 31 11 2047 25 33554431
def cc_2_175 : Nat → List (Nat × Nat) := unpackCursorV4 0xb80581288f3c29c0ce01644ac1501a8013049804811b24d026803209900890401200100080040020008202860830400008000000 0x89f22e5800d72bfe4b95fe050ac9ab652491a2bfa8c92fa36c8950a23c104e226c268ae724c8920a23d90d12be88b55ef45635c1af3d5cd69ef46ac77235279a9a75248d36b8249b5af24500051ed7ec8e400146b5a9231ac98acd4d454682629b3bc14a8948a344f4516246288f3313d9de09d08944e6bf426d14213589989a08904c5050092702041000c1ed7e40e400306a6fe03105009a57dd1b226429936c1400005a252405129206a0000a50a642b657d51b2be88c0eff36c79a9b4450cd91eae6c15f3138af909a0002d700018b0f3556c7802b4450d591ef4ac15f035caf79a857b85b2bda2c0229140a63ab657acdb2bd44715e9234af409c44d84d2bce0715e60345c6a36578c9a00014c95da244af111e577c0a2bc44b8ea5250 13 8191 6 63 11 2047 25 33554431
def cc_2_176 : Nat → List (Nat × Nat) := unpackCursorV4 0xce039a073406680c60f605aac2d501a7074e029c052828d31140e2804481840a6f34c4318802e065c0050d09810d0c16082c00580090400240000000 0x587c4f0001248b9f24cb0f1222e20592c3a27800092cb0e00c586c052a128b357a451a9492ed30c96a97e4ad4ca25508d8af54a4575ea029cefe14a9510a33df85096e627c00093a00049b2eac4c847625d4c312d000c0e837806400302a1340111b68b2277c4f0210259617028000c125840052c2e25812b120000c1216580e0052050a0615a4ef0ab16544e88b026c38712e09a891000617802a0b4014056000c295854139058095614046383021584c0f80010740008361f601903840b800305400182609a011042007825603a12c12c000c0e583c042c2003812b128b07892046019144e07800182cb57a2fdab516ed528b36a7457b50a29da35146d146bf68635bb421abda0cd4ecfc69f67934bb3a1a3d9b4d0ecd04bf65b25eb2712ed65095eb224ab4c9253a5c929505493e78e4973bf24a8ae123c514919f9e486e1d23f6a411db2288dd832467594157b268ab5644556c9629f64314eb200a5ce0852ac7c28f634146b180a1bdcc50ac5e27f62613eb1089d80024eac4026e000936b0d099ae604ca99225f61912ea5c896aaa017d4d60b69dd0574cf029a1ac13d05409675204738202197b00fcb260764570371f58198e180bc6420562000270cd811d86007c00303b61601bb0900cd84405c00302b60e013095008bdc11b2c0e6d12fb3648990a63c10502256268ae6244b058140006090ee48bcf0045a77fa2b1ae114abea6b55f035697d9a3450cd1400149b60a249000522d6d0906b8447b5b02358a20a6889052666228a225141a0a09ec4fc4d400309b609049000c22a098105052072703031b001a2505d5b2c0e8d94924608a19b25040d52be42692f824caff9204bacd72bfc6a0f3556c8a0a364becd72bfa6a160526cb0213057b85b2c060d9602060 15 32767 7 127 11 2047 25 33554431
def cc_2_177 : Nat → List (Nat × Nat) := unpackCursorV4 0xb29b20b01ac2aa1aa0a62a41a40a406bd6a06816615c55635415405215015005004a3481198161160160141067003000 0x22c2ad14c7560b1fa344db896221a4a93c22487bc8ae4e1c522c6428137e35c0005a84e145401266b9639028000c120002930d708bd2dd45a98ca2ccb3d1622868ac772452b1d228d8f4d6ac786b363b356b1d1a8ce1cd39e0069a000a4db159248002916c70483637239b1b1188250535dfc2920901457c20a0ce304e5fa026200184d4160248006116c6a08363314c0004923de0972c644a8f66164b1889e3c004b2c4a290b9f14000049a00028d0001268ae025457f89458a40a000304800085cb171ad58b4d580014bcae525a57212b000294ac5849d62b24ab1512358a09096f847cb9f23d9e08a54518519a92272bad131000496adc44a400124abab121000c16d89c0a400304a3ec021b0f89a0002492c4a498000a446908b25890572c462a962213c5be0962e8053000127161e130 12 4095 5 31 11 2047 25 33554431
def cc_2_178 : Nat → List (Nat × Nat) := unpackCursorV4 0xd62d60d41badba0b62b41b40b40ac4ac0ac0aa1aa0aa0a628cd6166004e94c14c04c04a14a04a04a011d0e10a2005000 0x1660244b2f8a259740d29868bd4bb45d8ad9a6d99cd16ccc495665246a940ab5648556cc428d661145a9b8a2597812acb808d657154b2882a5958512cae491656244b298245940112ca62a9651248b28022596916682c8a365935ab2c1ab564895a9884ab655156b2a0aad4c8552a5225d4bb12db2902d593c15a9888bc23b45d97d1aebcd4d662866aaf7035100052eab949640014aab8d251a940af046c576a5029d4c4149a5f8a15328505e0827514c136000c2e80541640030aa116051b262b4505d1a298e8c13c32589e01244434912c842b0f781509558a20002d1000148964a45ab24a2b1ae0d79e6a6b4f343563b91a93d5cd39ef069b648249b2392080028f6c8c472000a35b14118cf1052a7902931471467c00a082504f6c8a274f481397a209c451c4d812026af7e131000c1ed9100e400306a706031b198a24e1491000124964225c9c392a4de8592c82278f5712c 12 4095 5 31 11 2047 25 33554431
def cc_2_179 : Nat → List (Nat × Nat) := unpackCursorV4 0xb5ad0b06b1ac22984610842106d9a16819164190640eb380e0380e01dc7018442100400100000000 0x5a08922d0248800094cb400a459fc510001280ae015c0004a259f4db2cf86c914e254b240ae58dc552c5627967b138b3d09a2d184c0001289678568b3bab059d85700012b0000954b3a8a82bfc49000129914d254b3991c59c88d2c8e2b9636154b1409e59c44e2ce0268b07130b3781c59b80d2cd86b166b354ac913252ec982a7a2a966a058b3482a5990512cc6269660038b3209c598c4d2cbe07165d034 10 1023 4 15 11 2047 25 33554431
def cc_2_180 : Nat → List (Nat × Nat) := unpackCursorV4 0xf05d0ba0740d89a8731660cc180ef0de0b83702e05c0ac6c4d80300546a81502a02d45803404104208010001 0x2d3646969713489a1225a58512d3847169b234b4981c5a400d012429912d13e88709eda5c8d2d2c27168f03489a1225a4c912d22471690134b4781a532117ad408bb69f34ab4f1a34f1496a2a64ad41624db4e9255a6891ad3248b6982449c40ad58e855ad2a28d694145abd09753004b6d2409568e046ae20aa5a30162d160a961d238b4491a58b8530001288ae513c00049c00024d16f8261688038b4381a5a149b2c444c0ae416c0004b400025916f82c162d13c00049a574c4d0001248000934 11 2047 5 31 11 2047 25 33554431
def cc_2_181 : Nat → List (Nat × Nat) := unpackCursorV4 0xd001a0034006506a2513e0e7c04e829d01340e6804b0492091028de8998433005228a40148028022a4c54006090c0018002c085800b0004240800002 0xb5f9260006912d7c250001924b5e8145af009000369e001b4b000da38006d0ed8449f6c124bb60123daec90c00347e001a3b000d1b80068cc00329e00194b000ca3800650c00327e00193b000c9b80064cc00325e00192b000c93800648ea4609f66904bace823d4b410c00307e00183b000c1b80060ce83205f3ca02b8b1813bf4808c00303e00181b000c0b800604c5fc0b8001834a9380e5ae0172a4c0396b604cb5a0160006090238490000a441638245ad0110238490000a441630240006112d726b16b73541628ac5ad45505fa0d800185cb5981e5ac80d114c04952501ca9622fd86517aa328bb7d035fbe79addf38d5ef886a77be34f9949a6def0d2ef6e6937b6347bd81a2de9cd0e8d46837a225fbcf92dde7895ef384a779824f000526de5092ef16495783249bb09245d8091eeac48c000a45ba69225d1890dcee48373d23fb9a11ddcbc8dee3e46766815bb2d8ad5938566b382af595156a960a9d464546b3828f595146b268a2d0604fe7922771621377e8899b8784bda94256c8c12760d091aaa417d4d80b69e10574d0029dc6c13c00309b71504bb820255c00126daa0916d3047b618230006116d740896b1043162020a1b40fd05c07675603738381997b80bcb2e05645a0271f68118e2007c6440362040170ce009d31d5b22b64b936e250af58aa5a815829824c1631248b571225928572c7a2a8f3514c7800a44b74511eae28140e14ca63a2f5a8117678c4b5155256a0b926dab092ad5648d6aa245b260aece2456ac782ad63f155a0b8a6ce2452a54c28d1611459678a254244ba98225b4c856cb541365904981e682d8f001688a18b23d5c582c9229963b1448871a85a815a2d4c6916a5344a601304f00922d484895f7144b518245a88112d38489691044 15 32767 7 127 11 2047 25 33554431
def cc_2_182 : Nat → List (Nat × Nat) := unpackCursorV4 0xb605b02c85640b20570ab815c0ac0aea1700a06500280140090448024012009004021d0ce806c23211900b840170000000000000 0x5b74170d580a96da05c29482a0b4c152dfe69f6fe34bb7e9a3dbdcd0edea49f6f424bb79923dbc090edda47f6ea23bb7491bdb988cea4a29f66a14bacf0a3d4b850e83427f3cb13b8b409bbf4c4cdc3e25ed4b12b646893b06c48c28409e18504b4f1023db8410edc007f6df03bb6f01bdb700cedb605f6d902bb6c013db5c08c71203f6d601b50500b854804c2828b96d4248000d220006132da40916b50408b31ae5b44d32da0270001934b661265b2c4a00032496bc024a8d9ae549cd30003269651049a8d820d490972a4c4796c514ca9209654b4d7aa346bb6d234ea929a68500d32d9e47b6ce239b6691adb288c400327b6c913ab6409cdb1c4e2d8c26c001935000c9a5b104c6cb80b564f059acb02b5468146b2c06d59d035 13 8191 6 63 11 2047 25 33554431
def cc_2_183 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8b8b8b8b8b8b88e887a6a6868685a58584a48483a3838382a28282828050000 0xb7e238b7da34b7d138b7c93405d038b7c034015848b7b044aac82809d824b79128b78924b77938b77134b76128b75924b74028b73824b7284cb72044b7183cb7103445982c 8 255 3 7 10 1023 24 16777215
def cc_2_184 : Nat → List (Nat × Nat) := unpackCursorV4 0xd61671318964ab205902c81640ac1d01a8014009824c02601300980481230510288044020870407e13c0d2ae901460a204044000 0x16b8244a920220470920001489718048000c220470d700016a9717038000c1a08351b00248b971e258000d2a5c74922e38488a9d144b8b02c0006152a46089718248b8b9225ad8112e346b1719354b8b0ae5b4855058a2a00018548b622e5c50922e264896cc044b8791c5c388d2df22696d1034a931225b14112a4c489524044a939ae56604d000306966013aacc09b549c8f2de2248001824a9722f5471176e2469b711349b881a2dc34d06e1849b70b24ab85124dc24922e1048d707245b831225c14906cbc2b5652159acb8ab5470546b2e28d59e145a918235b481140030880d103805382000fc0a15542bc18515a4f10ab22c85490dc29c83114a3ab8a31c28508bde27c59913a22d89b0fbc4c871225c2d212a10289305484881fe0bc00185a000c2b04d014ae0609c83004ab810231c2410ae0207c00083a00041b0fb80c800305c01502a106013000608802403c2c501d 13 8191 6 63 11 2047 25 33554431
def cc_2_185 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2b1ea29450829005f8bf07a4ec98d301600b11602484087c4f81e13c0690d0173286500a01042004006200c 0x149173f1480004a25bb812000308974435c0005ac5d0cd500016a174225800052a5d004e2e7c2696ed058000c2a2d9c8d2e6e270b672480005225cec120003088c9d12400052a5cdc922dd8090c9d148b758245cf0d600016a973a25cb9c92c5ce0951cb24a1736128b9a8925ba81600030a811c23008e11c00028d2e6407000183400062e5ccd1600018a9731450b9812c0002952dd20b0001854b9612a2cd88d2e4a051722024580a2a5cb092166c490000a44b9502400061116024b9728028000c120002952dd00b0001854b929240002912dd0091724044b911240002912e42290001944b971ac0002d52e5a4d972b264b9492e5c9c962e4c4a8e2d250b7302c0006152e46051720024 11 2047 4 15 11 2047 25 33554431
def cc_2_186 : Nat → List (Nat × Nat) := unpackCursorV4 0xe007003609b00d806c03601a04a2bd102881440a20510288144096323a11808033c11e00d085841850c004081820810400008000 0xbaf35c8b9b4cbae838000c34baca5cba8124bac028000c24bafb5ea95b5d5dcb5ca97b4ea8fb4dbae23dbada39bad235baba31b3294ab2c149acc946a8f941acc936acf935000c3db8403ab8c839b83038b63036000c35000c34b5b831ba925c000654ba8928ba8124ba7828000c2400074f00074b00074700074300064f00064b000647000643baaa3fbaa23bba9a37ba723300054f00054b000547000543a9513fb3593bacf937a97933a0d92f9e612b8b91277ea92300044f00044b000447000443000c3f000c3b000c37000c33000c2f000c2b000c27000c23000c1f000c1b000c17000c13ba625cba4828000c24000548b7884873f248ba4a44004048000c4473ca48000e44004148000d44740b58ba5b5471126c00065ca95a3cba5124b82858b62054ba4028ba382408e248000644ba2848000c4408e258000558ba0938b9f934ba0a48000644b77848000c44 13 8191 6 63 10 1023 24 16777215
def cc_2_187 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c046023011808034002000fc17e03d09e80ec27603b01d80ec06e23701b80dc06e03215900c806013001704b805c006a000c000 0x169647177f234bbf09c5df44d2ef807177b034bbc0965d044e2eec269737128bba0925dc4972e584a9770028bb78123884952eda49976c244bb58145da8092ece4b85f2254bb282e1418152f0469f78134bbc01a3dde8d0d77649ec5024bbbc923dddc90eeea47f77323bbb911bddb88cea5629f66c14bad00a3d4c050e83827f3cd13b8bb09bbf584ceed225ed4c12bbb4093af1c48d55609ea6d04b4f1823a68410d0de07e83203b3ac01b9c2c0ceecc05f76402bbb1813dd8808c71403e32301b10780b867804d7748d8000a4cbaf9245d2c902e0e090001844 13 8191 6 63 11 2047 25 33554431
def cc_2_188 : Nat → List (Nat × Nat) := unpackCursorV4 0xe62f10b395981c425e12a15500a80510e58d2c096047123811c08e04702188b175802c01504a024a1a4051040220000000000000 0xaaea365de49200014896f3048000c225de0922de40917873580005aa00029717564b0000a545719285e744a2e942496f0058000c2a0002d22f2e490000a440040240006110010690001b44bcb0a400025119208d8ae345cbca92c0002952a5448979b144b8602c0006152f34091799044ba61225e5c122f2c08979535cbaf9aa3a04d400014a970a058b6402a45e1172eb2489793048bc90225d788d2efa26978e038bc681a54c117aa408bb79134dbc81a4de3cd16f1868352a246baf9228002912ccc2b5659159acd0ab5480546b3428d5a0145b8f026dc2c12ae34093709048b648235b50116d8e0896b9041bc50245e241100014697781285b391c00024e1950268b3624000042a004c0f2f106bcc5035abbc9ab5e1cd4ae8469d73c34ab981a35cb8d096ee4bc000a5a00052b2eac94af0c49d73924abc29235c9c9095c647ce8123d71189eb5304e591c26abc713157289680024a591e24a0009212fa01e96680e48b806a3f0031000c16de100a400304a3ee021 13 8191 6 63 11 2047 25 33554431
def cc_2_189 : Nat → List (Nat × Nat) := unpackCursorV4 0x917478a1d10e0860c302180dd86643285902c8062131012b094048122110088003a31b10c8848e2308f907c03640f605901c8007 0x45f91b1e668b97bd35899c1aa5e44962eb84a97c3248be112244c8552f82289712058b6782a5f00122f7e08917c45cbd79a254855b2f7a8b947b45099b9aa5e40962eb64a9711058b6702a0002d12f768bd7ba4527a91af1dccd68d6e6acf7e3527999a751ecd3400147b7b923900051adc9c8c6cb42b3521151a100a6c5ec515e6a27a2251398be89a88904c400307b7b8039000c1a9c240c5f188d933834cbd71a05e3c922eb448959b144b880245b341100016b97ab134bd98140006090ee68baefe45935ba2abc051466706bd14435dbda9a75ed0d080014bb73925900052adec89465e02ba2251598a18aa8890546cce29559b146a0f89ec5e84d40030ba830059000c2adec4146f5e6b97ab13408e1240002912e1e0916cb04408e1240002912e1c090001844bd59a20002922efa291750144b7c8245af0112f1c4917582440040240006110010490001a44bc68a40006512818ad947b458bd722a5078db22886b978c258bab92a5eb48e2f584697aa134b8682c5b28152f520717a80340005225e2892000148802b048000c225e90d200036897891480004a22b8d1700018b0b774540006285e209600014a97a6148bcd8a25bd41600030a97a5048bd18223134920001489559048000c22312092000148813b148000ca23140d600016a9558254b7a02c0006152f420517a0024 13 8191 5 31 11 2047 25 33554431
def cc_2_190 : Nat → List (Nat × Nat) := unpackCursorV4 0xd42fa8035006a00d401a8035006a00ce0d4ca2940cf864ea29a050461d86360a6c00c8219002e085410a801304260044104488684090810041020004 0x2d36fce694001b460005a2dfbc57afda2b57ec156bf40a9000253800129a00193ebf389e80064bafa825a39b12ca1f826c604114003072c1e031bf280edf90066fc602b7df011bed11c00028d2fb2270001934bec01c5f5c0d2fba69f7dc34bbed9a3df58d0c00149e001a4b000523800690c00147e001a3b00051b80068cc00329e00194b000ca3800650c00127e00193b000c9b80064cc00325e00092b000493800648ee4009f66e04bad1023d4fc10e88c07f3cf03b8cb81bbf600cc00305e00082b000413800608c00303e00181b000c0b800604c00304839d138000c9a0006170cf009800183cbea00e62a917f1528b78a7457c51a298002d7f13e6b6000b57c4e9a98002d3c00169b84434bc1c1a50002d1f13268c000b45c4c12fe23897b10e4b787925ac3c12be1ac95b0c04a7845252000527800293800149b84423fc1e11f60e08f6e3e2bf66d15bad08abd4f854e88a29f43e14d9e70a5c65851e30028afd714375f09f80024eda9a272000937617899b0744c706c25ee2412dc1a095e0bc4a705c24f82a125c11891abac4840030bea6e05b000c2ba68814c00309e83304b000c239c3010c00307e00083b00041b80060cc00305e00182dc11015e0480ab01a0537f0028000c13df7809800304b7d5024be98118e6808400303e32401b000c0b867c04e6da288f3345c77f22c3d491522888a17bb358bda9aa5e08962eaa4a97d1148be08a25bfc162d840a950956caba9aa5e04962ea84a96fe058b6082a55f11b2f00491753244b7e8245b001116964917cd244b7e0245af8112f96490000a44b7d8240006112efc491751244b7d0245af4112ef849174f24405d0245f20112f8c490001a44bbd8a40006512af4ad97ba458bda22a4510d71efc6b0f013547999a85de8962e9c4a97cc238be511a5f244e2f542696f7058b5d82a5f1c0e2f8a06811c2480005225c50122da008811c3480005a25c4c120003088000b48bc99245d749100100900018440041a40006d12f24290001944 15 32767 7 127 11 2047 25 33554431
def cc_2_191 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0c606301141841c1060810408204101e88f4076139087d43c01e00e047003801c00e0050824112008043821810c00504280005 0xbfe840bfe02cbfe044bfe954bfd83c000434000c44bfb85cbfb054bfa83c000434000638bf9a3000044c04b044c0634fc05b4bc05347c02b4300064fc01a4b000647c0124300063fc00a3b000637bea233b9194fb3794bad1947aa0143a2393f9e813b8cd1377ec93375f92f00052b6a7129000527618123610121c0004fbff84bbff047bfd04326203f2b003b000c370004333d282f00042b000427bfc823bfc01fbfa01bbf9017bf8813bf712cbed13cbf592cbf5018bf4814000534bf312c00044c60fa308c18348c1144bf105cbf085479303cbf002c 13 8191 6 63 10 1023 24 16777215
def cc_2_192 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20d902c81640aa254069053c3981cc0260124364bb105784b815810890400200100080040020010002181000020000000000000 0xbf5824c04a3cc0e128c0d924bf7024000634a19a3cbf0024612a3000054c000538000638611a30612130c0a95cc0a154bf301400074dc0cb4ac10346000745c0fa5ec0f25ac0ea56c0d25200064e00064dc00a3ec0ca3da2014d8c21456a7939611131c0c12dc0b929c0b125c09921000c26000c25000c241d10481d40504d304000e01800063801b820000e39610a31000d5e53895a000d564d2952000d4e2b014a000d46337142000d3e00053a000536000d32000d2e19492a000d260d1122c0885e53805ac080564d205200044e000c4a000c46000442000c3e00043a000436000c32c0782e19302ac070260d0822000c1e1ce81dc04a38000634c04138c03934000c38c030341ff028c02024 13 8191 6 63 10 1023 24 16777215
def cc_2_193 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9054064311e18f04705fdefa273539059d6ce0622b1018808bd3a59d00e427201ce8e0068430218009944440ac0120080002000 0x634c21b5a00075600074e00074d000745c1eb42c20a5ec2025ac1fa56c1f25200064600064500063ec1ea3d79914d8c594556f92d5a012963f92558a921000c2d000c29000c25000c21235a34000544000746000745c1da5ac1d25600064e00064d000636000635000634a2214d8c5145c1c9395a7931c0c82abf3826000c28000c24736a5ca1924c5aa23c8c4954c1a938715134c0c038bf2834c1b828000c24c14924a21a5c615240c1aa3c57aa3000055c8d51540005485a794063c134c0b838bf20345a5a4800064457f948c19848000c44b39a5aad3256a2424ea2124d8c4245785a42760a3e58b232c1915eb3895ac18956aa115200054e68114d00054c11294a0481468c41450005425a113e00053a00053658a9325aa12e57a92d000c1dc18019000c150d081100075c8d535400074861334057ba3ca2095c61494071512cc14120c0b028bf182464a924b94a5ec16a5aad5a56c1625200064e112a4a04824600064256fa3e00063a6a8a390006365952328e6231594a30b3915aad2956a1294e7ed14271a93e6a893961893261393171512e56e92d000c2d193029000c25c15821c13154c1492cc0a828bf10248c394457b128c13124c0a028bf0824000c28000c248c2a5457aa38c14234c1396cc129645b195c79294c56e93cc09838bef834c12018000c14000d3c000d341ce930000c34c10a4c 13 8191 5 31 10 1023 24 16777215
def cc_2_194 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc5f83e0fc0e4bc83906a4d41a83506a0c0b80300600c01802c2580b01602c0580a088dcb312220221002000 0xa54c2a0920002910001469858128c29892613c0a309204985823c64a89261380a309004985415cc2989e2bfc4b309a031847014c2791e61384a309a248001824c2489e0e884b3090031847014c2f92f61789770ba49d85c24dc2d91f61688f70b2478e2d12dc2b89561584a70aa251852126c28892e1404915fa24200182dc26015612c0a7094051846026000c128006090742042000c5c00062a0002d500014b9801028000c126108d708d6468001844c2112c11ac9207720900018445a4094327449076a050001824 11 2047 5 31 11 2047 25 33554431
def cc_2_195 : Nat → List (Nat × Nat) := unpackCursorV4 0xc61c41c40c02be19368668418218207e27e07c17c07c07c07637417213bc3a03433213202a42622222201a416200b000 0x6171180006091aa8252c2d1211d409660ecd2b10a68d884256c3b92ae20c93b10449b88123ec4011eb54c4e5858262e3012dc3f894e1f849560e24200182dc3e81561f00a70f605187a026000c12800609074e04385f26cc3b92c61a494307447981d028bf601200029700016b9867238c3a89a00029700014a986f058000c2a2c2455000106987745ec32a2e9ae0d740016b26b73550005a8e1d8d270e8682000a5dc2012c80029570e64a3872249c38920e0e88eb0e046d86e15db388acd6ac5570da2a372b14dad38a2b5484a585624200185d53802c80061570d80a386a25cc3391e618c49000148986725400051a60240a2fb40483a8028000c1260700a2fd404985425cc3192a606c0a2fd2048001828000c126178db30d26c986825cc3312661948f30c8251862124c0d01c5fa00d30c2050001824 12 4095 5 31 11 2047 25 33554431
def cc_2_196 : Nat → List (Nat × Nat) := unpackCursorV4 0xae09aa9629609607cd7257207206e26e06c16826616606603783413403022e12452020ca0c00a10a0043021020001000 0x61a0d7313c6a989326cc3893260f88f30ca471873234c4491860080a0003049821028000c120002d3b07a69b88525ac3812b000293b13849b89b24c00051f00028f400129389a141c10015000609b11a4d185e260c4212a607c0a2fde048000b54c4b09a00029507fc0500018245808ae622517b0bc8bb897359c4a9a89ae0d340016926b73450005a0e2509671264a2000a4dc49124800291707c48372d15dad40aadca4537122293890145aa10a0800613711e0920018454d2020e1a895000148988c14400051a11ac8f15fe250c951241d10140006090003050001824c469b661dcd9307669988b25cc4512662248f303c0717ed034c44014000609310c49846b2385d189c32a04d0001488000a34 12 4095 5 31 11 2047 25 33554431
def cc_2_197 : Nat → List (Nat × Nat) := unpackCursorV4 0xd301a6034c06607cb039407240e480c8036c4ad805b009e313c027804d839b010268da59b0033065228a40130324044010781080e10002000381000e 0x6300d7317e470000a34c5f09c62f44d317807000183400051a62dc0a08d64998b724c00062f62e914800169d84334d00052b000295400149d8b924dc5c11f62148c80012938b1141000c2e800615400309a000845c5b015000609b1688bd5b245ac59a2b5cc51495be69a22434956f1a28250d0400149a000a490005228002904001472000a310004a300025167a42751a2136000495000249800309a001849000c2280061042384918b0048000c2262c4d680016ac000b4ec4d1a14d4492a34248c000a3a00051b62bc57acea2b58ae156aa20a9025053962a294b431461120a100024f800127400093600049900024b800125a00181d000c0c8006054003022000c5f00062f000316f1a08b4000c5700062b000314f19a8a58c835fc631ade304d5f1766a6000b4f0005a760f0d340014be000a5bc5a92d000295c0014ac000a53000527800293800149a000a3f00051f00028ec001472000a33c4c91900028c6e5e2bf67415bad70abd50c54c00129f8b214d0004a5800252400128e0009450004a1e2b450689227f3d113b8d009bbf6c4cc00125e00092b000493800248c0030be00185b000c2b800614c00109e00184d000425800212400108e000845000421800610400307e00183b000c1b80060cc00105e00082b000413800208c00303e00181b000c0b800604f1564a980c028bee8126228d2000168989726cc3b1320002933112490000a44c32920602c0a2fb80498a826cc050145f6c0930100517d8024c4b0ae61d455300e0317d7014000c1400060930cc690000b44c4a93661d0990001499865248000522622490314c2918a5144c52024000611300a0517d60241ff01462840900018d988b35cc511aa62509b30e44c984324cc2011e62248e3124469865230c5001c00060d3006050001824 15 32767 7 127 11 2047 25 33554431
def cc_2_198 : Nat → List (Nat × Nat) := unpackCursorV4 0xd101a0072836383c7018c071806183a93548155e6ab805700a414e0d1c003702307c6000b8117002e003c407010b0616002410480090002200008000 0x18de12c5a79a62cfc8e31ba468b271549b00a62b7c4f00032783ac130000c1a0ed41400014701d823001d01000065793542a47a314a000ca300064f800326400192e0d409163681794e80b58d90564d48290006138001094000846000c2100060f8001074000836000c1963600b86580558d70260d2811000607875803a3ac138000c9a0006150f6409800183ccb522fe5a516f2d08af9644530005afe580d6f2a86b4000b57ca89ab653cd4c00169f94c34e0005a68002d1c00168b844343c1c1a1652097f2604bd92725bc8992d644495f2084ad8ff253c7a129000291c00148c000a45c2211fe3cc8fb07047b73415fb3c8add6cc55ea902a745014fa250a6cf4c52e36628f1a61457ee8a1bb084fc001276000937619099e3bc4bdc9025b8eb12bc72094e38c49f1be24b8dc12359e890800617d4e40b60018574d3829800613d06809600184738682180060fc001076000837000c1980060bc00305b8db02bc6b014800609c00304b8d50231d5810800607c6540360018170d18098002d6000147811c230000c1e63480c31988bb8c44550005ab0002d54ee469d84034ac651a31dccd080014ba000a5500051e80028e400146a000a31b3c0acd51c546b6427b8d3139c6889ad9d44c40030ba001855000c1e80060e400306a0018310005a8632d1771868aa000b5e0005ae9dccd3b07c6958c53463b91a100029771744b4000a5600052a80028f7174474000a3900051b00028d4001468000a31b3b8acd518546e6227b8cf139c6709ad5104c40030ba001855000c1e80060e400306a0018310005aa63311a31968c0000c5cc6522c000315307c8a18c925800052a00028d318e6b8000a3cc429180002d700014b8000c6cc20234000319318a8c18c4458c61a2800029b31844c046b230 15 32767 7 127 11 2047 25 33554431
def cc_2_199 : Nat → List (Nat × Nat) := unpackCursorV4 0x920a48091063c28e063808c0a3008c023007c4181c5e097805c094c953014c04f11207470518146011414405100218c6c61a046801a0001a 0xc2125c235a34c7ea5c000654c7ca3c00064cc7ca5c000634c7f35ac7e356c20a5ec7da5dc62a46c7d245c4923ec7c23d72c92dc7b929c7b1255a2121000c2dc7a829000c251d882100074dc1eb4a000746000745c2fa5ec32a5ac42256c44a5200064e00064d00063ec1ea3d79894d8d514500053961a13156e92d57b92963c1255aa121000c2dbea02a000c291cd828000c26000c25000c24000c21c7712872a924c76928728124c7926cc78a6471da548dca4c58aa3cc7613872a134c78028000c24c7725c8dba3cc6f124c76828c1cb4c8d4a54c7623c59fa3079915c00055463f9340005440005340006445a4150c7535ac74b56c7434ec1cb42b9b25eaa6a52a25a4d9a624a8db2468d4245761a3e5aaa32c7395eb3d95ac73156aa515204a14ea2594d00054a00054665e94500054411214257d13e00053a0005365aa13258a92e59f92d1970290d5021000c1dc72819000c150d281179935c0007545a023c8d395472a12cc6e92064e924b9d25ec7125aadaa56c70a5204a24e00064a00064611224256ea3e00063a0006365b1232b9a95eaa61529ea14a8da14673293e61993272a12e56f92d000c2d196029000c25c700211968190d4811 14 16383 6 63 10 1023 24 16777215
def cc_2_200 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a80a80a80a809e59e09e09e09e09836d66a15e65e05e058358056156052252052048548046113a1201010e10a2005 0xc8792a64708f323625191a124000c120ed44b322c031915014c1f92b643895719448d926245c3991f64948f5cbc25b92212ac90894e4804a323e24d91e125c8e8922d1848400305b91902ac8c014e45c0a322804c001825000c120ed00870846b983b3680005b26448d630824d990e258c81128000297322025190f0280006280002973216050ae045461712c00029532100b000185400041a643917b0808ba000b5d3b99ac8002d54ee46a390d34dc861a280029770ca4b2000a55c40928e42892721248390715db3d8acd6d455720c2a367c149aa70a080061754e80b2001855c82828a9d412535608390325c00052663e4d700014698fb36cc811b2640495320049984023c 12 4095 5 31 11 2047 25 33554431
def cc_2_201 : Nat → List (Nat × Nat) := unpackCursorV4 0xae4d40e8873839c04d06603300921c902481240900c4110487433809b04d806423201900b84389181090c4802400630300180003 0xca1123650491400309b93804ac99823000611400308994002ac9f8130002953084478001854c2112c64dc12326408984245c2359ae00060d15c28a0001844c9c12c64dc9200030880019481dc9a664cc563264270001934c1f22f63ed17728e6bb9463550005a69dccd2400168a772341ca292d650c96727c4b193b256c9e928800293727849585b249c2c92464ec91800148b889241b3e8acd53c546e7429b93a149c9c8a2d5285054ec0b29ac051000c26e4d812b26a093934048c9882300061140030889a9041c8192a64b04a3252050000a4c00051a64b09732204a992925cc8792a64bcdb321c6c992e254c9692660f88f325625192a124c94014000609000149992412800051a648c4e3238071910254c92122648c8f193a24991b028c8b0122d204b3234031915014 13 8191 6 63 11 2047 25 33554431
def cc_2_202 : Nat → List (Nat × Nat) := unpackCursorV4 0xc21be2be0b83b80b42b40b21b20ac375c72172053052040940040026d2412402401481021000c20a1062060041021001 0x32b002995e144cab8126108d732b4051956024ca01ae65688d32b006993f35ccab8a665584d328a6bd94b35dc9f1ae6448d571fc6a4000b460005a280029580014ab95f24ecae926e5709170764858fe23dc1d91d65288db2b646b859234a278a6c6bc5171d4272b52131000c2e800615400307a001835cac8156554098001468000c5ec21a2e8002d672a66a2000a5eca912ee4ec93b1f8484000a3600051ad1384f635c26b8e91295a889080060b400304b93d36cc849b265409732024a984324cc2011e62248e310246983e2300005ad6538d5b07a69c000b4d000523000291400146d94d235c4d91a00024e800126d8e81295a809080061532966d194a3580005aa64bc9a31f64c183f254ca482c00061500018a98f9248c7e9220006110003088001854ca20140006110003088001a44 12 4095 5 31 11 2047 25 33554431
def cc_2_203 : Nat → List (Nat × Nat) := unpackCursorV4 0xc05d80030006000c00180030005d06ba016c12d805b00b601601ac005800ad074e19e57154f22103e0c5c40b8017002e0040388000f021a080460001 0x2e886bd98235aadf1ab6604d495ba69c22534a0481a32b88d08001492000a4100051f00028f4001478000a3900051ab0e48c800146373e15eb408ad56e055aaa62a543d14e9eb0a537c4519fc028400093e00049e80024b80012540009290004930002489872242c37120000c1f00060f4003078001839000c1ae6000c800306397f030000c0e800606400302a001811cbd11e32a08d32f2250000924cbc0140006092e7e290000944cbb0240006112b766b99733500004ae56e45400030b9972050a1a89665bc06000302800093900049880024b987024400182e000c16e5f4d3f2f869797b347cbb9a1e5d493f2e8497971247cb8121e5b88fe7ac476df1237736119800253c0012960009470004a180024fc00127600093900049b80024cc00126200092f00049700024ac00124e00092361b891000613c003096001847000c2180060fc003076001837000c1980060bc00305c00182b000c13800608f2da04400081f00040d800205c0010279ac45fcd522de6a515f3448a6000b5fcce9af0002d6c0016b4000b57ccc1ab0002d4c0016a4000b4fc799a70002d340014be000a5b00052b800294c00149794c24a000524800291c00148c000a4300052080028dc00146c000a35b9e8afd9f856eb6e2af550153a288a7cf5452e37828efdf14300049f80024f400127600093acca09ce60c4e000126e000936cbf09ae5b04d000126600093100049780024ac001252000927000491b0d44840030be00185b000c2b800614c00309e00184b000c23800610c00107e00083d00041d80060e400106e00183500041980020c400105e00082b000413800208c00303e00181b000c0b800604f2006b0000b54ca393664349900014b984025800052a60f894000169983b340c601220002db325a6c0000a6cc20134000299307c4c194625cc8612a6528d200016898c7244cb38a465985132ca090001844cb18a265109732164a8000c6400062a650cdb32146c996225cc9712a60f88f30ca47185b234c2011865840a0003049886234 15 32767 7 127 11 2047 25 33554431
def cc_2_204 : Nat → List (Nat × Nat) := unpackCursorV4 0xa102258880618285061406971a4064158c14189040410104041010404100ec63b00dc43700dc03700dc03700dc032142a809042010410004 0xc5e00062ee684d673406a26b834dc2e9a49adcd17112682000a5d00052a8002934001492000a45000520dd1053733e29399e145aa90a080061740030aa00184d000c248006114003082000b5c00051a00060d02384b0000c5e00062e9ae0d770ca6b26b7355c419a8e670d27336682000a5d00052c80029540014a2000a4d000522e5388e800146d99a15db400acd6f85573322a200092961d89080061740030b2001855000c28800613400308a11c248000522000252332e0900018440004a85d0097ad044b55bc256aaa129514893980c4951bd24678992100028f8001474000a36000519665857ad002b5995156aa90a92bf053844a2940901465aa0a100024f800127400093600049900024b800125a00182d000c14800609400304200181d000c0c800605400302399023800051a2e8c4e331e26998e038000c1a5d0492000148998c048000c22661c57330c2a8f1413ccc280c000605332669f99234bcc89a3e634d0c00149e000a4b000523800290c00147e000a3b00051b80028cf31629f98a14bcc48a3e62050d6bc27ec0613b8de89be6104cc00125e00092b000493800248c00309e00184b000c23800610c00307e00183b000c1b80060cc00105e00082b000413800208c00303e00181b000c0b800604c00126800093400051e30e88c187024000183c000494b0e848400303a000815 14 16383 6 63 11 2047 25 33554431
def cc_2_205 : Nat → List (Nat × Nat) := unpackCursorV4 0xe5019273181e300c4058802a8d5500a903461a7434e019c013802641bd1f740c532c98192811b14300c5810b00140428004810802021c04000010000 0x19c235ace09ab5e7497a9984a53db24a92a9233b148f96fa46400095e11d8ad04685580012a59c014e9ec8a566fc519fc6284ba013e00049d00024d96f8264bab12e5b80968ccc0a436004200181dcdf00c800605435a022b7123c73f89666d84824a6288c9512400052f08ec9682344ac000a52a2a92766ec92a4ae48d9ba24257291f00028e800146cb8d232ba50af555854a7b429525214674389f30f44c9cfe25cae312d000c168cc40a400304b9b902119900c86bc04736e258b7a34c5b811c66d88d17782d94e914c57189e00065b00032783bc13000043600061900030683a203800051c08248c007e04000195e000cae800655519a2a483814a000ca300064f800326400192e0d709100021780030ba00085c000c2d00061580030aa000852cd982720dc12b36408c710042000c1f00020e800106c001832cd88170cc40ab36004c1ad022000c0f0ef00740032c83bc138000c9a00061b129409800183ccfc22fe7d916f3e88af9f04530005af8002d7739e6b79c835a0005abe7b0d580016aa000b4fca79a58002d1f13a686000a5f00052f00029773d649f9e424ecf0925e3d092b3c048f9d9246ce8921e11490b39e47f9cc23ece411ede7057ed062b75c3157aaa8a9d14c53e7ae2972511477f08a1bb104fc00127600093761e099e7184bdcee25b9c312bcde894e6f049f37024b9b51235b7090800617c0030baa7705b000c2b800615535a0a600184f41a825800611ce1c08600183f00041d80020dc00306600182f000c16e6d00af35e052001827000c12e6b808c77604200181f19780d800605c3560278a8354cc989c65f44d310c4699a146ccce2320002d330ca69185d3440005a066ac8e0001469992148cbe0a262acdb332227197b134cc809c65e44d17462719a7134cd291c32a08d331c271978134cd0236666d190001699889348c419a20002d03350470000a34cc68a465dc51334c2719a4134cd181c00060d00016a8001834 15 32767 7 127 11 2047 25 33554431
def cc_2_206 : Nat → List (Nat × Nat) := unpackCursorV4 0xe60f303981cc0e605b62d81642b20570ab815c0ae04e267012068e0c6053409804a0a4049a24421438a003860c40600300102002 0xceb11c0003178ee68b46b7456000629677cd7b3bc6a58fa34ec1f1a6e72c96b3ba4ac000a4dc2012480029170e6483901239c4f118e7705367b2293257145ced8a0800613506e092001845ced020e7609333ac4799d624400051a6170d733ae6a989326ccea92660f88f33a82519d3124ce901400060900018d8000c640005b200029b33a007000183400051a00060900016bc000b5d0005aae738d4b086694000b4600052b000295710649d84024ac65123619490800147d9ce23d00049cb0f84c55ca25ab9e129647892adf04840030ba001855000c1e80020d400305b9cd02a000c148f200a000304c001825000c1200060840014680009240005ab0002d540014bc000a5dc7f125672c91800146c000a3500051a67084a56f424200185d000c2ae7280eb39206c00182d000c12e7144a1cfa248eb626cbc39262eac8f3388270e7f134ce38140006092ef04799b7124ce28146708d33388478b7023064489a2bfc4e01268b0000a4c 13 8191 6 63 11 2047 25 33554431
def cc_2_207 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0057a8ef00dd02a034a33d2442480480290011c0a38047008e00ec61d803b007208b06948329005004a001400230a460034b06010b020a180420001 0x1252c43121572a2e88e91655c88aa11b4519331aee804d674006ab45735100052eb1089680014b2000a5600052a80029500014a20009560004aada1452ab8e28d3e113a92f89b00024a800125200092662109080061773fe0b4001859cff02c00061580030aa001854000c2880060640030220009380492280244902c444b55c62569f01254974918001474000a3608d8af2df05697482ac23a152cfe0a74f7452b3f628cfe514200049f00024e800126c00093200049700024b4003052001821000c0e800606400302a00181100062f800317b3988ba000b5fd0c1ae8002d6c0016b2000b570005aa8002d4f4266a3a1034fd061a5e820d1f404686000a5f00052f000297400149e000a4e00052580029240014879ec24200052080028fc00147795123a00051b80028d800146600095fcfe8ae800256c0012b20009570004aa800254f3f42a379e14fb420a5d71451eaae28745613f9ee09dc9704ddfc826600092f00049580024a400124e00092361f890800217c0030ba00085b00042c800215c0010aa000853000c28800613c003096001847000c2180060fc003076001837000c1980020bc00305a00082b000413800209400104600181f000c0d800605c0030279e23580005aa00029731124b0000a54c1f12867a89333be4899f7244cfa9366754d200016899e925ccef12a000293307c490000a44c4492067cc5233e42899f1048000c2267b812800308c000c5ece722e800297b3de4bb9ed25c00052700029371f84759dd236ce0894ade048400305a001825cf192c617094318a488000b440499ac00028f185c46000183ccf381867a917b3d28a4000b5e3b99ad1adcd580016a588934ec2e1a6e5409270d0482000a3dc4091c80028d70ca46345513dcf409ce7984d5fc626200183dcf281c80060d4e200639d824400051a678cd731f46a98fe34cc9e936678893311247985d25cc7d124675c903396478000b48 15 32767 7 127 11 2047 25 33554431
def cc_2_208 : Nat → List (Nat × Nat) := unpackCursorV4 0xee0d8ca300335d56a02d40140d27814d04960924112252400420c7818f001d023a005440a011400280030405810b0016002c00580040e06040c00003 0xcab11c00028d0812270001934d1001c687c0d344669fa2234bd109a3e878d0c00149e001a4b000523800690c00147e001a3b00051b80068cc00329e00194b0004a3800650c00327e00193b000c9b80064cc00325e00092b000493800648ef4009f68704bae5023d56c10e8ba07f3e303b93481bbfa40cc00305e00082b000413800608c00303e00181b000c0b800604c794270001934000c3228c81300030799cd01cd5da2feae916f5728afab54530005afeab0d780016ba000b570005aae73cd4f3906a4000b4fcb01a5e550d2800168f8b5346c4f9a1800295c0014ac000a55d54927ea5493b51c49791324ad46923ea1c91b504487879242ce791fea048fb39047b79f15fb430add72455eab42a745c14f9f10a5c9a051dfd0286ec613f00049db5544e400126ec57133623098e9f44bdd3025ba7a12bd3a894e9d049f4e024ba6c1235cc090800617c0030baa7805b000c2b800615535c0a600184f41c825800611ce2208600183f30d81e80020ec00106e45e035000c1980060bc00305ba6b02bd2b01569440a746e050001827d12013000609743a049a1c0231e3810800607c6680360018170d88098002510ee48bd84045ac1fa2b1ae114b41e6b5a0b3560005a30002d1400149a000a49000522800290400147a000a359330a6e86852743228b3dd141a2d89ec9884d400309a001849000c2280061040030720018310004a60248d40122460000a34000c1a00024a588a243a0e45ad0522b1ae0d7b0ca6b58843563b91a90002d3800169a000a4dca9925000291800148a000a3dca991d00028e400146c000a3500051a00028c68b429b260145a2b89ee85c4e742c26afe5131000494b110484003092001841000c1ee8540e8003073a14038000c1b00060d400306800183100051a68480e0003069a1146c00052663f0900001689a0f46cd0723060fcdb00016d0000b64c329b068348e0001468000b5c0006b661015a0001ac9884560d059ae6828d400014d9a09260235920681cdb340c470000a34d0289c68104d340607000183400049a310c9600014a8001854 15 32767 7 127 11 2047 25 33554431
def cc_2_209 : Nat → List (Nat × Nat) := unpackCursorV4 0xc426203005800be0de06b8ea6e5202805208900480240108684042020050008004001d0ce807013801b040360000000000000000 0x18185c000454d1f83c000434000638d1ea300b28440740440b21540a605c000454d1d84cd1d044d1c83c000434d2834fd27b4bd26b47d2534300064fce6a4b000647ce824300063fcb0a3b000637c50233bd094fb4414bae5947aae143a2f13f9f213b9369377f513376392f00052b6ab12900052762c123624921000c4f000c4d00044b2908472700452b6843d2483fd2383bd23037d2103349982f47802d00042b00042722f825d20823d2001fd1f01bd1e017d1c013cac138caba48cab238d1b038d1a834d1992cd19018d18814d1712cd1614cd15944d1512c624230d1302c000f5e00075d000755ce4b52caab4a000f46000e5d000655000e3d000e35000556000555d1a14ed1814ad17946d16942000d3ece493d000d2ece692d1e412c000c39623831d1481dd14019d13815d12811 13 8191 6 63 10 1023 24 16777215
def cc_2_210 : Nat → List (Nat × Nat) := unpackCursorV4 0xf407613a05c43de16d0b681ac2a0dcf067033419611bc0d806c03601908c8064026313009023451808c006003000c3030c006000 0xd2fa4cd2f244ae623cd13024627a30000538000638626a306271305c5954d15014d2c03c000c24d2c054000c24d3435e00075d000755ce5352cacb4ac5b346000656000655d32a4ed3124ad30a46d30242ce823ece523d6ac139626131d2e92dd2e129d2d925d2d121000c5dd2c855d2b83d230035000c26000c25000c241d40381da840014818000638021020000e39625a31000d5e000d5d000d5c51515a000d56000d552b6952000d4e41e14a000d4638b142000d3e000d3d00053a000536000d3522f934000d32000d2e19b92a000d260db122000c5e000c5d00045a000456000c55000454000c52d2a84e41d84ad2a046389842000c3e47983d1e003c00043a000436000c35000c32d2982e19b02ad290260d9822000c1e1e501d00065cd27250cad238000634d26138d25934d09038000c3426e84426e1543fd05c000454d2403c00043427305436c85c000454d2283c000434d2202cd21824000554000c5c1e083c000538478930270854 13 8191 6 63 10 1023 24 16777215
def cc_2_211 : Nat → List (Nat × Nat) := unpackCursorV4 0xf62e0be00dc2cc8cc0cc0c25c2093882880180080047d4604414022e916c1601601221201200c30c00c0025020001000 0x1828000c123a349935004b9a7f254ae79262df08f34f6270ea2134d2e81c68a40d34fc050001824d3e12669bc4918a8481a7b23c5ce91800025216f4280c8f134d2e01c68a00d01248a0000a4c5a40a000061334f008161d25aae712b5180939fdc484ec923e5d6119046c5780012b400095611d0a969e453a7cc295a771467f60a12dcc4f80012740009365d58992df04b973a25a00181dd3b00c8006054366022000b486281a02e788f18a6280ea212cd37090696c0a344e048c9d12408d92f00029680014ac23a252a3112769cc92a4e248da7224257191f00028e9ab4472000a365dd1195da08c577246168915aae68ab517c539fda284eaf13e6ad09cb1644c98a2262ea212e57289680060b466c052001825d38810e9bc4b00030500018245ce91c69b88d17142c962e14c57289e69680e344a069a6d018000c0a00065b00032c861c14c2300a200064f00032683ca130000c360002190c3a098000844000c1a69a89134d208995a238d3389c69984d32164a9a4e23cd32094698c49345c049a33024 12 4095 5 31 11 2047 25 33554431
def cc_2_212 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f1e3c08f023c08f023c08f0214a85018a360097825e0168458095824b2d0c8430108141050404100a582900a0127049421c241960210002 0x1246a0ae734000051e4fa45218ac24000183cd4f8186a749275384833e9239755118e58c4e7118263a9b12ed4d0916a640bb530045aa845ad53a2b1ae0d780016b4000b563b91a96194d3b10469b95f24acb1124e2e091b116482000a3dd5311d616c8e70b24718b823600051ae2248c67d0292ff0141a3109eea904eb546273aa2138d5009b6a784d752e268fec1316ad894b15448400307ba96039000c1a9c4c0c750c489a9212800051a69380e3524499924244d3201468c80934c6051a31024000c1400060935286b9926354c851326a4c9330ca479a91128d4809269880e3460069a8f028000c1263f8d600016a995c348c4192e649892350a481a61028d178120002d415cc6886b845e00062d0003158ee48a5a8c35ad459ab6498d3b08069a000a4dc1f124800291712448392e239c51118ea285367cc293271145d448a0cf9c4e5fde26200184d41d8248006117510083a8624c00051a00060a000304988235cd429aa61c899350849984023cd3001c68b40d35060500018240005aee738d680016ac000b5500052f00029770ba49d83e24ac62923622490800147d9ce23d571896adc44a591224abab121000c2e800615400305a001829000c1280060874f8250ea3124d2f81468b00934bc051a2b024 14 16383 6 63 11 2047 25 33554431
def cc_2_213 : Nat → List (Nat × Nat) := unpackCursorV4 0xe00f68b19e6b10557169a292c1248247047a28f009c8338026a0cd401a803402582058b0a0211060e281808300040408000810100020004000010000 0x6b08930003489aae158d608940002493580051abf024000da78006d2c00368e001b43d62927eb1092f58648fabe243000d1f80068ec00346e001a330004a7800252f55a2940009490004a3800251800128600094100049f80024ec00126e00093300049780024ac00124e000923bd1827da2c12eba208f55f043000c1f80060ec00306e001833a32017cfac0ae4ee04eff202300040f800206c00102e00081300062fea051780018bbaeb35fd751adeba4d5f5c66a6000b4f0005a68002d2f5b8692000b47d6b1a28002d0c001682000a5bd5612d00029640014ae000a56000529800294400148e000a4600052280028fc001476000a37000519de8857ed142b75d0157aaf0a9800253c00129a00094bd690a4800251f59e28a0009430004a0d18c4fe7d42772761377f889980024bc001256000927000491800617c0030b6001857000c29800213c00109a00084b000425000612758e090000847000423000611757a08800084300042080060fc003076001837000c1980020bc001056000827000411800607c003036001817000c098002d731fc6a1a07254d28014688c0935686d9a843480005a26aa09735184a8000a4cc2012400029130ca481a4f028d110120002db35266c0000a6cc2013400029930ca4c1aa724cd4592269340a3442049a4c028d10012692c06343e029a120282048126accdb32b6690000b44d089226ae052356e289ab6048000c2269280a343c049aaf054c211aa6ab8150003069842450000c2a69a80a0003048001a44000da68006d1755e493aae2410004a300025174d227a001935ce722f00031775686b3ab33510005a6eac8d140014ac000a550005236ac49173da489ab01490004a080061740030aa00084d000425000211800308baad044d34015000609b4ce051a36024caf124699806346a02995d358cad9a40002d135284b1882250c651226aac523554289a65028d1a0120002d1354a271aa1134d5291c32a04d1746479aa1128 15 32767 7 127 11 2047 25 33554431
def cc_2_214 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4027c58762181860210284020c16969a0168019044a692804904c583100c403100c403100c402b180e80300042000400000000000000000 0x499ac00028f012246000183cd6f0186b8917b5c08a585f35e3b99ad1adcd5b1126a4000b4e0005a6800293400148a000a3d00051c80028d400146346914d9410a2d19c4f75be273add1357fa89880060f4003072001835000c188002d70001469ada1340004a21dcd17707c8b26b7455c20a288002d780016bbadb34ed6c9a100029740014b2000a55000528eac892800148c000a3d00051aeb605767dc2b3284155d6b8a8d1a04f650226a00185d000c2c80061540030a2000938049a2c0244900003099ad4040d581ad0002d5af4c4bd4d42529f812549fc918001474000a365bb8af08ec5682342acbab152d6a8a74fb852b5a628cff514200049f00024e800126c00093200049700024b400303a001819000c0a8006044001268ae345e11da2d04691595d08a5ad134da339a4ca10d175a0682000a4d000524800291400148379b15eab08a9000253800129b3ef13a93f09b00024a800124c00184d000c248006114003083acb23800051a6b284e35922683b9038000c1a6b38d3f59a697acc347d641a1800293c001496000a4700052180028fc001476000a37000519de9453ed182975d2147ab00a1d1944fe7d827727b1377f989980024bc001256000927000491800613c003096001847000c2180060fc003076001837000c1980020bc001056000827000411800607c003036001817000c09eb184e0001269aaf158 14 16383 6 63 11 2047 25 33554431
def cc_2_215 : Nat → List (Nat × Nat) := unpackCursorV4 0xab0156029435280a5014a027c34f809f013e026434c80990132026404a05861c5f5cb41118a1f08380c6810c0214082800481018f030006000410001 0x11ac8e0001469afe138d7e89a1a000e0003069afb238d7d11a08a44e014026867f038d7c81a6bdc8e35ec46822913805009a19f80e35ea069af3238d7911a6bc44e35e0268001834d859a46c24d1360e491b0524433e8a46c0c510db40d896d05c000c266bfc0f35f8069af802cd7a0126bbc0739048bfc7c45de3d22df1bd16b9188afc88456e41a2af208d7f8fe6bdc7c35de3d1a7f1d4d3b8de69bae325fd5a92de80895f3e04a79a224fcb2125e2ec91f146487c6a23f00051ef1908ef8ba475c59239e2111c71048df87246c000a35e1a11a70a48cf08a4637c415fb508adda34566bca2af56e153ab10a8d27453e7e22972891477fb0a1f07c4fe8d427bc1713be0189d6ffc4e77d8271be9137de609b6f244d7752269b9413379c098bb284bdab8256cac12762d091aadc17d4f20b69ec0574d7829a1f013d07a09675a04738b821ee180fc00307bb7c03bdac01d6d4c0e767e071b3b037d8a01b00060d7618069aee03333d81898780bcb360564880271f88118e2c07c6700362470170db809e3f491358c088000c5cc1f22c617d1500018a1ae2358d6d9aa6bb0920001489ace058d6282a67d4d535684d1acd058d6202a67dd1b3598091ac3044d658246b04113594091ac0044d709a46b68d13592091abf0441dc8246b941135c08b1ad94540005ae6224d630826a8000b50d599346ba08e0001469ae7138d7309a6b2016357c0a9ae4038000c1a0002d135c226800094c 15 32767 7 127 11 2047 25 33554431
def cc_2_216 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81f403a01d00e80740370db80dc0681a5bb2c09604b025812c09604614f506453201510a804442200b185801850c00600300006 0x4a2cd42d200b1564050d8e9a6ec70d2b63668db1a345b48124ec64905f1c0b951404cd8b81e6c580b0003049b0f01cd9b22eecd516b6728adb37455d8992f6cd897762449db3524dd9a11f6bbc8f4cf847800192dd998956cc84a765e251b2e126000c92800649365424368e059ab1828ec9c0b7648055b23029d910146c7c09b63c04bb18024d8a810889c8f3620250001924d878146c3809362669fb1234bd889a3ec34d0c00349e001a4b000d23800690c00347e001a3b000d1b80068cc00329e00194b000ca3800650c00327e00193b000c9b80064cc00325e00192b000c93800648ef8a09f6a204baf3023d5bc10e93c07f3f203b94501bbfdc0cc00305e00182b000c13800608c00303e00181b000c0b800604cdb80b8001834d7d8166bdc0935e6039b0a03cd7d0166bd80935e4039b0203cd7f01a6c200935e20386db05c4b70266c180f3602059afd024d7800e6c100f3600058001824d7c80e6bd40508d6470000a34d8109c6c044d0d02071b00034 13 8191 6 63 11 2047 25 33554431
def cc_2_217 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4310c4298a42729c24384df27c1a5681a0681644912048120390e0380a4280a0190601806018006 0x34134cd9f238000e34d9e938d9e134000c3cd9a038d81830d9d25cd8d824d9c25cd98128d8d024000e54d98928d8e824000e44d8e024d98a5cd79a3c000d24d93028d90824d98b4dd98345b48849ab2841d8813cd7912cd92818d90014d9693cd8812cd96018d95814d94a3cd94128000d24d87024d78a3cd93128d92924d87024d8e95cd8e14cd8793cd7812cd90818d90014 10 1023 4 15 10 1023 24 16777215
def cc_2_218 : Nat → List (Nat × Nat) := unpackCursorV4 0xf817c03d05e80f407612cbb601ae0d702a06ca26403201900c806402f0d702b805c02c09600b005802c01504a805402809400028 0x251c6a1693158b49924ed749076b6279b5a134d788966ca40536ee8bbb7645adbd22b6de11576a46bdb7735dda89a76dd8d376e647bb7223adb891cedc08e36de46db6e235db691a6da88c6d242b3566151db389eed904eb6c6273b62138daf89b6d784d76b8269b59131d8681b6cd00d40030683a202803080c00028e36aa4600d102055c0af20285693da2ac94d15243e8a71ff8528eb628c69a14230f89f16744e891226c3f31321c60970cec4a849024c1ba12231b02f00061680030ac633052361827000612800308c699042dab81f00020e800106c3f2032dab0170ce80ab6a804c1b902236400f19f407529c089b4f03cda701a1a6c1536940b852d054da282e0b94153686471b42230da91a7ed44d2f6a068faef343d72127ead892f40648f9f1243cd191fe5948ef17846f8a4233be38a7da8c52ebce28f570143a4f89fcfcc4ee51a26eff8133765897b5744ad95a24ec5b1233f7027a02812d3da08fb4d04352181f9ff80eceb606fb4c033da5817ed240af69004fb47023da300fed1006f68202fb40013 13 8191 6 63 11 2047 25 33554431
def cc_2_219 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4285822007c5f0785d1705c07018451140501044010040100310c03008420080110401004010004 0xdc0a38dc0234dbf938dbf134d82034dc2b48dc2344dc1a48dc1244dbe94cd9a14433e940000c44dbdb5cdbcb5c113b54113b44d79234dba938dba134d96834d79234db3138db0934d88034d79a3cdb2928db0124000c24d79a3cdb6128db5924000c24db4a38db4234d78134d8b834db3238db2a34d78134d87834d78a3cdb0928db0124d87024 10 1023 4 15 10 1023 24 16777215
def cc_2_220 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2144262cc0981302334608c1019972e450c899102203c8780f01a4340518a00e601c0000000000000000000 0xdcf238dcea34050134d78838d87834dcda38dcd2347a0938dcc934113838000c34dcba38000e3479d138dcb134113838000c34dd3b48dd2b447a2a48dd1a447c696ca8995c79994cdd093cdcf934dce12cdac848d8a844dcc018dca814d85234dc5138dc4134d88034235a38000634dc8138dc6934dc0838000c34235a3c000634dc7928dc6124dc0028000c24dc8238dc7a34d83134d87834d8423cdc6928dc6124d87024dc5238000e34114938050134dbf838000c34114a3c050234dc4128000d24dbf028000c2443d36c55ab5c36434cdc9a48000e44dc9238dc8a34dc7148dc5944dc4938dc3934dbe848000c44d86834 11 2047 4 15 10 1023 24 16777215
def cc_2_221 : Nat → List (Nat × Nat) := unpackCursorV4 0xb035706b81542aa05502a815409e34f026853409a04d025852c09604b025811468a01ba8d805852c011148803051800618300006 0x225a8b97ab344de10a46f04513780091bbf044a409aa6ef09319b0489bba15c7478aa6ee4531c7e289bb8018ddb80a32a8d6376a6a1bb105c17302a0914d6375e6a0237348dd71a06eb44f3758261bc834fde39a5ef18d1f786687bbe24fb52125da6092626c48f2d424395c120eef48fe7e8477135237afd119eb9853f56e297a04147cf90a1e6904ff2cc2778bd137c52899eeec4bf76c257bb4127dd9891aae413d4f40969ee0474d8021a1f80fd07c07675c03738c019eec80bf760057bab027dd5011988007cb3c03648a0171fa009d454533750269b9e12cdcd80c6e5c051f1e2b9ba613cdce8966e68060003029ba413cdd10966e80493732031b9601423591c00028d1e8e271ba2134dad81c6c580d08d6470000a347a309c6e804d36b4070001834 13 8191 6 63 11 2047 25 33554431
def cc_2_222 : Nat → List (Nat × Nat) := unpackCursorV4 0xd006316f0b780bc05e02f01684aa2d502a81540aa05112881440a204c157bab815a085a02801400a005002800050000000000000 0xd709266f808f3788249bdf028def0126f6893373c479bc4124db08146c840937b4695bd9346b4e124ef609077a82b9bc513cdce8966d80063640029bd434dde99a2da6c5277a428389615cde809e6f144b379e031bce014df1a2eef8916b7ce8adbe5455b4d1acef90d477904bdbe325dde39276f889377c247db9c23d7a211e6f744b77b8255bdb129deb8946f5849b7aa24bbd1124de6890ee2c0b76be055b82029dae0146c7c09b67804bb18024d82810b25449045004914435e11d9ad5a64d642346ad32335295c9a8cc74d41e6a69c22534a0481a33dc0d0800147aed023900051aef2c8c6f542bd6a415ab4c8acda6056226c2ad571152ab38a8d20053a7e82951351467fc8a151d04f9e6627aecd12e6af89532b84998bc24400183d19d01c80060d779406238e01d19e00c892405437602222923cde28946f104935e0051b0e024 13 8191 6 63 11 2047 25 33554431
def cc_2_223 : Nat → List (Nat × Nat) := unpackCursorV4 0xa805402a014c1a40d202901402a004e0a7013809c04e027013809814c012508823e193309804032000d0c40a1430418008000000 0xa7a0a23d645537f2051bf8024dfb0a633b05137e0471bef230dff1a7eff4d2f7f868fb9c343d73927eae092f40a48f9f3243cd311fe59c8ef17c46f8a62339cc8a7cf0052ebd028fbfb143b2289fcea04ee52026fbfa133dfb897efd44af7e824fbf312355d027a9ec12d3de08e9b104343f81fa0fc0eceba06e719033310817967c0ac91604e3f5023df900fefc406f7dc02fbed01394b9a85a705625284a169b158ab48a8531d1a25348c0f4834cdf591c6fa88d2d342d1568160a3a09e6f844e3746261b5e038d8f01a6fa09737b2251b1b024df312e6f4c49363404929124cdec0946f484936ba051b1902405012a6f5049363a0480a0244ded0946c700925226a1134158 13 8191 6 63 11 2047 25 33554431
def cc_2_224 : Nat → List (Nat × Nat) := unpackCursorV4 0xd206903481a40d20690320b60cb005706b81581aa0d406a01500a024c126013009024802401200900441218299d4c0230d102022 0x1c1c238e0d91a6e904d3834071c19034e0f1a47074d12d3a4d156a260e0c1266f84911e8a4814c71689b78b045085136c6091b23044e0b1ae7050d704526a8229344dce91a6f404d3820071c0f034dce91a6f144d36cc071b26034dcf11e6f104936ca051b25024dcf11e6f8049380e051c060249488a270491778228b5c15456e09a2aeff8d7b8246bbbfd34ee089a6f0388f781a475c0c239e0591c70288db81246bc08234e02918da745678082a3bc3136df089ac4cc4d371c07bb6403adc181ced880e364806db3d035d9101a6c1c0c55fe251c02028000c1201880b2f924bd3c025aaf412b53cc94a94049d3a824a9481233d60909d9c47cd6023a65791b317c8c9e022bc23b15a08d0ab3bf8549ef229c22514a0480a33d5c50b80227c00093a00049b31744c9efc25cf4512d1c78168cf40a449404a1bc021000c0ef00006400302a1b9011 13 8191 6 63 11 2047 25 33554431
def cc_2_225 : Nat → List (Nat × Nat) := unpackCursorV4 0xad02ac2a90aa01a8022dd8b022c08b021855ea1780591550554013864e0120648010863c18b8e2a1098420186861a0068014185000e1800e 0x1c3e25cde989200029537a8248000a44e1e22ef0ed16b87e8adc3d455e1c12f70f097786e49dc3b24de1d11f70c48f70b247969e159ab58a8f09c4b7814255c1d129e040946f5849b7d424bbd1124dd289080060b76de055b84029db68146cb809800304a001824d8481091ac8f373a251bc4124d79014000609387069fc3734be1b1a3f0d4d0c00149e000a4b000523800290c00147e000a3b00051b80028cef9429f6a514baf48a3d5c850e94227f3f513b94989bbfe84cc00125e00092b000493800248c00309e00184b000c23800610c00307e00183b000c1b80060cc00105e00082b000413800208c00303e00181b000c0b800604f866479c30128e1709270b00a0003048000a34dcf09c6f144d35e6071b10034c2c11c70c08d04522700a0134db601c6cb00d30a6471c2e23411489c02804d36d6071b2b034c2791c70b08d380e271bcf13411381c00060d3092470001a3411389c00064d380c071bce034c2d1a470c8d1312a4d99e925c00052670c48f380a291bcd144e1789470b44936d4091b2a044e1581470a809374c469bc5134e1201c70840d3750479bc4124e1181400060908d6470000a34e0e09c51d84d36d2071b2803423591e00028d3836251475124db40140006093848471c23234e0d09c51c44d044e07000183411391c00068d3842270001934e0c81c51b00d29346d97ba35c7bf1a670a092384e489c26238e1291a70605228e8289bc3134db38246c9c113844071c20034 14 16383 6 63 11 2047 25 33554431
def cc_2_226 : Nat → List (Nat × Nat) := unpackCursorV4 0x8509a1d660994163090624101040410100140010003d0cf403d00f403d00dc63700d423500d403500cc23300c423100c4009a00480100001 0x11acd137b4269c5f45de2f22d718915b8c08abc5835ee2f9aef15cd3b8bc69bc35236e1d11a80028d2d3e2b356c151e1409ef0344eb83c273c0b138dee09b6fac4d77ae269ba7131dc981eedc80eb70a073b70038d9981b6cf80d765e069b0b0310004a22c004f16ce4600008541d281e6ba0d7b2b66b5a06356cea9a966a0d3b2946958bf346c331a161049780014b4000a56c1f129620c938001494000a46c3292162248fb0b447aed213d6b089cb2c04d58c0262ed012de2e094f16c4958ba24262303d2d001c92300d47ec06200182de2d01480060947e40439d6244c3392a71500a38a6049c5125c74812a7140931c80489c4f028e2701271305319b4289c4825c30692a7118170a160a9c5834fe2b9a5f158d1f86268793c24fcad925e81891f8aa487aa623fca511de2fc8df8a44677cc14fb530a5d7a851eae62874a213f9fb09dca584ddff6267c4d12fe25895f12849f892246abb04f53e025a7c011d36408688003f42001d9d780dce34067c4702fe22815f11009f88604639001f19f00d893005c37a02785b34c00051e70e88e3864461c09138dea89a6db80e0003069c4025c 14 16383 6 63 11 2047 25 33554431
def cc_2_227 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa0fa0dcfda1c6ac60c41c21c0195692192092090190072f6665a64e642626e2602602602601c50c80c0082080042002 0x1c7e456e3da2a9ae0d58ee46aa000b54e3c1a771c0d378be475c3c236e3e8accdbc547824275be3136dbb81d6cd80db8f26b9c7056ce39ab271ed1938f06d9c57238e1b91a6ff44e378e269b51038d8901a71e4d500016b8000b44e38a2f71e11778ee8abc7645235b9ab71dcd54ee469dc7634d00051ee2048e400146b865231a640acd424545e6a27af761398be89abd5c4c400307a6bd039000c1a9a640c78e46b9c72344e3a22b71cd1578e26bdc7035d3b99a31dc8d14001689c5e23ae1d91b5a80566ada2a3c1113adf109b6dd80eb66a06dc6923800051a08a44e0140269b75038000c1a08a48e0140469c6813800049a6dd00e0003069c6723800051a70404e37be268227038000c1a089c8e0003469c6613800049a703c0e37bc0699a036cd701ae6224d338ca490000a44e1a91a70385237ba289c6e138e3689a6dcc120003089c6c038e3581a70cc8d38d2271c68134e3381c71980d38ca699c3a344c2d1a00002913818291bdb144db88246cc81138c66b9bd9134e309ae6cc00d08d66a9b31034 12 4095 5 31 11 2047 25 33554431
def cc_2_228 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb0b920b2406480c7057c26f805f00be01760ee01db81b7016e02d01cd1a5192a201204a400420c8400d469a802f0c5e00bc0100f16142a045008014 0xe4f8b61f8c5800030c87dc05451e02200061739300a000185ce4b82818d55b0ec68d89f536ce4e93672709839362d9c9a160000c2e72541439304b9c97150e4b02e1f8c5a392a2c800186c1da81400028e39224600a30205200ad27cc558fd22947611462d189d123c4d872425c1c2122000c2f1a64168d880ac001852000c2718cc128ec808c001842e4981f00020e800106c3f8032e490170d000ab92004c1bf02231a80f1f8c0779928bfcc745ee3aa2ef32cd7f9946bdc7f35de659a7f328d3b992697cc7349e461a1f220d0b906683cc625f00052ef2f896f2264b3cbd25700052af2e894f96c4a3ae924fd5c925e82091f3e84879a923fcb411de3048df14e467cb515fe590aef2c056e7042b3cab1579720aaf29854f9422a37ce14fb538a5d7b051eae82874a313f9fb89dca704ddff8266ed312f6b1095b2c849d8c2247ca005f000c2ef27816cfc40b3c99057000c2af25014f91e0a2abc04f53e825a7c811d36608688103f42081d9d800dce3606662402f2d0815923809c7ee04639101f19f80d893805c37c027c7e45ce39a2c7234db38ac471c36234dfe09c6f184d36a0071b11034e3191c71008d382c271be8134dbd81c6ce80d38e68bdc7645de459af7228d779126b9c8034ee3f1a6f1888eb87e46dc1513adf389b6de80eb67206dc61238e1f11a70504e37cc269b79038d9c01a71f917b9028bbc8735ee431aef214d738ee69dc7334de3011d70f48da7102b3c84151e0989d6f944db6f0075b37036e3823471f91938e88a9c7134ce2c11c70e08d37fc271bc8134da901c6c4c0d00016a8000b5c3b922f72051778e26b5c78359e401ab7204d4790068c6b7345000526e24892400148b83e2418a20a6be1052666228aefe141000c269b3412400308a633041 15 32767 7 127 11 2047 25 33554431
def cc_2_229 : Nat → List (Nat × Nat) := unpackCursorV4 0x834bf15f80fa17a1bc85e02ee15dd2d0d642b203fd1f04e0c6c23601b00d045692b01580ac04e423211808c04032000270046001 0xe629b66494d800014c990c254d45922730c4a3984249cc0028e5f81261015b31888d9a0b36c00052e72ec9439784b9925368e5d9b200029b0001298b3223000042e6a4cd6b4126ad92d34ac611a3000297b0ca4b5884256000529000293b07c4958c524600052161008fb24a47ad66139632098bb504b7972253cb812563109096900e47f206200182de5b81480060947f0042f6756ce588b44bc459193a248f3545d11d22cbcd11542368a314435d1121acccdcd541286a2000a5de5a12c8002955da84a32f11568a18aadaa052abdc28d3f813a94f89b35944a996824c00185de5982c80061546800a23430190e2008f2a4552712ad9cb126c9c2130450c5926f82a963b1449790ae72a85425d02b9ca81507802b64a851b2be06d9caf26ce571304bc457394e2a1cad06ce560304a791739544b9ca915ce5402872955b27084d1ca72649780b62d204a3948050001824e52a2cf211146c824b55ed2569c59254a74919ac8474cb323608d8af3d5c569ef42ac23a15204a0a73bf852a54428c224142e5189f00024e800126cc621327800974e104b46840521c3021000c0ef28806400302a1bf011354ab6727c1a00030c9c96054 13 8191 5 31 11 2047 25 33554431
def cc_2_230 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40988031004fa59f013c06642ca059303200e38147008e00ec61cc1b9807202da148a58f04170e26104c005090706080c1000102020004000010000 0x9851ac73808f39be46000183c08d9af4b74d6a6126b32cf3588a19ab08e8d4aaf26a2f3334e1129a50240d19f18685ce623e00051e80028f1db6472000a35e7291973908c79c64616ae15ab550acd7c855aaf22a349414e7ff8a1523c4f9e6a27aed812e63409173840f800307a00183c1a301c80060d79bc065cdd031e6e01873684f1eea491cd92447b78b25928571e6a2988763644fc1ae1a64d339ac090001844e6781a7358530d782800018442d401c0ea00a146a2b49f71564418a71b24508b4e274492136000c2f18d4168c680ac00185234a827000612800308c6c8042e6a01f00020e800106c3fb032e698170d180ab9a404c1c702234c80f1af0074d7a69800183ce67018733c0f0d78291cce14435b0322920170003099d0b45fe8422f74111779928afcc7455e3d229f1bd14b9926afd03356e639aaf1e8d3fa0469dc6f34dd7512feae896f4184af9f6253cd5127e5a492f18c48f8a9243e7f91f80028f79fa477cf9239e7c11b80028d79e6467879231be78afdab456ed522b35f1157abd8a9d5d854694829f3f914b9518a3bff850f9e427f48d13de7809df3b04e79ce26fcdb135e6c099bdcc4c5dae25ed6712b65b093b19448d57a0bea7e05b4fb02ba6d414d10409e84204b3b28239c7410f9ae07e00183de6a81df3440e79a006e001835e668199aec0c4c4c05e5a502b2488138fe808c72803e34401b12800b871404f8f0ad9c7b45ce641ac71f8d439908bdc7145d35b9af1ae0d740016b9c7434ee3f1a6f1c51b39908b9c73450e3a1a6732117b8f08ba6b735e3b99ae8002d738f669dc7334d9c48acf2945470e6ad9cc526800053272f0953988251cc1028e6212e648c9439824b991c250 15 32767 7 127 11 2047 25 33554431
def cc_2_231 : Nat → List (Nat × Nat) := unpackCursorV4 0xc41be3bc1bc0ba18f68838808618608607876e56c16066005c25c02d82c02c02c02c018a104084080080080004000000 0x73dc8d39fc69988034000052200025100010b9a8435ad069ab66acd3b114684000a5ec2012d60fc9580014a585d24e000525000291b11248586523ec4011ebb6c4b79f8253cfb12563389080060b79f40520018251fd810e204d30001479cf6230e7b91e6200d239ec689876264d5412e00029339ea051cf4024a451b257d0d71eae699cf1148a478a273684d2d584d1cf124c7ba9204e245a2a122c117d144e778140006092c624b55f3256a529273dfc909db247cc6923208d8af3c00569dfe2ac23a1527a80a7089452812028cf7e142e7709f00024e800126cc671327ab8973dd44b400303bced019000c0a871c04654c8d15094607bb1a673ac9339d44816ab168a4789e73644c39d2099ce80409869ac30b88f0003079ce00309861ac00028f39c4079cdf0309859ac05c88f0003279ce2130 12 4095 5 31 11 2047 25 33554431
def cc_2_232 : Nat → List (Nat × Nat) := unpackCursorV4 0xd401a6073436405c703880f1006200c401820e9cd5203a401440a8805002a001321d424a6834d009a01183a30046008c00f44949407440e001c00007 0xe8f0a64dbd5b26ce4b1d1d2549d20b64510572a0c28876a46c319a2e2ac0d13a340b0001854e890227468570f6e2a000185400051c74588c014e040abf15e4b08a91f24528ed028c62913e1ff8990e5c4b839624469705e000c2d0006158d900a400184e31a8251da4118003085d1803e00041d00020d87fa065d1702e1a5015745409839404463301e3db80e9b35170003099d11040e8902674400b0f70091d100443db8ac7444550ff80d800185c4af022743c0f3a1c069c8245fe8122f71f1177a166b7d0835ae821acf32cd5f9946adc82353e3e1a8f32cd1f99468dd03345d7592feaec96f4204af9f8253e9f9278002937a74497d31249e981238002917a5a4878f4241cd611fe5a88ef19046f8aa233be80afdabc56ebec2af57d153e940a7cca4537a4c297d23149e910a3f47c517a38287365141a5309fcfe84ee54e26f00113376e897b5a44ad97024ec6a12355f02fa9fc16d3f40ae9b7053e8d8278006137a32097d14049e898238006117a1a0867b604144201fa10c0ecece06e71e03331401796a40ac92804e3fc0231cb00f8d2006c4a402e1c8013e6423271c118391a6a9c7645ee3822ef200d5b9906abd0a346e849a2f224d139908adc77455e839ab7418d5790a6a9c8134ee381a6f4145666e02a3c7745e3b9a2ef200d78d706bbc8034ee3b9a4f1d0d0b8f6682000a5dc2012c80029570e64a32f015d7800acc50c555ece2a200185d31a82c8006154d520a3c8145de3b22d71d115b8f68aa6b835ee409ae9dccd3b8ec69a000a3de1891d616c8e70b2471c3523600051a80028d31124634c7159abd0a8bccc4f7738274f481397a209c6f0c4da28426b1331347bf09880060f75de07468203933e01c6c340d800306a001834364018e670d9341c6b986534ce7f1240002913a02271d00134 15 32767 7 127 11 2047 25 33554431
def cc_2_233 : Nat → List (Nat × Nat) := unpackCursorV4 0xf80f42f40f40ea5e81e61e41de3de0dc1d06ce193e8c38c08a18058008008008006e96a26246206203382c32c02c0016 0xe9792274f8113a7a6b98f835000052a74f00a3a7604800094c59b118000609092c2680008541d901e13740b1ad8252c6f121e9a826f4d0114f7a05a4960251ff0966bb0d7b3c46a590034ac649a3617c9780014b4000a56c44929000293b0804958ca24600052160f88fb1f047ad6b139637098bb7c4b7a72253d3812563609098ac0f492a06a00182de9b81574d80a7a66051d32026000c1280060907fa04389245c00052674b8903a5e4998f8358e971aa651c9b00014b99df2449562363bf9172f6a689d2c248e95922749c5626642a9d2a048e948224aa9173a3c289c7d56ce9392e4d9c9426622a9d05459e3ea28df4497aa164a537324a9549233d485784762b411a1567bf0a90250539e002952ab1461120a174944f80012740009366360993bf84ba6ce25a00181de9200c8006054394022f8445c9990a67474501e668bc23b45a08d22b3cd914a5f469a0943498a19a28890d0400149aedf249000522f484906f822bd57e1529990a745105367f62752a8136000c268d2812400308bd20041 12 4095 5 31 11 2047 25 33554431
def cc_2_234 : Nat → List (Nat × Nat) := unpackCursorV4 0x121d07 0x1d3e1480004a2632d1b307c8b9adb344e9e92c0002953a82091d40044 7 127 3 7 11 2047 25 33554431
def cur_2 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_2_234 (Nat.sub p 7488)) (cc_2_233 (Nat.sub p 7456)) (Nat.blt p 7488)) (cc_2_232 (Nat.sub p 7424)) (Nat.blt p 7456)) (cc_2_231 (Nat.sub p 7392)) (Nat.blt p 7424)) (cc_2_230 (Nat.sub p 7360)) (Nat.blt p 7392)) (cc_2_229 (Nat.sub p 7328)) (Nat.blt p 7360)) (cc_2_228 (Nat.sub p 7296)) (Nat.blt p 7328)) (cc_2_227 (Nat.sub p 7264)) (Nat.blt p 7296)) (cc_2_226 (Nat.sub p 7232)) (Nat.blt p 7264)) (cc_2_225 (Nat.sub p 7200)) (Nat.blt p 7232)) (cc_2_224 (Nat.sub p 7168)) (Nat.blt p 7200)) (cc_2_223 (Nat.sub p 7136)) (Nat.blt p 7168)) (cc_2_222 (Nat.sub p 7104)) (Nat.blt p 7136)) (cc_2_221 (Nat.sub p 7072)) (Nat.blt p 7104)) (cc_2_220 (Nat.sub p 7040)) (Nat.blt p 7072)) (cc_2_219 (Nat.sub p 7008)) (Nat.blt p 7040)) (cc_2_218 (Nat.sub p 6976)) (Nat.blt p 7008)) (cc_2_217 (Nat.sub p 6944)) (Nat.blt p 6976)) (cc_2_216 (Nat.sub p 6912)) (Nat.blt p 6944)) (cc_2_215 (Nat.sub p 6880)) (Nat.blt p 6912)) (cc_2_214 (Nat.sub p 6848)) (Nat.blt p 6880)) (cc_2_213 (Nat.sub p 6816)) (Nat.blt p 6848)) (cc_2_212 (Nat.sub p 6784)) (Nat.blt p 6816)) (cc_2_211 (Nat.sub p 6752)) (Nat.blt p 6784)) (cc_2_210 (Nat.sub p 6720)) (Nat.blt p 6752)) (cc_2_209 (Nat.sub p 6688)) (Nat.blt p 6720)) (cc_2_208 (Nat.sub p 6656)) (Nat.blt p 6688)) (cc_2_207 (Nat.sub p 6624)) (Nat.blt p 6656)) (cc_2_206 (Nat.sub p 6592)) (Nat.blt p 6624)) (cc_2_205 (Nat.sub p 6560)) (Nat.blt p 6592)) (cc_2_204 (Nat.sub p 6528)) (Nat.blt p 6560)) (cc_2_203 (Nat.sub p 6496)) (Nat.blt p 6528)) (cc_2_202 (Nat.sub p 6464)) (Nat.blt p 6496)) (cc_2_201 (Nat.sub p 6432)) (Nat.blt p 6464)) (cc_2_200 (Nat.sub p 6400)) (Nat.blt p 6432)) (cc_2_199 (Nat.sub p 6368)) (Nat.blt p 6400)) (cc_2_198 (Nat.sub p 6336)) (Nat.blt p 6368)) (cc_2_197 (Nat.sub p 6304)) (Nat.blt p 6336)) (cc_2_196 (Nat.sub p 6272)) (Nat.blt p 6304)) (cc_2_195 (Nat.sub p 6240)) (Nat.blt p 6272)) (cc_2_194 (Nat.sub p 6208)) (Nat.blt p 6240)) (cc_2_193 (Nat.sub p 6176)) (Nat.blt p 6208)) (cc_2_192 (Nat.sub p 6144)) (Nat.blt p 6176)) (cc_2_191 (Nat.sub p 6112)) (Nat.blt p 6144)) (cc_2_190 (Nat.sub p 6080)) (Nat.blt p 6112)) (cc_2_189 (Nat.sub p 6048)) (Nat.blt p 6080)) (cc_2_188 (Nat.sub p 6016)) (Nat.blt p 6048)) (cc_2_187 (Nat.sub p 5984)) (Nat.blt p 6016)) (cc_2_186 (Nat.sub p 5952)) (Nat.blt p 5984)) (cc_2_185 (Nat.sub p 5920)) (Nat.blt p 5952)) (cc_2_184 (Nat.sub p 5888)) (Nat.blt p 5920)) (cc_2_183 (Nat.sub p 5856)) (Nat.blt p 5888)) (cc_2_182 (Nat.sub p 5824)) (Nat.blt p 5856)) (cc_2_181 (Nat.sub p 5792)) (Nat.blt p 5824)) (cc_2_180 (Nat.sub p 5760)) (Nat.blt p 5792)) (cc_2_179 (Nat.sub p 5728)) (Nat.blt p 5760)) (cc_2_178 (Nat.sub p 5696)) (Nat.blt p 5728)) (cc_2_177 (Nat.sub p 5664)) (Nat.blt p 5696)) (cc_2_176 (Nat.sub p 5632)) (Nat.blt p 5664)) (cc_2_175 (Nat.sub p 5600)) (Nat.blt p 5632)) (cc_2_174 (Nat.sub p 5568)) (Nat.blt p 5600)) (cc_2_173 (Nat.sub p 5536)) (Nat.blt p 5568)) (cc_2_172 (Nat.sub p 5504)) (Nat.blt p 5536)) (cc_2_171 (Nat.sub p 5472)) (Nat.blt p 5504)) (cc_2_170 (Nat.sub p 5440)) (Nat.blt p 5472)) (cc_2_169 (Nat.sub p 5408)) (Nat.blt p 5440)) (cc_2_168 (Nat.sub p 5376)) (Nat.blt p 5408)) (cc_2_167 (Nat.sub p 5344)) (Nat.blt p 5376)) (cc_2_166 (Nat.sub p 5312)) (Nat.blt p 5344)) (cc_2_165 (Nat.sub p 5280)) (Nat.blt p 5312)) (cc_2_164 (Nat.sub p 5248)) (Nat.blt p 5280)) (cc_2_163 (Nat.sub p 5216)) (Nat.blt p 5248)) (cc_2_162 (Nat.sub p 5184)) (Nat.blt p 5216)) (cc_2_161 (Nat.sub p 5152)) (Nat.blt p 5184)) (cc_2_160 (Nat.sub p 5120)) (Nat.blt p 5152)) (cc_2_159 (Nat.sub p 5088)) (Nat.blt p 5120)) (cc_2_158 (Nat.sub p 5056)) (Nat.blt p 5088)) (cc_2_157 (Nat.sub p 5024)) (Nat.blt p 5056)) (cc_2_156 (Nat.sub p 4992)) (Nat.blt p 5024)) (cc_2_155 (Nat.sub p 4960)) (Nat.blt p 4992)) (cc_2_154 (Nat.sub p 4928)) (Nat.blt p 4960)) (cc_2_153 (Nat.sub p 4896)) (Nat.blt p 4928)) (cc_2_152 (Nat.sub p 4864)) (Nat.blt p 4896)) (cc_2_151 (Nat.sub p 4832)) (Nat.blt p 4864)) (cc_2_150 (Nat.sub p 4800)) (Nat.blt p 4832)) (cc_2_149 (Nat.sub p 4768)) (Nat.blt p 4800)) (cc_2_148 (Nat.sub p 4736)) (Nat.blt p 4768)) (cc_2_147 (Nat.sub p 4704)) (Nat.blt p 4736)) (cc_2_146 (Nat.sub p 4672)) (Nat.blt p 4704)) (cc_2_145 (Nat.sub p 4640)) (Nat.blt p 4672)) (cc_2_144 (Nat.sub p 4608)) (Nat.blt p 4640)) (cc_2_143 (Nat.sub p 4576)) (Nat.blt p 4608)) (cc_2_142 (Nat.sub p 4544)) (Nat.blt p 4576)) (cc_2_141 (Nat.sub p 4512)) (Nat.blt p 4544)) (cc_2_140 (Nat.sub p 4480)) (Nat.blt p 4512)) (cc_2_139 (Nat.sub p 4448)) (Nat.blt p 4480)) (cc_2_138 (Nat.sub p 4416)) (Nat.blt p 4448)) (cc_2_137 (Nat.sub p 4384)) (Nat.blt p 4416)) (cc_2_136 (Nat.sub p 4352)) (Nat.blt p 4384)) (cc_2_135 (Nat.sub p 4320)) (Nat.blt p 4352)) (cc_2_134 (Nat.sub p 4288)) (Nat.blt p 4320)) (cc_2_133 (Nat.sub p 4256)) (Nat.blt p 4288)) (cc_2_132 (Nat.sub p 4224)) (Nat.blt p 4256)) (cc_2_131 (Nat.sub p 4192)) (Nat.blt p 4224)) (cc_2_130 (Nat.sub p 4160)) (Nat.blt p 4192)) (cc_2_129 (Nat.sub p 4128)) (Nat.blt p 4160)) (cc_2_128 (Nat.sub p 4096)) (Nat.blt p 4128)) (cc_2_127 (Nat.sub p 4064)) (Nat.blt p 4096)) (cc_2_126 (Nat.sub p 4032)) (Nat.blt p 4064)) (cc_2_125 (Nat.sub p 4000)) (Nat.blt p 4032)) (cc_2_124 (Nat.sub p 3968)) (Nat.blt p 4000)) (cc_2_123 (Nat.sub p 3936)) (Nat.blt p 3968)) (cc_2_122 (Nat.sub p 3904)) (Nat.blt p 3936)) (cc_2_121 (Nat.sub p 3872)) (Nat.blt p 3904)) (cc_2_120 (Nat.sub p 3840)) (Nat.blt p 3872)) (cc_2_119 (Nat.sub p 3808)) (Nat.blt p 3840)) (cc_2_118 (Nat.sub p 3776)) (Nat.blt p 3808)) (cc_2_117 (Nat.sub p 3744)) (Nat.blt p 3776)) (cc_2_116 (Nat.sub p 3712)) (Nat.blt p 3744)) (cc_2_115 (Nat.sub p 3680)) (Nat.blt p 3712)) (cc_2_114 (Nat.sub p 3648)) (Nat.blt p 3680)) (cc_2_113 (Nat.sub p 3616)) (Nat.blt p 3648)) (cc_2_112 (Nat.sub p 3584)) (Nat.blt p 3616)) (cc_2_111 (Nat.sub p 3552)) (Nat.blt p 3584)) (cc_2_110 (Nat.sub p 3520)) (Nat.blt p 3552)) (cc_2_109 (Nat.sub p 3488)) (Nat.blt p 3520)) (cc_2_108 (Nat.sub p 3456)) (Nat.blt p 3488)) (cc_2_107 (Nat.sub p 3424)) (Nat.blt p 3456)) (cc_2_106 (Nat.sub p 3392)) (Nat.blt p 3424)) (cc_2_105 (Nat.sub p 3360)) (Nat.blt p 3392)) (cc_2_104 (Nat.sub p 3328)) (Nat.blt p 3360)) (cc_2_103 (Nat.sub p 3296)) (Nat.blt p 3328)) (cc_2_102 (Nat.sub p 3264)) (Nat.blt p 3296)) (cc_2_101 (Nat.sub p 3232)) (Nat.blt p 3264)) (cc_2_100 (Nat.sub p 3200)) (Nat.blt p 3232)) (cc_2_99 (Nat.sub p 3168)) (Nat.blt p 3200)) (cc_2_98 (Nat.sub p 3136)) (Nat.blt p 3168)) (cc_2_97 (Nat.sub p 3104)) (Nat.blt p 3136)) (cc_2_96 (Nat.sub p 3072)) (Nat.blt p 3104)) (cc_2_95 (Nat.sub p 3040)) (Nat.blt p 3072)) (cc_2_94 (Nat.sub p 3008)) (Nat.blt p 3040)) (cc_2_93 (Nat.sub p 2976)) (Nat.blt p 3008)) (cc_2_92 (Nat.sub p 2944)) (Nat.blt p 2976)) (cc_2_91 (Nat.sub p 2912)) (Nat.blt p 2944)) (cc_2_90 (Nat.sub p 2880)) (Nat.blt p 2912)) (cc_2_89 (Nat.sub p 2848)) (Nat.blt p 2880)) (cc_2_88 (Nat.sub p 2816)) (Nat.blt p 2848)) (cc_2_87 (Nat.sub p 2784)) (Nat.blt p 2816)) (cc_2_86 (Nat.sub p 2752)) (Nat.blt p 2784)) (cc_2_85 (Nat.sub p 2720)) (Nat.blt p 2752)) (cc_2_84 (Nat.sub p 2688)) (Nat.blt p 2720)) (cc_2_83 (Nat.sub p 2656)) (Nat.blt p 2688)) (cc_2_82 (Nat.sub p 2624)) (Nat.blt p 2656)) (cc_2_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_2_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_2_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_2_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_2_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_2_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_2_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_2_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_2_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_2_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_2_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_2_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_2_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_2_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_2_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_2_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_2_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_2_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_2_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_2_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_2_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_2_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_2_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_2_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_2_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_2_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_2_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_2_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_2_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_2_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_2_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_2_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_2_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_2_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_2_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_2_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_2_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_2_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_2_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_2_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_2_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_2_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_2_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_2_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_2_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_2_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_2_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_2_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_2_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_2_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_2_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_2_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_2_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_2_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_2_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_2_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_2_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_2_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_2_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_2_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_2_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_2_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_2_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_2_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_2_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_2_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_2_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_2_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_2_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_2_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_2_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_2_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_2_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_2_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_2_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_2_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_2_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_2_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_2_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_2_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_2_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_2_0 p) (Nat.blt p 32)
def f_2 : Nat → Nat × Nat := unpackForestF 0xea0048ea0044e86a4fe9f044e9db5ce9d828e9d824e86a4be99129e99125e9902ae99029e9a04de9a045e99028e99026e86a49e86a47e97a4ce97354e86a43e94a48e94a44e94848e94844e8694fe93a5ce8694be9213ee92019e86949e86947e90241e90041e86945e8f14ce8ea54e86943e8684fe8d15ce8684be8a83ee8a82ee8b230e8a826e86849e86847e8904ce87154e88044e8703ce87034e86843000b4fe66c5fe84b46e84b45e66c5ee82b56e82b55e82959e66c5de66b56e66b4ee80138e80134e66a3fe7f34ce66a3be7d129e7d125e7d029e66a39e66a37e7ba3ce7a344e7a028e7a024e66a33e6693fe78a4ce6693be77828e7693ee76819e66939e7424ce74240e7404ce74040e66937e6e23ee6e232e6e231e6e230e71130e6e03ee6fa3ce6fa30e6e032e6e031e6e030e66935e6d13ce6ca44e66933e6683fe6b14ce6683be6903ee6902ee69026e66839e66837e6783ce67144e66833000b4be47b4fe47b4ee47b4be6445ee47b49e47a5fe5fb6ce6225ce5f928e5f924e60a5ce5f828e5f824e47a5be47a57e5e25ce5db64e47a53e5b929e5b925e5b829e47a51e4795fe59a59e59859e4795de58a6ce4795be5626ce56260e5606ce56060e47957e5425ce5415ce54050e53a64e47953e51459e52028e5113ee51019e47951e4785fe4f96ce4785be4d26ce4d260e4d16ce4d160e47857e4b25ce4b150e4b05ce4a964e47853e4803ee4802ee48a30e48026e47851000b47e46b6cd77457e44b5ee44b5de44b5cd77456e4235ee4235de4235ce42151d77455d7735fe40351e40346d7735ee3ec56e3e959d7735de3dc64d7734fe3cb54e3b45de3b355e3b34dd7734ee38456e38455e39344e3835ee3835dd7734de35938e35934e35838e35834d7723fe33138e33134e33038e33034e32b4cd7723be31b5ce2f456e30b5ce2f455e2f35de2f34dd7723ae2d129e2d125e2d029d77239e21b4fe21b4be21b47e21a43e29828e29824e21a33e2725ce2724ce27028e27024e2192fe2614ce2192be21927e21923e2425ce2182fe2305ce2182be21827e21823d77238d77237e2025ce1d456e1f25ce1d455e1d25de1d24de1d23ed77236e1ab4fe1ab4be1ab47e1ab43d77234e19a3ce15344e1523ce18234e15128e17234e15124e16234e15028e15024d77233e10248e10244e10238e10234e11a38e11a34e10038e10938e10034d7713fe0c348e0c344e0ca38e0ca34e0c838e0c834e0c24cd7713be0b35ce02456e0a35ce02455e0235de0234de07838e07834e0223de0223ae02239e02238e02236e02235e02234e03028e03024e02231e02151d7713ae01028e0013ee00019d77139df6b4fdf6b4bdf6b47df6943df6933dfc028dfc024df692fdfb14cdf692bdf6927df6923df681fdf681bdf7a38df7a30df6817df6813d77138df5238df5234d77137df425cde6c56df325cde6c55de6b51de6a5dde6a4dde6a3edef23cdef028def024de692dde692ade6929dec34adec346dec241de6928de6926de6925de934dde9345de9141de6924de713cde7018de7014de6921d77136de5231de5031d77135dd534fdd534bdd5347de2128de2124dd5343ddf948ddf944ddf848ddf844dd524fdd523fdde24cdd512fddb95cddb94cddb818ddb814dd512bddab50dd5127dd5123dd502fdd885cdd502bdd6350dd6340dd613cdd6130dd5027dd5023d77134dd4134dcab48dd313cdcab44dd213cdcaa44dd1134dca93cdd0134dca934dcea38dcea34dca92cdcca38dcca34dcc934dca818dcb238dcb134dca814d77133dc3a48dc3a38dc3a34dc7a38dc7a34dc3948dc6128dc6124dc3944dc5238dc3938dc4128dc3934d7703fdbeb48dbeb44dbea48dbea44dbf238dbf234dbf138dbf134dbe94cd7703bdbdb5cdacc56dbcb5cdacc55dacb5ddacb4ddba138dba134daca3ddaca3adaca39daca38daca36daca35daca34db5928db5924daca31db4238db4234dac93ddb2a38db2a34dac93adac939dac938db0128db0124dac936dac935daea41dac934dad13cdad134dac931d7703adaa03edaa02edaaa30daa026d77039da034fda034bda0347da703cda7034da0043da0033da002fda505cda002bda0027da0023da001fda285cda001bda1238da1230da0017da0013d77038d9e238d9e138d9e134d77037d9d25cd8ac56d9c25cd8ac55d8aa5dd8aa4dd8aa3ed8a92ad8a929d9834dd98345d8a928d8a926d9593cd95818d95814d8a921d9423cd94128d8a82dd92928d92924d8a82ad8a829d8a828d90018d90014d8a826d8a825d8cb4dd8cb4ad8cb46d8cb45d8ca41d8a824d8b03cd8b02cd8a821d77036d86b4fd86b4bd86b47d87128d87028d87024d86b43d77034d77b48d8503cd77b44d84024d77a48d8303cd77a44d8203cd77944d80138d80134d80034d7783cd7e938d7e934d77834d7ca38d7ca34d7c834d7782cd7aa38d7aa34d7a834d77824d78238d78234d78138d78134d7781cd77033000b43d76248d5eb5fd5eb5bd5eb57d72238d72138d72134d72844d72038d5eb53d6ec5ed70934d6ec52d6e939d6f030d6e935d5eb49d6bb4ed6d134d6bb42d6b95dd6b951d5eb45d6994ed6a040d69946d5e949d6834dd68341d5e945d6434fd6434bd64347d64a38d64938d64934d64343d5e848d63138d5f24fd5f24bd5f247d5fa4cd5f928d5f828d5f824d5f243d5e844000a4fd0e45fd0e45bd0e457d5b148d5b144d5b048d0e453d56b59d56b51d56b45d56a45d56949d57249d57241d56844d0e35ed55148d55144d0e24fd4b45ad4b456d4b23ad52a38d4b13ad4b139d4b138d50928d4b136d4f830d4b135d4c249d4c241d4c12ed4c122d4c02ed4c022d4b134d4b039d0e24ed47b5cd47a4cd4924cd47928d47924d47828d0e24bd0e247d4435ad44356d4414dd44141d44041d0e246d4324cd41b54d41a4cd41828d0e243d0e23ed3f25cd3f254d3f028d0e12fd3e24cd3da3cd0e12bd3b14ed3c040d3b146d3b019d0e129d0e127d38a4ad38a42d38821d0e125d3792cd36a34d36818d0e123d0e02bd34a44d34844d2bb5ed33138d33134d2ba4ed31928d31924d2ba4ad2ba46d2ba42d2f24cd2f244d2b92dd2b929d2b925d2b921d2b855d2c054d2b83dd0e02ad2904ed29046d2902ed29026d0e029d1c34fd1c34bd27250d1c347d25938d25934d1c343d1c03fd2403cd1c03bd1c037d2183cd2182cd21824d1c033d1c023d1c01fd1f83cd1c01bd1ea30d1c017d1c84cd1c844d1c83cd1c013d0e028d1a838d1a834d1294ed1892cd18818d18814d1294ad12946d1712cd12942d1514cd15144d1512cd1281dd12819d12815d1302cd12811d0e026d0f34fd0f34bd0f347d0f838d0f834d0f343d0e024d0e023000a4bd0c949d0c945cfd35dd0a139d0a135d0a03ad0a038cfd351d09038d08c6ccfd34fd06c6cd06c60d06a38cfd34bd04b5cd04b50d04a60cfd347d01b6cd01a38d01938d01934d01838cfd343cff359cff355cff05acff058cfd15dcfd94ecfd946cfd151000a47cd745fcfba44cd745bcfaa6ccd7457cf8948cf8944cf8848cd7453cf6a5dcf704acf6a5ccd7356cd724fcf2c5ecf2c52cf2939cf3830cf2935cf2839cd724ecf135ccf124ccd724bcd7247ced35eced352ced256ced14dced141ced041cd7246cec24cce9354ceb244ce924cce9128ce9124ce9028cd7243ce8038cd723fce6a3dce682acd723ece4a46ce483ace4836cd723dce3828cd712fce2828ce223ccd712bcdf35acdf356cdf14ecdf146cdf019cd7129cd7127cdca4acdca42cdc821cd7125cdb92ccdb234cd7123cd702bcd804ecd8046cd802ecd8026cd7029cd7023000a43cb645fcd5a38cb645bcb6457cd1a38cd3934cd1938cd2a38cd1934cd1838cb6453ccf359ccf351ccf149ccf145cb635ecccb49cccb41ccc95dccc951cb6356ccb848cca95ecca956cb6139cc234fcc234bcc2347cc7238cc7134cc7038cc2343cc6048cc214fcc214bcc2147cc2143cc295ccc2954cc2818cc2133cb6138cbfb5acbfb52cbf832cbf830cb6135cb6b4fcb6b4bcb6b47cbc23ccbc128cbc028cb6b43cbb048cb6a4fcb6a4bcb9350cb9050cb6a47cb6a43cb7818cb6a3fcb6822cb6134000a3fc6ac5fc6ac5bc6ac57cb2948cb2944cb2848c6ac53cb1944cb0a5ccb0828c6ab5bcaaa4ecaf144caaa4dcaaa45caaa35cad234caa82acac034cab14ccab134caa826c6ab5aca9351ca925dc6ab56ca825cc6ab53ca6b56ca6a35c6ab4eca4b68ca4b58ca4858c6aa5fc98b5dc98b55c98a5aca2028c98a59c9fa46c9fa45c9f82ac9f826c98a58c98a51c98a4ac98a46c98949c98945c9ba58c9ba48c9884ac98849c98848c99158c99138c98846c6aa5ec9436cc94254c9424cc9625cc94128c94124c94a5cc94028c6aa5bc8a245c8a23dc91a44c91a3cc8a12ac8a129c8a128c8a126c8a125c8a124c8d23cc8d128c8d124c8a02ac8a029c8a028c8a818c8a814c8a026c6aa5ac89358c6aa57c87928c87828c82c5ec82b4dc82b45c85828c82a49c82a41c84058c8295dc82951c82851c6aa56c81a5cc80364c80254c8024cc6aa53c7ab5ac7ea5cc7ab56c7aa5dc7aa45c7ca5cc7aa3dc7a929c7a925c7a829c6aa52c6aa3ec7826cc78264c78028c6a92fc76a5cc76828c7623cc6a92bc72b5ac72b56c72b4ec7295ec72956c72819c6a929c6a927c7025ac70252c70021c6a925c6f12cc6ea34c6a923c6a82bc6b85ec6b856c6b82ec6b826c6a829c6a823000a3bc68939c69030c68935c56c5ac67139c67135c56c52c64c68c64c60c64c58c64a58c56b5fc63b5cc56b5bc61460c61458c61450c61260c56b57c5e35cc5e238c5e138c5e134c5e038c56b53c5b452c5b24dc5b23ec5ba4cc5b02ac56a5ac59c5ec59c56c5694dc5735ac58048c5715ec57156c56941000a37c55a54be9c5fbe9c5bc5426cbe9c57c52148c52144c52048be9c53c50354c50824c50038be9b5bc4f354be9b53c4d24dc4d24cc4d141be9b46be9a5fc47b59c4b134c47b51c47a59c47a51c47a49c47949c47945c47849be9a5ec4436cc46144c4425cc4424cc4423cc44028be9a5bc4324cc3d346c3d256c3d24ec3d24dc3d23ec3d23dc3d129c3d125c3d02ac3d029c3d028c3d026be9a5abe9a57c3645ec36349c3a934c36341c36251c36249c36241c36236c37858c3615dc36151c36051be9a56c3525cc30b64c30a5cc33a54c30a4cc30a3cc30928c31a54c30924c30828be9a53c2325ec2325dc2324ec2324dc2323ec2323dc2323cc2c23cc2312ac23129c23128c2995cc2993cc23126c23125c23124c26a3cc26928c26924c2302ac23029c23028c2393cc23818c23814c23026be9a52be9a3fc1eb5ac21258c1ea5ec1ea5ac1ea56c1ea52c1ea3dbe9a3ec1ca5ac1ca56c1c939be9a3dc1b828be992fc1aa3cbe992bc19848c1815ec18156c18019be9929be9927c15a5ac15a52c15821be9925c1492cc12234c1216cc13124c12164c12018be9923be982bc10a4cc09b46c09a5ec09a5ac09a56c0d928c0d924c09a52c09a3dc0992dc09929c09925c0a15cc0a154c09921be982ac0705ec07056c0702ec07026be9829bf8b4fbf8b4bbf8b47c03238c03138c03134c03034bf8b43c02024bf8a4bbf8a43bf8a3bbf884fbf884bbf8847bfd954bfe044bfd83cbf8843bf8823bf881fbfa85cbfa854bfa83cbf881bbf9a30bf8817bf8813be9828bef95ebf712cbef95abef956bf492cbf4818bf4814bef952bef93dbf312cbef81dbef819bef815bf005cbf0054bf002cbef811be9826beb34fbeb34bbeb347beba38beb938beb838beb834beb343be9824bea01cbe9823000a33be8948b58b5fb58b5bb58b57be6a44be2a38be5a48be2a34be2938be4044be2838be3248be2834b58b53bdfa48bdfa44bdf944bdf848bdf844b58b4fbdec5cb58b4bbdc45ebdc452bdc239bdc039b58b49b58b47bd8b4ebd8b42bd9828bd8a51bd8851b58b45bd7b5cbd4454bd4238bd4234bd5b44bd4134bd4038bd4034b58b43bd1948bd1848bd2348bd1844b58a5fbd0028bd0024b58a5bb58a57bce928b58a53bcc944bcc848bcc844b58a4fbcb048bcb044bcab5cb58a4bbc9048bc9044bc634dbc6349bc6345bc6838bc6834bc6341b58a4abc4848bc4844bc235ebc2352bc224ebc2246bc2029b58a49bb134fbb134bbb1347bbda34bbd938bbd934bbd838bbd834bb1343bb1247bbc12cbb1243bbb134bb123fbba124bb123bbb1237bb7a5cbb7828bb7824bb1233bb524cbb5244bb5028bb5024bb112fbb1127bb3a5cbb102fbb285cbb102bbb1027bb1023b58a48b58a47babb5ebaeb5cbae838baba3dbaba39baba35bac25cbac028baba31b58a46ba723fba723bba7237ba7a5cba7928ba7924ba7828ba7233b58a44ba625cba3b54ba3924ba4a44ba3828ba3824b58a43ba2848b9f35cb9f354b9f258ba0a48b9f138b9f948b9f134b58a3fb9ab58b9d848b9aa5cb9aa58b9aa54b9ba48b9a928b9a924b58a3bb98458b99038b98450b98258b58a37b90358b9026cb96248b90264b95048b9025cb94028b90258b90254b92248b92044b90028b90a48b90948b90024b58a33b8e258b8e248b8e244b5884fb8b358b8b354b8ba48b8ba44b8b15cb5884bb89a48b89a44b82b4db82b49b82b45b87238b87234b82b41b82a4db82a4ab82a49b82a48b82a46b82a45b82a44b82a41b5884ab8084eb80846b8083eb58849b6b34fb6b34bb6b347b7c238b7c234b7c138b7c134b7c034b6b343b7b044b6b24fb6b24bb6b247b78928b78924b6b243b77138b77134b6b23fb75928b75924b6b23bb6b237b73828b73824b6b233b7104cb71044b7103cb71034b6b043b6b03fb6b03bb6b037b6e85cb6b033b6b02fb6d05cb6b02bb6b027b6b023b6b01bb58848b6a248b58847b6234eb6834cb68138b6223db62239b62235b65a4cb65928b62231b6213ab62139b62138b62136b6294cb62131b58846b5da4fb5da4bb5da47b5e24cb5e128b5e028b5e024b5da43b58844b59358b5c05cb59354b5b04cb59154b5a044b5903cb59034b5884300094fb0745fb57244b0745bb5524ab55246b55245b07459b5426cb07457b51348b51344b51244b51048b51044b07453b4745db4734ab47346b4724ab4da38b4da34b47246b47245b47244b4b234b4b138b47146b47145b49a44b4704ab47a38b47934b47834b47046b07451b45858b45854b0735fb43a34b43838b43834b0735bb42a6cb07357b07353b3fa48b3fa44b3f948b3f944b0734fb3d36cb3d364b3d138b3d134b0734bb3ad68b3ad60b3a95cb3a950b07347b37238b37234b37138b37134b37038b37034b07343b34b58b34b54b34858b34854b0725fb2e345b2e24ab2e246b31938b31934b2e146b2e145b2fa44b2f944b2e04ab2e834b2e046b0725eb27c59b27b5ab27b56b2b248b2b244b27956b27955b29954b2785ab28248b28044b27856b0725db07156b26568b0714fb2245ab22456b22249b22241b22239b2213ab22039b0714eb20a5cb2093cb0714bb1fc68b07147b1ab5ab1ab59b1ab56b1ab51b1c828b1aa41b1aa39b1aa31b1a841b07146b1994cb18a54b1893cb07143b0713fb13b5ab13b56b13a4eb13a4ab13a46b14828b13a42b13829b0713eb1124cb1115cb11154b1113cb0713bb07137b0f93cb0da44b0d93cb0d818b0d814b07133b0712eb0701fb0b92cb0701bb0984eb09846b0983eb07019b07017b0801cb07924b0701300094bac035fb05828b04a49b04849ac035db03c6cac035bb0126cb01260b0106cb01060ac0357aff35caff25caff050afec64ac0353afca39afc936afc839ac0351afbc6cac034faf946caf9460af9138af9134ac034baf6b5caf6b50af696caf6960ac0347af336caf3238af3234af3138af3038af3034ac0343ac025faeeb6caf125caeea4caeea44aefa5caee828aee824ac025bac0257aed25caecb64ac0253aeaa4eaeaa46aea829ac0251ae8c6cae8848ae8844ac024fae5360ae5128ae5124ae6250ae5028ae5024ac024bae3250ae316cae3160ac0247ae226cac0243adc46cadc460adc36cadf850adc364adc260adc138adcb5cadcb50adc950adc134ac023fada26cada264ada260ac023bad7c68ad7c60ad7b6cad7b60ac0237ad1360ad126cad1264ad5028ad1260ad125cad1254ad1128ad1124ad2250ad1028ad1024ac0233acea48acea44ace848ace844ac014facb235acb13aacb136acc134acb03aacb036ac014eac014bac9451ac925eac0149ac005fac796cac005bac536cac5360ac526cac5260ac0057ac3350ac325cac305cac2964ac0053ac084eac0846ac083eac0051000947abf254a5445fabe144a5445babbc5eabba45abb946abb945a54459aba96ca54457ab7b48ab7b44ab7a44ab7848ab7844a54453ab1c5dab1b4aab1b46ab1a4aab4a34ab1a46ab1a45ab184aab2238ab2134ab1846a54451aafa54aaf858aaf854a5435faad934aad838aad834a5435baac858aac16ca54357aab234a54353aa8a48aa8a44aa8948aa8944a5434faa4b6caa4b64aa4a38aa4a34aa5818aa4938aa4934a5434baa2568aa2560aa215caa2150a54347a9f938a9f934a9f838a9f834a54343a9e96ca54257a9ba4da9ba45a9b95ea9b95da9b95ca54256a99451a9915ea9915da9915ca54255a96b58a96b54a96858a96854a5415fa91a4aa91a46a91951a91946a93248a93244a9184aa92138a91846a5415ea8d459a8d35aa8d356a8f244a8d256a8d05aa8da48a8d056a5415da8c560a5414fa8745ea8a238a8a034a87452a87249a88824a87241a87239a87039a5414ea85a5ca8593ca5414ba84568a84460a54147a7db5ea7db59a81a38a81834a7db52a7db51a7da41a7da39a7f024a7da31a7d956a7d841a54146a7c94ca78254a7b944a7814ca78144a7a144a7813ca78018a78944a78014a54143a76838a76834a5413fa75844a6d35ea6d352a7425ca6d34aa6d346a6d24ea72028a6d24aa6d246a70828a6d242a6d02aa6d029a6e04da6e045a6d028a6d026a5413ea68a4ca6895ca6b13ca68954a6893ca68818a6913ca68814a5413ba54137a6713ca66244a6613ca54133a65264a5412fa61c59a61c51a63154a61a5da61955a6192da5412ea5d459a5d451a5d256a5d255a5e944a5d15ea5d15da5d146a5412da5401fa5b92ca5401ba5984ea59846a5983ea54019a54017a5801ca54924a5485ca56814a54854a55814a5484ca54844a540130009439fec5fa529389fec5b9fec57a4f238a4f234a4f138a4f038a4f0349fec539feb5fa4bb59a4bb51a4c828a4ba49a4b8499feb5ea4a46ca4a1349feb5ba4734da47239a4824ca47136a470399feb5a9feb57a43c5ea43b49a43b41a43a51a438519feb56a42b5ca3f464a3f238a3f234a40b54a3f134a3f038a3f0349feb53a35b5da35b4da35a3aa35a39a35a38a35a36a3a928a3a924a35936a38a38a38a34a38934a3583aa35839a35838a36128a36024a358369feb52a32458a32454a32358a32354a32058a320549fea5fa2ea4ca2ea44a2e928a2e924a2e828a2e8249fea5ba2bc6ca2bc60a2bb6ca2c038a2bb609fea57a2a24ca2a2449fea53a291389fea4f9fea4ba25b5aa25b56a25a46a25a45a259299fea499fea47a23128a23028a230249fea43a1fa3da1f92aa1f929a1f926a1f82aa1f8269fea41a1e9349fea3fa1d350a1d34c9fea3ba1c028a15b5aa15b56a1a934a15b4ea19828a15b42a18848a15a5ea17828a15a5aa15a56a15a52a158299fea39a14a409fea37a13a4ca11344a11124a12234a11028a110249fea33a0cc58a0cc54a0cb6ca0cb64a0ca58a0ca54a0c858a0c8549fe95fa0b468a0b4609fe95ba0846ca08460a0945ca0835ca083549fe957a07144a06468a064609fe953a04a38a04a349fe83fa03a34a0314c9fe83ba0105ea01056a0103e9fe8399fe8379ff83c9ff1449fe83300093f9fda5499fc5f99fc5b9fc26c99fc579f93489f93449f92449f90489f904499fc539f5a589f5a549f59589f59549f58589f585499fb5f9f4a449f1b5c9f1b549f19389f19349f18389f183499fb5b9eea6c9eea609ef8589ee96c9ee96099fb579ec2389ec2349ec1389ec13499fb539eb24499fb4f9ea23499fb4b9e925c99fb479e78389e783499fb439e53589e53549e50589e505499fa5f9e415c99fa5b9e04599e04519e014e9e014d9e01459e013e9e012599fa5a99fa579dcc5e9dcb519dca519dc95e9dc95d99fa569db95c99fa5399fa4f9d835a9d83569d82399d81369d813599fa4e9d69469d694599fa4d9d33589d33549d32689d32589d30589d305499f95f9c7b5d9c7b559c7a4a9c7a499c7a489c7a469c795a9c79599c79519cd2489cd2449c794a9c79469caa489caa449ca9489c784a9c78499c78489c81389c80389c784699f95e9c5a6c9c59549c593c99f95b9c1c599c1c519c19459c193e9c2a449c192d9c181999f95a9c0a5899f9579bc45e9bf45c9bc34d9bc3459bc2519bc1499bc1419bc05199f9569bb15c9b9a649b99549b993c99f9539b89449b34599b34519b325a9b695c9b32569b315d9b31459b48289b313e9b312d9b301999f95299f9469b10389b103499f93f9aa34a9aa3469aa25e9ae8289aa25a9aa2569ad0289aa2529aa14d9aa02a9aa0299aa0289aa02699f93e9a8a4c9a893c99f93b99f9379a713c9a62449a613c99f93399f92e99f81f9a412c99f81b9a205e9a20569a203e99f81999f8179a081c9a012499f81300093b99d25899d25499d05899d05480245f99534699534599524a995249995248995246995146995145997a48997a4499504a99504999504899593899504680245e992a58992a54992858992854991d6c991b5c80245b98fa3999003c98f83980245a98e35c98e13e802459981b4b981b4798bb5498b934981a3f981a3b98984c989840981a37988028988024981a3398193f98524c98524098504c98504098193798183f98303c98303498183b98183798183380245897f26c97f26097f06c97f060802457972c5e972b5e972b5d97c35c97c25c972a5e97b45c972a52972a51972a5097915c97295e97295d97735c97715097285e97445c97435c97425c97425097415c97285297285197285080245696fb5c96fa5c96fa5096f85c96f85096ed6496eb5c80245396c25896c25496c05896c054969b5d96b028969a3996993696983980245296735e96735d96735c967136802451957b4b957b47963b54963934963838963834957a3f962028962024957a3b957a37960924957a3395794795da3895da3495d83895d83495793f95793795793695b93495783f95783b95783795805495803c95803495802495783380245095446895446095445895545095415895415480235f95256895256095235c80235b94ec6094ec5894ec5094e96c94f45894e96080235794556894556094535c94bc5894bc5094523894a45894a450945234948c58948c50945138947458947450945038945c58945c5094503480235393bc6893bc6093bc5894285093bc54941c5093bb5893bb5494045093b95893b95493e45893e45093b85893c35893c35093c34093b85480225f934d68934d60934a5c939040934a5493745893745093704c93482893545893545093514093482480225b93384892ec6c92ec6092ec5892ec5092eb6c930c5892eb6092e96c92f45892e96080225792956892956092925c92c04092925492b450929128929c50929930929124802253927d68927d6080224f92684891ec5e91ec5a91ec5991ec5892405091ec5691ec5291ec5192212691ec50920c58920c5091ea3591f45891f45091e92680224e91a34f91a34b91c15c91c15091a34791a92891a82891a34380224c912d68912d60912b5c917a4c912a6c916a4c912a64914c58914c50914a4c91282891345891345091282480224b90c56890c560910b5c90c46890fb5c90c46090e35890e35090c05c90cc5890cc5090c050802247907d68907d6090845890845090824c90804c908040907b54802243905a449058489058448fcc5e8fcc5a8fcc598fcc5890225c90205c9020508fcc568fcc528fcc519001368fcc508fec588fec508fca4e8fca4d8fca398fc92e8022428fb0488fb0448f3b5e8f98388f98348f3b5a8f3b568f3b528f78488f3a5e8f68288f3a5a8f3a568f3a528f405c8f40548f38298022418e334f8e334b8e33478efa388ef9388ef8388ef8348e33438ee0488ee0448e324f8ec8288ec8248e324b8e32478ea9288ea9248e32438e323b8e8c588e8c508e31378e70288e70248e312f8e31278e302f8e485c8e48548e302b8e30278e30238022408ded688ded608deb5c8dea508df4588df4508df2408de93880223f8da5688da5608da3508dbc508dba408da1288dac508da12480223b8d3c598d3c518d824c8d3b5a8d3b568d6c508d3b4e8d3b428d3a3e8d392a8d39298d39268022398d0c688d0c608d0a408d095c8d09508022378cbd688cbd608cba5c8cdc588cdc508cb8288cc4588cc4508cb8248022338c0c598c0c518c94588c94508c0b4e8c0b428c74508c72408c0a4e8c0a4d8c0a3e8c0a3d8c092e8c09298c31548c314c8c09228c082a8c18448c10108c08268022318b1c688b1c608b1c588be4508b1b588b1b548bbc588bbc508bba4c8b1a588b9b508b9b488b9b408b1a548b8a448b1a4c8b7a448b1a408b4c588b4c508b4a4c8b4a408b484c8b18588b23588b23508b23408b21308b185480215f8aed688aed608aeb5c8aeb508ae95c80215b8a345e8a34598a34528a34518a34508ab35c8a33598aa35c8a33518a94508a324e8a84508a32428a32398a32318a31568a54588a514c8a314e8a314d8a313e8a312e80215a89cc6c89cc6489cc6089cc5889cc5089cb6c89f45889cb6089db5c89db5089ca4c89ca4080215788ac5e88ab5288ab5189a24988ab5088ab4e898c5088ab49897a5c88ab42896c5088ab4188aa5e88aa5288aa5189234989234189223e89223d89212988aa5088a95188f35088f34088fb4088f25088a93e88db5088da5088a93288c95c88a92988b25088b15088a921802156886d68886d60886b5c886b5088695c88745088692c80215388456888456088425c88425080213f87e45987e45187e25a87e25688145087e14e87e14287e13987e13187ea3087e12980213e87bd6887bd6087bb5c87bb5080213b876c59876c51879c50876b4e876b42876a5a876a56876a4e87693e802139874d68874d60874a5080204f87394886545e86545a86545986545887115086545686545286545186f02686545086dc5886dc5086514e86c15c86c15486514986ac5886ac50865142865141865140865129865121867c5086505a86695086505686502e86502980204e85d24f85d24b85d24786192886182886182485d24386034486014885d04f85d04b85d04785d04385d02f85d02b80204c852d68852d60852b5c852b5085295c858a4c858a4085884c85286c856a4c856a4085684c852864854c58854c5085484c85283c85345885345085283480204b84a56884a560850b5c84a46884fb5c84a46084e45884e45084a25c84cc5884cc5084a25084ac5884ac5084aa4c84a240802047844d68844d60844b5c844b5084545884545084524c84524084504c844954802043842a48842a44842844826c5e826c5a826c59826c5883f25c83f25083f05c826c56826c52826c5183d136826c5083bc5883bc50826a4e826a4d839a35839926826a4c83825c838254826a4983645883645083604c826a45834c58834c50826a42826a41826a40832c50826a3983145083134c826a3182f45082f24c82f14c82695a82c34082db4082c25082ca4082c13c82695682ac5082a94c82693e829c50826939827c58827c5082794082684e82684d80204282485e82485682483e802041802b4f802b4b82215c822150802b4781f23881f23481f13881f13481f038802b4381d84881d844802a4f81c02881c024802a4b819b5c819b5081995c819950802a47818128818124802a43817138802a3f815928815924802a3b802a37814028802a3381224881224481204480294f80294b81035c81035080294780294380293f80293b80c45880c45080c24c80c24080293780284f80284b80284780804480803c80803480802480284380283b80282f80485c80485480484480482480282b80282780282380281b80204000093780115477145f80013c7ffa4477145b7fe96c7714577fbb487fbb447fba447fb8487fb8447714537f91587f91547f90587f905477135f7f4b5c7f4b547f4a387f4a347f49387f49347f48387f483477135b7f296c7f30187f29607713577f11387f11347713537f024477134f7ef13477134b7ee15c7713477ec2347ec0387ec0347713437e93587e93547e91547e90587e905477125f7e825477125b7e716c7712577e62547712537e25687e25607e235c7e23507e215c7e205c7e20507712477d54597d54517d535e7df2387df0347d53527de4507d524e7d52427d52397dc0247d52317d9c587d9c507d994c7d99407d514e7d514d7d514c7d784c7d504e7d5c507d5a4c7d594c7d50427712467c9c597c9c517d34507c9b4e7c9b427d0a487d09447d08447c9a5e7c9a527cdc587cdc507cda4c7cda407c994e7c994d7c994c7cb84c7c984e7ca4507ca14c7c984277124577115f7c1b597c72347c70347c1b517c1b497c58447c1a5d7c1a557c40287c1a497c19597c19517c19497c184977115e7bf26c7bf15c7bf13c7bf12c77115b7be14c7ba2467ba1567ba14e7ba14d7ba13e7ba12e7ba12d7ba01977115a7711577b0c5e7b0b517b0b497b6a347b68347b0b417b0a517b50447b0a4d7b0a457b09517b09497b09417b22507b09367b103c7b08517711567af95c7aa2647aa15c7aa14c7ad9547aa1447ac9547aa13c7aa12c7aa0187aa9547aa01477115379c95e79c95d79c94e79c94d79c93e7a694c79c93d79c93c7a515c79c93579c92e7a313c7a313479c92d79c92c7a093c7a09347a092c79c81a79c81979c81879d05c79d04c79d03c79d02c79c81677115277114f797b5e797b5a797b56797b52797a49797a4179794179793677114e796a4677114d77113f79502478bb5a78bb5678bb4e79302478bb4279204878ba5e79102878ba5a78ba5678ba5278b94d78e81478e23078b94678b94578c05c78c05478b82977113e789a4c78a13c78993c77113b77113778813c784a4478496c78693478496478493c784818784814771133783a5477112f77e25a77e25678194477e24d77e15e77e15a77e15677e15277e14577e12d77112e779a46779a4577995a77995677b13477994e77994d77993e77112d77101f77812c77101b77605e77605677603e77101977101777481c77192477186c77301477186477184c77184477101300093377002876f25876f2546b745f76e02876c24876c24476c14876c1446b745b76a26c76a82876a2606b7457765b48768828765a48765a447659487659447660247658486b74537639287640247638286b735b7629286b73537619286b734b75f92876002475f8286b73436b725f75ab5975d93475ab5175ab4975ab4575aa5975aa5175a8496b725e75736c75925c75725c7572547571247570286b725b74ca4e74ca4d75513674ca4c74ca4674ca4574ca44752b4c74ca3d75194c74c92674fa4c74fa4474fa3c74c82a74c82974c82874d14c74d14474c8266b725a6b725774b24c745c5e745b5d749838745b51745b49747a38747934745b41745a49745a417458516b7256744a5c7433647431247430286b725373c25d73c24e73c24673c23d74015c73c12673ea3c73e92473c02a73c02973c02873c93c73c0266b72526b724f735c5e735c52735b5e735b5a735b56738038735b52735a49735a417359367358396b724e73235c73424c73226c7322647321247320286b724b724a5e724a5d724a5c72f828724a5a724a56724a55724a5472d028724a5272bb5c72bb54724a3d72a95c72492672825c72825472823c72812472482a72482972482872515c72515472513c7248266b724a6b724771cc5e71cc5a71cc5672183871cc5271cb5e71fa3871f93471cb5271ea5c71cb4e71ca3971ca3171c8416b724671ba4c71a35471a12471a0286b7243712a5e718828712a5a712a56717028712a52712a4d712a3d712926714a3c71282a7128297128287128266b724270fb5870fa6c710a4870fa6470f8586b715f6b715b70d36070d25c70d2546b71576b715370ab4870aa5c70aa546b714f6b714b708a4c708924705a5a705a56705a4e705a427059267059256b714a700d68700d60700b50702c50702a40700a4c701b50700a447008506b71476f3c596f3c516f3b4e6fe4506f3a4e6f3a426f3a396f3a316fb93c6f395a6f39566f94586f94506f91406f394e6f824c6f393e6f393d6f39356f39326f384e6f44506f424c6f414c6f38426b71466f2a546b71436b702b6ea25e6f024c6f02446ea25a6ea2566ea2526ea24e6ed25c6ed2546ea24a6ea2466ea2426eb1246ea14a6ea1466b702a6e785e6e78566e784e6e78466b70296ce34f6ce34b6ce3476e32386e31386e31346e30386e30346ce3436e20246ce24b6e09286e09246ce2436df1286df1246ce23b6de0246ce2336dca486dc8446ce14f6ce14b6db2506ce1476ce1436d9a386ce13f6ce13b6d6c586d6c506d6a406d684c6ce1376ce1336ce04f6ce04b6ce0476d29546d30446d283c6ce0436ce03f6ce03b6ce0376cf05c6cf0546cf03c6ce0336ce0236b70286c415e6cb94c6cb9446cb92c6c415a6c41566ca12c6c41526c414e6c795c6c79546c792c6c414a6c41466c612c6c41426c404a6c483c6c40466b70266b834f6b834b6b83476c02386c01386c00386c00346b83436bea486be9486b804f6b804b6b80476b80436b803f6b803b6b9c586b9c506b9a406b99406b80376b89446b80336b70246b702300092f6b60386b53586b515465dc5f6b414465dc5b6b1b606b1a6c6b1a606b196c65dc576aeb486aea486aea446ae9446ae84865dc536ab34e6ab2356ab1366ab03a6ab8156ab03865db5a6aa0386a735a6a73566a72356a71366a703a6a703865db426a5b586a585865da5f6a494c65da5b65da576a23646a28386a214c65da536a135065da4f6a003869f94c65da4b69cd6869cd6069cb5069cb4069c85065da4769b94c65da4369a34c69a038695b5a695b56695b4e698038695b4269593669693469583a69583865da3d692b49692b45692a4a69295969295165d95e69035d69035169014969014165d956689c5e689c5a689c5668d838689c52689b5e689b5a689b5668b038689b5268994968994165d94e67c34f67c34b67c347685a3868593868593468583867c34368424868404867c14f67c14b67c14767c14367c13f67c13b67f45867f45067f24067f04067c13767c95c67c95467c93c67c81867c13365d94c67245e67245a67a05067245667903867245267235e67235a67715067235667593867583867235267445067424c67225a67223267213967213165d94667124865eb4f65eb4b66e25066e15c66e15066e05065eb4766ba3866b93866b93466b83865eb4366934966934166923e66902a65ea4a66724a66724666702a65ea32665a4866584865e94f65e94b65e94766393c65e94365e93f66213c65e93b65fc5865fc5065fa4065f84065e93765e93365d94465d92e00092b65cb58638c5f65bb48638c5b659b6065996c659960638c57656b48656a48656948656944656848638c5365345965514465345165413465324e653246638b5a650c59650c51650a4e650a46638b5264f84864d25e64e92464d25a64d25664d252638b4a649a5e649a5a649a5664a12464a028649a52638b42646b68646b60646b58646a5864685863895f64594c63895b643360643358643350643260638957641a6464194c63895363f35863f35063f34863f24863894f63e14c63894b63a56863a56063a35063a34863a34063a25063a05063894763914c638943000927637838635b58636818635958635954560c5f633248633244633148633144560c5b63136063116c631160560c5762db4862da4862da4462d94862d94462d848560c5362c23462c038560b5b62b234623b4e623a3a623a3662913c623a35623936626a38626a3462693462383a623839625015623838624024623836560b5a62283862035162185862025d62085862015d560b5661eb4c61ea34560b5361b35661d03061b23561c02261b23461b135560b4e619b4c619a34560b4b618234618038560b4361693461683860f35a60f35660f23a60f23661413c60f23560f136611a38611a3461193460f03a60f03960f03860f82460f036560b4260d95460d858560a5f560a5b60c16c560a57560a53609b5060a240609944560a4f560a4b607b4c60783860335a60335660334e60583860334260483860323d603235603126560a4a5ffd685ffd605ffb40600a305ff95c5ff850560a475e9c595e9c515e9b4e5fca4c5fc8285e9a5a5fba505e9a565fa4585fa4505e9a4e5e9a425f8a4c5e9a3e5e9a395f6a4c5f68285e9a325e9a315f23495f23415f43405f223e5f223d5f202a5f20265e9a305efc505ef9405f03405ef9205e994e5eea305e994d5ed9205e984e5ea4505ea24c5ebb405ea2305ea9205ea14c5e9842560a465e83545e823c560a435e5b5a5e5b425e593d5e593c560a355e48385e33685e33585e305856095f5e22485d835d5d83555d83495d83455d825a5df0285d82595d82515d824a5d82495d82485d82465d81595d81515daa485d804a5d80495d80485d89385d804656095e5d4a6c5d494c5d493c5d492c5d515c5d481856095b5cca4a5d314c5cca465cc9565d19385cc94e5cc9465cc93e5cc93d5cc92e5cc92d5cc81a5cc8195cc8185cc81656095a5cb8385cb3585609575ca0185c1c5e5c1b5d5c88385c1b515c1b4d5c1b455c1a515c59285c58285c1a495c1a415c19495c19415c193a5c2a505c19365c18515609565c095c5be2645bf8385be14c5be13c5be12c5609535b7b5a5bc95c5b7b565b795e5b795d5b794e5b79465b793e5b793d5b792e5b792d5b78195609525b63505b625856094f5ae35e5ae35a5ae3565b32385b30385ae3525ae2495ae2415ae2395ae14a5ae1495ae1415ae13a5ae1365ae03956094e5aa3545aa25c5aba445ab8385aa14c5aa13c5aa12c56094b59f35a59f35659f34e59f34259f24d59f2455a52585a52485a504859f15e5a392c5a381859f15a59f15659f15259f14659f13e59f13d59f12e59f12d59f01956094a59c35059c34059d23059c25459c24856094759aa4859a84859045e59045a59925059045659045259034e59025a596b5059025659024259024159024059023e59023959324c59023259023159013959114c59013159004156094658f14c58a35458e14c58a25458a16c58a16458c24458a14c58a13c58a12c58a01856094357624d57624a58814c57624658714c57624557615e57615d57615c58415458401857615a57615657615558193a58193657615457f15c57f13c57f12c57f01857615257614e57614d57613e57c95457613d57612e57b15457612d57995c57995457601a57601957601857685c57685457683c57601656094257503856093f56ca5e57324c57324456ca5a56ca5656ca5256ca4e57025c57025456ca4a56ca4656ca4256c94a56c94656c93156c82a56093e56b34c56b038564b5a564b56564b4e569038564b42564a4a564a4656483a564839565a3a565a3656483856483656093d56081b56185e56185656184e56184656081956081300092355f848540b5f540b5b540b5755c23855c13855c13455c038540b5355945e559452559139559a30559135540b49556b4e556b4255695d556951540b4555524855504854095f54095b540957553018540953550a5e550a5255094e55094654094954e35d54e35154e14e54e14254094554cb5854cb5454093f54a25854a25454a15854a15454093b543c68543c60543c58547a50543c54543a40546450543958544b40544a5054395454384054093754116c54116454115854115454093300084f50245f50245b50245753d34853d24853d24450245350235b502353539b6c539b6453983853983450234b537938537838537834502343536b5850225f50225b50225750225353314853304853304450224f53182853182450224b52e56852e56052e35052e15052e05c52e05050224752c12852c02852c02450224352a13852a03852a03450223f527a6c527a64527828527824502233525b4552594952584550215e50204f521c5a521c56521a3952193952193552183a50204e52015c52002c50204b50204751cb5a51cb5651ca4151c94d51c94150204651b84c51a95451a82c50204350203f51635a51624e51624a51624651624251612951612550203e51502c50203350202f51025a51025651014e51014a51014651014251013e51013250202e50e93c50e82c50202b50db4050202750ca3850524e50524a50b24050524650524250523e50523950523250523150523050515a505156505a38505a3050502250202650402c50313450302c50202350201e00084b5009495009454dcb5d4fe9394ff2304fe9354dcb514fdc6c4dcb4f4fbc6c4fbc604fb8384dcb4b4f9b5c4f9b504f98604dcb474f6b6c4f6a384f69384f69344f68384dcb434f53494f53454dc95d4f314e4f3a404f31464dc9514f146c4f12484f10484dc94f4ef26c4ef2604ef0184dc94b4ed15c4ed1504ed0604dc9474ec16c4dc9434e936c4e93604e916c4e91604e90384dc93f4e6c6c4e6c604e696c4e69604dc93b4e5a484e2c6c4e2c604e2c584e2c504e2a404e28404dc9374dd46c4dd4604dd26c4dd2604dd16c4df13c4dd1604dd15c4dd1544dd0184dc93300084744345f4db04444345b4da06c4434574d83484d82484d824444345344335b4433534d436c4d43644d41384d40384d403444334b4d31544d19384d18384d18344433434d0b5844325f4cf82444325b4ce86c4432574432534cd03c4cc0484cc04444324f4cb03c4ca0284ca02444324b4c5d684c5d604c80344c5b504c59504c585c4c603c4c58504432474c483c4c38284c38244432434c29544c11384c10384c103444323f4be26c4be2644be1284be0284be0244432334b93494bc2384bc1344b93414bb2484b914d4b91454b905d4b905c44315644304f4b2c5e4b71344b2c524b2a394b294d4b4c504b48404b29454b29394b32404b293544304e4b095c4b084c4b082c44304b4430474ab35e4ae9344ab3524ab2414ab14d4ab1414ab13d4ab1354ab0564430464aa04c4a69544a684c4a683c4a80444a68344a70444a682c44304344303f499b524a425c4a4028499b4a4a3028499b424a19384a1934499a4e4a01284a0124499a4a499a46499a4249e02849993d49c95c49c81849993149b14c49b14449992949992549982a44303e49885c49495649493a49484e49484a49484649502c49502449484244303d493848477b4f477b4b477b47490234490138490134490038477b4348e93848e934477a3f48c25448c12848c12448c028477a3b477a3748a84448a028477a3348924447794f47794b47794747794347793f47793b483c58483c50483a4c483a4048384047793747793348204448182847792f48014c48014447792b47792747e15447e01847792347aa3947c82447aa3147a94d47a83d47a83547784647782b47892947892147782a47782344303c47304e47603c47304a47304647383c47382c47382447304244303546834f46834b46834746f23846f13846f13446f03846834346e24846814f46814b46814746814346813f46813b46945846945046924046904046813746813344303446684c46682c44303346504c46504444302f45da5e45da5245da4a46245046204045da4645d94e45d94a46024045d94645d94245d93e45d93245d85644302e45914c45914445913c45904c45983c45983445982c45902c44302b45784c457844443027451a4e451a4a455a40451a46451a42451a3e451a3245195e45195245194a45194644302645083444914c44f83c44914444e82c44913444d03c44d03444905c44b03c44b03444b02444905444904c44983c44902c44302344804c44301f44701d44301e44384644383e44383d44383c44383544382e44301d000843422c5f441838422c5b422c5743ea3843e93843e93443e838422c5343c35943c35143c14943c145422b5e43934943934143a25843915d439151422b5643735443725843705842295f43614442295b434b6c43486042295743295c43295443294442295343183842294f42294b42ed6842ed6042ea5042e85042294742d25442d01842294342825a42825642824e42824242a24842815e42815a42815642815242293942724842345e42345a42345642345242315a42315642313e42313242293500083f3bcc5f3bcc5b3bcc5741f34841f24841f2443bcc5341d13841d03841d0343bcb5b41b13841b03841b0343bcb533bcb4b3bcb43417b584179584178584178543bca5f41683c4158284158243bca5b41346c41346041306c4130603bca574111284110284110243bca533bca4f3bca4b40e56840e56040e3503bca473bca4340b93840b83840b8343bca3f40892840985c4098544088284088243bca3340785c3bc95b40504e40504d4050454050153bc95a403b5140385d3bc95640205c40204c3bc953400b564008353bc94e3ff1683ff1583bc85f3f6b5d3f6b553fd0283f6a593f6a513f6a493f69593f69513f69493f69453f685a3f68593f803c3f68513f684a3f68463bc85e3f496c3f48543f482c3bc85b3f18453f183e3f182e3f18263f181d3bc85a3f09583bc8573e845e3e834d3ee8503e83453e82513ed0283e82493e82413eba483e815d3e81513e81493e81413e80493e883c3e80413bc8563e705c3e49643e48543e58543e484c3e482c3bc8533db95a3e305c3db9563db85d3db8453db83e3e085c3db83d3de84a3de8463de82a3db83c3db8353db82e3db8263dc03c3db81d3bc8523bc83f3da0283d2b5a3d2b4a3d2a5e3d2a5a3d2a563d69283d69243d2a523d58183d29313d29293d29253d38243d285a3d282a3bc83e3d182c3bc8333bc82f3c8a4a3c8a463cf2483c895e3c895a3c89563c89523c893e3cb95c3cb9543c89323c885a3ca1383c984c3c88563c884e3bc82e3c513c3c506c3c50643c504c3c592c3c502c3bc82b3bc8273c3a483bfa5e3bfa5a3bfa563bfa523bfa3e3bfa323bf94a3bf9463bc8263be82c3bd9343bd82c3bc8233bc81e00083b3ba9393bb2303ba935390c5a3b6b4e3b6b423b6a3a3b802a3b6a383b69393b6935390c523b44683b44603b44583b4058390b5f3b335c390b5b3b0c603b0c583b0c503b0860390b573adb5c3ada383ad9383ad9343ad838390b533abc583aba583ab85839095f3a9d683a9d603a995c39095b3a8c603909573a55683a55603a515c3a514c3a51443a50183909533a135e3a135a3a13563a2a383a13523a115e3a115239094d39d25e39d25239d15e39d15a39d15639d93c39d15239094139c35c39093f39a25c39a25039a01839093b395d68395d60395a50397c5039594c396c5039594039585039093739424439415c39093339323839145239114139104d39103e39085a00083738f854316c5f316c5b38e06c316c5738c34838c24838c244316c5338913838a02c38a024389038389034316b5b387838387834316b53316b4b316b43384358384158384058384054316a5f382828382824316a5b37f46c37f46037f16037f06c37f83c37f060316a5737d82837d824316a53316a4f37c024316a4b379d68379d60379b5037985c316a47316a4337613837705c377054376038376034316a3f374828374824316a3337395431695b37215437214c31695337014137004d37004c31694631685f366b5936da3836d934366b5136c828366a59366a51366a4936aa4836695d36695536694936694536685936783c36685136684931685e36416c36405c36402c36401c31685b36304c35e14635e05635e04e35e04d35e03e35e02e35fa3035e02635e01e35e01d31685a316857352c5e352b5d352b55352b4935a23835a134352b41352a51352a49352a4135295d35295135624835604835294d35294535285135284935383c35284135283631685635185c34c96434c85c35005434c84c34c83c34e85434c83434d85434c82c34c81c31685333e05e33e05d33e04e33e04d33e03e34905c33e03d33e03c33e03533e02e34603c34603433e02d33e02c33e02634285c34284c34283c34283433e02533e02433e01e33f03c33f03433f02c33f02433e01d33e01c31685231683f33835a33834233825e33825a33825633825233982833813d33812933812531683e33702c31683331682f32f25a32f25632f24e32f24233382832f23e32f23233224832f15e32f15a32f15632f15232f13e32f13231682e32d93c32d82c31682b32cb4031682732ba48321a5e321a5a32a250321a56321a52321a3e321a39321a32321a31321a3032195a325b5032195632194e32194232193e32193232223832223032182231682632082c31d13431d06c31f02431d06431e02431d04c31d02c31682331681f31915a31905e31905a31905631905231901d31681e31712e31705a31705631681d000833314b58314a543148582d645f313a442d645b312a6c2d645730fb4830fa4430f94830f94430f8482d645330e23530e02a2d635a30935930c93430935130934930934530925a30924a3091493091452d625e304b5d304b51304b49306238306134304b4130495d3049512d625630035e30035a3003563019383019343003523001393001352d624e2fb45e2fb45a2fb4562fd1382fd1342fb4522fb25a2fb14d2fb1412d62462f7b582f7a6c2f92482f7a642f7a542f78582d615f2f69342d615b2f4a6c2f4a5c2f4a542d61572f294c2f29342f28182d61532f1a442d614f2f09342d614b2edd682edd602edb502eda5c2ed8502d61472ec8442ec0282eb14c2eb1342d61432e1b5a2e1a5a2e1a562e1a4e2e1a422e195e2e195a2e19562e594c2e59442e19522e194e2e194a2e2c582e2c502e29302e19462e19422d61292da35e2da35a2da3562da3522da34e2da34a2dd4582dd4502da3462da3422da15a2da1562da14e2da1422d61252d6b5a2d6a5e2d6a462d69292d68312d68252d605a00082f2d505424cc5f2d403c2d31482d304424cc5b2d13602d11602d106c24cc572ce3482ce2482ce2442ce1482ce04424cc532cc3582cc1582cc05424ca5f2cb13c2ca1282ca02424ca5b2c83602c81602c806c24ca572c702424ca532c53482c51482c504424ca4f2c402424ca4b2c30442c05682c20442c05602c03502c01502c005c24ca472bf13c2be1282be02424ca432bbb4a2bbb462bb9222bb82624ca312b6a312b68462b683d2b89292b88262b683c2b79302b682e2b681524c9522b02312b50442b005e2b403c2b00522b003d2b21292b20262b003c2b11302b002e2b001524c94a2a8b5d2a8b592a8b552ad1382ad1342a8b512a8b492a8b452a895d2a89592a89552a89512a89492a894524c85e29d34f29d34b29d3472a4a382a49382a49342a483829d3432a32482a304829d14f29d14b29d14729d14329d13f29d13b29e45829e45029e24029e04029d13729d13324c85c28b35d29b13829b13428b35128b34d29983828b34929885028b34529693829693429683828b34128b15d28b15129484828b14d29381828b14929285028b14528b14128b12128b05229002c28b04228d92128d83628d82d28d81e28b04028b84c28b84028b82c28b03a24c85626b34f28982c28903826b34b286a5028695c28695028685026b34728423828413828413428403826b343282a4828284826b14f28182c28101826b14b27eb5c27eb5027ea5027e85026b14726b14327ca3827c83826b13f26b13b279c58279c50279a4027984026b13727882c27801826b133274a4e274a42274a3a275b40274a3627481226b12127092127083627082d27201927082c27102027081e26b04226b92126b84e26e82c26b84226b82d26d01926b82c26c02026b81e26b03a24c85426235e26235a26235626813826813426235226214d266840262145262139264c58264c50262135263a4426212126204a26203a24c84e25cc5e25cc5a25f95c25f95025cc5625cc5225c94d25c94125c93d25c93524c846255a4a25b040255a4625595e25595a25595625595225594e25594a256c58256c5025594625594224c82e24d25e24d25a25335c25335024d25624d25224d24e24d24a25045825045024d24624d24224d14a24d14624d13124d02224c82600082b24ab5824b02824aa58200c5f249348249048200c5b247b60247860200c57244b48244a48244948244944244848200c5324313824313424124e241246241129241125200b5a23ea4e23ea4623e92923e925200b52239c5e23d144239c52239a5e239a5a239a56239a52239929239925200b4a23345e23814423345223325e23325a233256234a3c234928234924233252233129233125200b4222fb52231b5c22fb4a22fa3d22f82a22f828200a5a22db5822da5822d85820095f22c14c22c01820095b22ab6022a86020095722894c22902822893c20095322635822635022634822604820094f22514c20094b220568220560220350222c50220348221c5022034022025022005020094721e14c21e13c21e01820094321625e21625a21625621625221624e21a25c21a25421624a21624621624221615e21615221614a216c5021614620093d21503820d35a20d25e20d25220d24a212c5020d24620d15e20d15a20d15620d15220d14e20d14a20d14620d95c20d95420d14220093120735a20725a20704620703d20a14a20703c20903c20702d20824a20702c20701e20085220135a20134220125a20424820415820105e20283c20282c20105220103d20101e20084a0008271fe9581ff01c1fe8581cd45f1fd8481cd45b1fc3601fc0601cd4571f93481f92481f92441f91481f90481cd4531f73581f71581f70581cd25f1f60281cd25b1f4b601f48601cd2571f31281f30281cd2531f1b481f18481cd24f1f08281cd24b1edd681edd601edb501ed9501ed8501cd2471ec8281cd2431eab4a1eab461ea92a1cd2311e92311e913d1cd15a1e42311e404e1e40461e403d1e402e1e40261e401d1e49211e401c1cd05a1de15a1de04e1de0461de03d1e084a1e082a1de03c1de02e1de0261de83c1de01d1cd0521d615a1dc8481d605e1da82c1da8241da81c1d605a1d60561d903c1d60521d603d1d602e1d60261d683c1d601d1cd04a1cda311cd85e1d401c1cd85a1cd8561d103c1d102c1d10241d101c1cd8521cd83d1cd82e1cd8261cd81d1ce1211cd81c1cd0420008231cb9541cb8581a645f1ca9441a645b1c916c1c90601a64571c63481c62481c62441c61441c60481a64531c4b581c48581a625f1c38181a625b1a62571c20181a62531a624f1c08181a624b1be5681be5601be3501be0501a62471bcb541bc8181a62431b8b491b8b451b8a4a1ba02a1b8a481b89591b89511a615e1b635d1b63511b61491b61411a61561b235e1b235a1b23561b3a381b23521b21491b21411a614e1b12481ae45e1ae45a1ae4561ae4521ae1391ae1311a61461ad2481a995e1a99461ab8341a984e1a98261aa2301a98151a605a1a69461a685a1a68561a68261a68151a604200081f1a48581a485412ac5f1a383c1a28481a284412ac5b1a026c1a02601a006c1a006012ac5719cb4819ca4819ca4419c94819c84819c84412ac5319a93819a83819a83412ab5b19823819823419803819803412ab53195a38195a3419583819583412ab4b19293819385c19385419283819283412ab43191b5812aa5f12aa5b12aa5712aa5312aa4f12aa4b18d56818d56018d35012aa4712aa4312aa3f12aa3318a83c12a95b18904c18903c12a95318803c12a94b18703c12a94318601512a92e12a85f17cb59183a3818393417cb5117cb4917cb4518182817ca5918092417ca5117ca4917f24817c95d17c95517c85917d03c17c85112a85e17a96c17a83417a82c12a85b17712e17704e17704617703e17702517701d12a85a12a85716d45e16d35d16d35116d349172a3817293417283816d34116d25116d24916d24117024816d14d16d14516d04916e03c16d04116d01e12a85616c05c16916416b05416904c16903416995416902c12a85316285d16284e16284616283e16605c16283d16283c16283516282516303c16303416281d12a85212a84f15c35e15c35a15c35615fa3815c35215c23915c14d15c14515c04915c04115c01e12a84e15815c15806c15806415804c15803415894c15802c12a84b14b85e14b85d14b85c15583c14b85a14b85614b85514b85415303c14b85214b83e15105c15105414b83d14b83c14f05c14f05414b83514b82514c15c14c15414c13c14c13414b81d12a84a12a84714545e14545a145456148a3814545214534e14524114513d14513514503914503112a84614404c14295414283414282c12a84313c92e13c85e13c85a13c85613f83c13c85213c84d13c83e13d84c13c82513c81d12a84212a83f13b02813535a13a02813534213525e13525a13525613525213524e13524a13524613524213513d12a83e13402c12a83312ba3112b85e13184c13184412b85a12b85612b85212b84e12e85c12e85412b84a12b84612b84212b83d12c03c12b81d12a83212a81e00081b129a580e6c5f128a480e6c5b127a600e6c57126a381243481242481241481241441240480e6c53120c59122a44120c51121a3812094e1209460e6a5a11d45911d45111d14e11d14611d12e11d1220e6a52118c5e11ba44118c5211aa4811895e11895a1189561189520e6a4a11245e11245211215e11215a11215611393c11392c11392411381811215211212e1121220e6a4210db4f10db4b10db4710e23810e23410e13410e03810db430e6a3810934f10934b109347109a38109a341099381098381093430e6a30108238102b58102a68102a60102a58105944102a38104948102a301032381032301028580e695f100b48100b4010093c0e695b0fca600fca580fca500fca380fca300fd2380fc8600e69570fab480fab400fa93c0e69530f6a580f6a500f6a480f6a380f6a300f72380f68480e694f0f4b480f4b400f493c0e694b0ea5680ea5600f2a380ea3500ea2500f14500ea2480f04500ea2400ee4580ee4500ee14c0ea2380ec4580ec4500ec1400ea2300eaa380eaa300ea0500e69470e73480e73400e82300e72540e713c0e69430008170e49580e48580e485400145f0e30480e304400145b0dfa6c0dfa600df9600df86c0e003c0df8600014570dc3480dc2480dc2440dc1480dc0480dc0440014530d91380da04c0da0440d90380d903400135b0d62380d62340d61380d60380d60340013530d22380d22340d21380d305c0d30540d20380d203400134b0d01380d00380d00340013430ceb580ce85400125f00125b0cd06c0012570012530cb84400124f00124b0c8d680c8d600c8b500c885c00124700124300123f0012330c613400115b0c294e0c292d0c402c0c29260c29250c281600115a0c0b510c095d0c085d0011560be94c0be9340be92c0011530bcb560bc9350bc83500114e0bb1340bb12c00114b0ba1340011430b90140b595a0b59560b592d0b702c0b59260b59250b58160011420b0a310b09560b21210b204e0b28340b20420b09540b094e0b092600113a0adb5a0adb420ada5a0ad93d0ad83d0011360aaa5a0aaa420aaa380aa82d0aa82c0011260a91680a915800105f09cb5d09cb5509cb4909cb450a602809ca5909ca5109ca4909c95909c95109c85a09c8590a203c09c85109c84a09c84909c84809c84609e85409e84409c82a09d24809d15809c82600105e09a16c09a03c09a02c09a01c00105b09585609584e09584609583e09582e09582d09581e09581d00105a094958001057089c5e089b5d092a38089b51089b4d091050089b45089a5108f828089a49089a4108e24808995d08995508c81808994908994108985108984908a03c08984100105608885c08416408405c08705408405408605408404c08403c08402c08401c00105306d95a08285c06d95608195406d93a08083c06d93606d85e06d85d06d84e06d84d06d84c06d84607c85c06d84507984a07984607a84407982a07982606d84407803807802806d83e07605c07604c07604406d83d07304a07304607404407302a07302606d83c07184c07184406d83506d82e07004406d82d06d81e06e04406e03c06d81d00105206c95000104f06445a06445606435e06435a064356068a3806883806435206424906424106423906414906414106404906404106403900104e06195c06183c06182c06181c00104b05615a05615605614e05614205e95405613a05613605d04805605e05605a05605605b03c05605205604605984405883805882805603e05602e05602d05601e05601d00104a05495005494000104705384803dc5e03dc5a051a5005185003dc5605023805013403dc5203db5a04e35004e15003db5603db4e03da4104c12803da3904b02803da3103d94d048c58048c50048a4003d94503d93903d93103d85a04535004592804534003d85603d84203d84103d84003d83e04202c03d83904104c03d83203d83103f05403f03c03d82a03e24003d82600104603c84c03815403806c03b04403806403a04403804c03803c03802c03801c00104302605e02605d02605c03505403503c02605a02605602605502605403085c03084c03083c03082c03081c02605202604e02f05402604d02603e02c85c02c85402c84c02603d02603c02a85c02a85402603502602e02885402883c02602d02601e02685402683402601d00104202515402414802413800103f01835a02282801834a01825e02102801825a01825601f82801825201824e01d25c01d25401d02801824a01824601b82801824201813101a02401805a01802a01892101802800103e01702c00103300c95a01584800c85e01481c00c85a00c85601204c01204401203c00c85200c84e00c84a00c84600e05c00e05400e03c00e01c00c84200c83d00c81d00103200101f00505e00505a00505600983c00505200504e00705c00705400703c00504a00504600504200501d00101e00401400195a00195600194e00201400194200101d00081300001f 13 11
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 7490 bds_2 (dagTraceF m_2 s_2 8 f_2) (cur_2 0) s_2 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_0 : treeBlockF 0 32 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_1 : treeBlockF 32 64 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_2 : treeBlockF 64 96 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_3 : treeBlockF 96 128 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_4 : treeBlockF 128 160 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_5 : treeBlockF 160 192 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_6 : treeBlockF 192 224 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_7 : treeBlockF 224 256 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_8 : treeBlockF 256 288 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_9 : treeBlockF 288 320 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_10 : treeBlockF 320 352 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_11 : treeBlockF 352 384 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_12 : treeBlockF 384 416 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_13 : treeBlockF 416 448 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_14 : treeBlockF 448 480 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_15 : treeBlockF 480 512 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_16 : treeBlockF 512 544 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_17 : treeBlockF 544 576 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_18 : treeBlockF 576 608 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_19 : treeBlockF 608 640 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_20 : treeBlockF 640 672 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_21 : treeBlockF 672 704 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_22 : treeBlockF 704 736 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_23 : treeBlockF 736 768 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_24 : treeBlockF 768 800 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_25 : treeBlockF 800 832 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_26 : treeBlockF 832 864 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_27 : treeBlockF 864 896 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_28 : treeBlockF 896 928 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_29 : treeBlockF 928 960 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_30 : treeBlockF 960 992 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_82 : treeBlockF 2624 2656 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_83 : treeBlockF 2656 2688 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_84 : treeBlockF 2688 2720 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_85 : treeBlockF 2720 2752 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_86 : treeBlockF 2752 2784 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_87 : treeBlockF 2784 2816 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_88 : treeBlockF 2816 2848 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_89 : treeBlockF 2848 2880 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_90 : treeBlockF 2880 2912 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_91 : treeBlockF 2912 2944 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_92 : treeBlockF 2944 2976 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_93 : treeBlockF 2976 3008 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_94 : treeBlockF 3008 3040 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_95 : treeBlockF 3040 3072 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_96 : treeBlockF 3072 3104 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_97 : treeBlockF 3104 3136 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_98 : treeBlockF 3136 3168 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_99 : treeBlockF 3168 3200 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_100 : treeBlockF 3200 3232 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_101 : treeBlockF 3232 3264 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_102 : treeBlockF 3264 3296 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_103 : treeBlockF 3296 3328 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_104 : treeBlockF 3328 3360 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_105 : treeBlockF 3360 3392 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_106 : treeBlockF 3392 3424 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_107 : treeBlockF 3424 3456 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_108 : treeBlockF 3456 3488 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_109 : treeBlockF 3488 3520 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_110 : treeBlockF 3520 3552 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_111 : treeBlockF 3552 3584 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_112 : treeBlockF 3584 3616 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_113 : treeBlockF 3616 3648 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_114 : treeBlockF 3648 3680 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_115 : treeBlockF 3680 3712 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_116 : treeBlockF 3712 3744 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_117 : treeBlockF 3744 3776 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_118 : treeBlockF 3776 3808 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_119 : treeBlockF 3808 3840 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_120 : treeBlockF 3840 3872 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_121 : treeBlockF 3872 3904 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_122 : treeBlockF 3904 3936 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_123 : treeBlockF 3936 3968 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_124 : treeBlockF 3968 4000 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_125 : treeBlockF 4000 4032 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_126 : treeBlockF 4032 4064 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_127 : treeBlockF 4064 4096 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_128 : treeBlockF 4096 4128 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_129 : treeBlockF 4128 4160 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_130 : treeBlockF 4160 4192 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_131 : treeBlockF 4192 4224 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_132 : treeBlockF 4224 4256 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_133 : treeBlockF 4256 4288 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_134 : treeBlockF 4288 4320 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_135 : treeBlockF 4320 4352 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_136 : treeBlockF 4352 4384 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_137 : treeBlockF 4384 4416 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_138 : treeBlockF 4416 4448 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_139 : treeBlockF 4448 4480 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_140 : treeBlockF 4480 4512 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_141 : treeBlockF 4512 4544 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_142 : treeBlockF 4544 4576 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_143 : treeBlockF 4576 4608 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_144 : treeBlockF 4608 4640 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_145 : treeBlockF 4640 4672 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_146 : treeBlockF 4672 4704 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_147 : treeBlockF 4704 4736 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_148 : treeBlockF 4736 4768 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_149 : treeBlockF 4768 4800 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_150 : treeBlockF 4800 4832 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_151 : treeBlockF 4832 4864 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_152 : treeBlockF 4864 4896 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_153 : treeBlockF 4896 4928 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_154 : treeBlockF 4928 4960 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_155 : treeBlockF 4960 4992 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_156 : treeBlockF 4992 5024 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_157 : treeBlockF 5024 5056 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_158 : treeBlockF 5056 5088 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_159 : treeBlockF 5088 5120 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_160 : treeBlockF 5120 5152 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_161 : treeBlockF 5152 5184 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_162 : treeBlockF 5184 5216 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_163 : treeBlockF 5216 5248 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_164 : treeBlockF 5248 5280 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_165 : treeBlockF 5280 5312 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_166 : treeBlockF 5312 5344 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_167 : treeBlockF 5344 5376 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_168 : treeBlockF 5376 5408 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_169 : treeBlockF 5408 5440 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_170 : treeBlockF 5440 5472 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_171 : treeBlockF 5472 5504 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_172 : treeBlockF 5504 5536 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_173 : treeBlockF 5536 5568 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_174 : treeBlockF 5568 5600 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_175 : treeBlockF 5600 5632 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_176 : treeBlockF 5632 5664 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_177 : treeBlockF 5664 5696 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_178 : treeBlockF 5696 5728 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_179 : treeBlockF 5728 5760 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_180 : treeBlockF 5760 5792 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_181 : treeBlockF 5792 5824 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_182 : treeBlockF 5824 5856 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_183 : treeBlockF 5856 5888 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_184 : treeBlockF 5888 5920 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_185 : treeBlockF 5920 5952 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_186 : treeBlockF 5952 5984 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_187 : treeBlockF 5984 6016 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_188 : treeBlockF 6016 6048 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_189 : treeBlockF 6048 6080 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_190 : treeBlockF 6080 6112 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_191 : treeBlockF 6112 6144 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_192 : treeBlockF 6144 6176 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_193 : treeBlockF 6176 6208 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_194 : treeBlockF 6208 6240 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_195 : treeBlockF 6240 6272 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_196 : treeBlockF 6272 6304 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_197 : treeBlockF 6304 6336 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_198 : treeBlockF 6336 6368 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_199 : treeBlockF 6368 6400 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_200 : treeBlockF 6400 6432 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_201 : treeBlockF 6432 6464 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_202 : treeBlockF 6464 6496 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_203 : treeBlockF 6496 6528 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_204 : treeBlockF 6528 6560 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_205 : treeBlockF 6560 6592 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_206 : treeBlockF 6592 6624 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_207 : treeBlockF 6624 6656 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_208 : treeBlockF 6656 6688 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_209 : treeBlockF 6688 6720 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_210 : treeBlockF 6720 6752 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_211 : treeBlockF 6752 6784 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_212 : treeBlockF 6784 6816 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_213 : treeBlockF 6816 6848 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_214 : treeBlockF 6848 6880 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_215 : treeBlockF 6880 6912 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_216 : treeBlockF 6912 6944 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_217 : treeBlockF 6944 6976 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_218 : treeBlockF 6976 7008 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_219 : treeBlockF 7008 7040 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_220 : treeBlockF 7040 7072 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_221 : treeBlockF 7072 7104 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_222 : treeBlockF 7104 7136 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_223 : treeBlockF 7136 7168 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_224 : treeBlockF 7168 7200 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_225 : treeBlockF 7200 7232 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_226 : treeBlockF 7232 7264 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_227 : treeBlockF 7264 7296 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_228 : treeBlockF 7296 7328 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_229 : treeBlockF 7328 7360 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_230 : treeBlockF 7360 7392 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_231 : treeBlockF 7392 7424 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_232 : treeBlockF 7424 7456 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_233 : treeBlockF 7456 7488 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_234 : treeBlockF 7488 7490 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
theorem nj_2_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_2_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_2_1 h1 h2)
theorem nj_2_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_1 (fun _ h1 h2 => treeBlockF_at nb_2_2 h1 h2)
theorem nj_2_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_2 (fun _ h1 h2 => treeBlockF_at nb_2_3 h1 h2)
theorem nj_2_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_3 (fun _ h1 h2 => treeBlockF_at nb_2_4 h1 h2)
theorem nj_2_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_4 (fun _ h1 h2 => treeBlockF_at nb_2_5 h1 h2)
theorem nj_2_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_5 (fun _ h1 h2 => treeBlockF_at nb_2_6 h1 h2)
theorem nj_2_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_6 (fun _ h1 h2 => treeBlockF_at nb_2_7 h1 h2)
theorem nj_2_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_7 (fun _ h1 h2 => treeBlockF_at nb_2_8 h1 h2)
theorem nj_2_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_8 (fun _ h1 h2 => treeBlockF_at nb_2_9 h1 h2)
theorem nj_2_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_9 (fun _ h1 h2 => treeBlockF_at nb_2_10 h1 h2)
theorem nj_2_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_10 (fun _ h1 h2 => treeBlockF_at nb_2_11 h1 h2)
theorem nj_2_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_11 (fun _ h1 h2 => treeBlockF_at nb_2_12 h1 h2)
theorem nj_2_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_12 (fun _ h1 h2 => treeBlockF_at nb_2_13 h1 h2)
theorem nj_2_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_13 (fun _ h1 h2 => treeBlockF_at nb_2_14 h1 h2)
theorem nj_2_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_14 (fun _ h1 h2 => treeBlockF_at nb_2_15 h1 h2)
theorem nj_2_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_15 (fun _ h1 h2 => treeBlockF_at nb_2_16 h1 h2)
theorem nj_2_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_16 (fun _ h1 h2 => treeBlockF_at nb_2_17 h1 h2)
theorem nj_2_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_17 (fun _ h1 h2 => treeBlockF_at nb_2_18 h1 h2)
theorem nj_2_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_18 (fun _ h1 h2 => treeBlockF_at nb_2_19 h1 h2)
theorem nj_2_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_19 (fun _ h1 h2 => treeBlockF_at nb_2_20 h1 h2)
theorem nj_2_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_20 (fun _ h1 h2 => treeBlockF_at nb_2_21 h1 h2)
theorem nj_2_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_21 (fun _ h1 h2 => treeBlockF_at nb_2_22 h1 h2)
theorem nj_2_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_22 (fun _ h1 h2 => treeBlockF_at nb_2_23 h1 h2)
theorem nj_2_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_23 (fun _ h1 h2 => treeBlockF_at nb_2_24 h1 h2)
theorem nj_2_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_24 (fun _ h1 h2 => treeBlockF_at nb_2_25 h1 h2)
theorem nj_2_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_25 (fun _ h1 h2 => treeBlockF_at nb_2_26 h1 h2)
theorem nj_2_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_26 (fun _ h1 h2 => treeBlockF_at nb_2_27 h1 h2)
theorem nj_2_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_27 (fun _ h1 h2 => treeBlockF_at nb_2_28 h1 h2)
theorem nj_2_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_28 (fun _ h1 h2 => treeBlockF_at nb_2_29 h1 h2)
theorem nj_2_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_29 (fun _ h1 h2 => treeBlockF_at nb_2_30 h1 h2)
theorem nj_2_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_30 (fun _ h1 h2 => treeBlockF_at nb_2_31 h1 h2)
theorem nj_2_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_31 (fun _ h1 h2 => treeBlockF_at nb_2_32 h1 h2)
theorem nj_2_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_32 (fun _ h1 h2 => treeBlockF_at nb_2_33 h1 h2)
theorem nj_2_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_33 (fun _ h1 h2 => treeBlockF_at nb_2_34 h1 h2)
theorem nj_2_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_34 (fun _ h1 h2 => treeBlockF_at nb_2_35 h1 h2)
theorem nj_2_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_35 (fun _ h1 h2 => treeBlockF_at nb_2_36 h1 h2)
theorem nj_2_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_36 (fun _ h1 h2 => treeBlockF_at nb_2_37 h1 h2)
theorem nj_2_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_37 (fun _ h1 h2 => treeBlockF_at nb_2_38 h1 h2)
theorem nj_2_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_38 (fun _ h1 h2 => treeBlockF_at nb_2_39 h1 h2)
theorem nj_2_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_39 (fun _ h1 h2 => treeBlockF_at nb_2_40 h1 h2)
theorem nj_2_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_40 (fun _ h1 h2 => treeBlockF_at nb_2_41 h1 h2)
theorem nj_2_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_41 (fun _ h1 h2 => treeBlockF_at nb_2_42 h1 h2)
theorem nj_2_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_42 (fun _ h1 h2 => treeBlockF_at nb_2_43 h1 h2)
theorem nj_2_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_43 (fun _ h1 h2 => treeBlockF_at nb_2_44 h1 h2)
theorem nj_2_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_44 (fun _ h1 h2 => treeBlockF_at nb_2_45 h1 h2)
theorem nj_2_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_45 (fun _ h1 h2 => treeBlockF_at nb_2_46 h1 h2)
theorem nj_2_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_46 (fun _ h1 h2 => treeBlockF_at nb_2_47 h1 h2)
theorem nj_2_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_47 (fun _ h1 h2 => treeBlockF_at nb_2_48 h1 h2)
theorem nj_2_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_48 (fun _ h1 h2 => treeBlockF_at nb_2_49 h1 h2)
theorem nj_2_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_49 (fun _ h1 h2 => treeBlockF_at nb_2_50 h1 h2)
theorem nj_2_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_50 (fun _ h1 h2 => treeBlockF_at nb_2_51 h1 h2)
theorem nj_2_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_51 (fun _ h1 h2 => treeBlockF_at nb_2_52 h1 h2)
theorem nj_2_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_52 (fun _ h1 h2 => treeBlockF_at nb_2_53 h1 h2)
theorem nj_2_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_53 (fun _ h1 h2 => treeBlockF_at nb_2_54 h1 h2)
theorem nj_2_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_54 (fun _ h1 h2 => treeBlockF_at nb_2_55 h1 h2)
theorem nj_2_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_55 (fun _ h1 h2 => treeBlockF_at nb_2_56 h1 h2)
theorem nj_2_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_56 (fun _ h1 h2 => treeBlockF_at nb_2_57 h1 h2)
theorem nj_2_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_57 (fun _ h1 h2 => treeBlockF_at nb_2_58 h1 h2)
theorem nj_2_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_58 (fun _ h1 h2 => treeBlockF_at nb_2_59 h1 h2)
theorem nj_2_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_59 (fun _ h1 h2 => treeBlockF_at nb_2_60 h1 h2)
theorem nj_2_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_60 (fun _ h1 h2 => treeBlockF_at nb_2_61 h1 h2)
theorem nj_2_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_61 (fun _ h1 h2 => treeBlockF_at nb_2_62 h1 h2)
theorem nj_2_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_62 (fun _ h1 h2 => treeBlockF_at nb_2_63 h1 h2)
theorem nj_2_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_63 (fun _ h1 h2 => treeBlockF_at nb_2_64 h1 h2)
theorem nj_2_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_64 (fun _ h1 h2 => treeBlockF_at nb_2_65 h1 h2)
theorem nj_2_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_65 (fun _ h1 h2 => treeBlockF_at nb_2_66 h1 h2)
theorem nj_2_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_66 (fun _ h1 h2 => treeBlockF_at nb_2_67 h1 h2)
theorem nj_2_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_67 (fun _ h1 h2 => treeBlockF_at nb_2_68 h1 h2)
theorem nj_2_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_68 (fun _ h1 h2 => treeBlockF_at nb_2_69 h1 h2)
theorem nj_2_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_69 (fun _ h1 h2 => treeBlockF_at nb_2_70 h1 h2)
theorem nj_2_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_70 (fun _ h1 h2 => treeBlockF_at nb_2_71 h1 h2)
theorem nj_2_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_71 (fun _ h1 h2 => treeBlockF_at nb_2_72 h1 h2)
theorem nj_2_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_72 (fun _ h1 h2 => treeBlockF_at nb_2_73 h1 h2)
theorem nj_2_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_73 (fun _ h1 h2 => treeBlockF_at nb_2_74 h1 h2)
theorem nj_2_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_74 (fun _ h1 h2 => treeBlockF_at nb_2_75 h1 h2)
theorem nj_2_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_75 (fun _ h1 h2 => treeBlockF_at nb_2_76 h1 h2)
theorem nj_2_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_76 (fun _ h1 h2 => treeBlockF_at nb_2_77 h1 h2)
theorem nj_2_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_77 (fun _ h1 h2 => treeBlockF_at nb_2_78 h1 h2)
theorem nj_2_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_78 (fun _ h1 h2 => treeBlockF_at nb_2_79 h1 h2)
theorem nj_2_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_79 (fun _ h1 h2 => treeBlockF_at nb_2_80 h1 h2)
theorem nj_2_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_80 (fun _ h1 h2 => treeBlockF_at nb_2_81 h1 h2)
theorem nj_2_82 : ∀ i, 0 ≤ i → i < 2656 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_81 (fun _ h1 h2 => treeBlockF_at nb_2_82 h1 h2)
theorem nj_2_83 : ∀ i, 0 ≤ i → i < 2688 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_82 (fun _ h1 h2 => treeBlockF_at nb_2_83 h1 h2)
theorem nj_2_84 : ∀ i, 0 ≤ i → i < 2720 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_83 (fun _ h1 h2 => treeBlockF_at nb_2_84 h1 h2)
theorem nj_2_85 : ∀ i, 0 ≤ i → i < 2752 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_84 (fun _ h1 h2 => treeBlockF_at nb_2_85 h1 h2)
theorem nj_2_86 : ∀ i, 0 ≤ i → i < 2784 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_85 (fun _ h1 h2 => treeBlockF_at nb_2_86 h1 h2)
theorem nj_2_87 : ∀ i, 0 ≤ i → i < 2816 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_86 (fun _ h1 h2 => treeBlockF_at nb_2_87 h1 h2)
theorem nj_2_88 : ∀ i, 0 ≤ i → i < 2848 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_87 (fun _ h1 h2 => treeBlockF_at nb_2_88 h1 h2)
theorem nj_2_89 : ∀ i, 0 ≤ i → i < 2880 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_88 (fun _ h1 h2 => treeBlockF_at nb_2_89 h1 h2)
theorem nj_2_90 : ∀ i, 0 ≤ i → i < 2912 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_89 (fun _ h1 h2 => treeBlockF_at nb_2_90 h1 h2)
theorem nj_2_91 : ∀ i, 0 ≤ i → i < 2944 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_90 (fun _ h1 h2 => treeBlockF_at nb_2_91 h1 h2)
theorem nj_2_92 : ∀ i, 0 ≤ i → i < 2976 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_91 (fun _ h1 h2 => treeBlockF_at nb_2_92 h1 h2)
theorem nj_2_93 : ∀ i, 0 ≤ i → i < 3008 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_92 (fun _ h1 h2 => treeBlockF_at nb_2_93 h1 h2)
theorem nj_2_94 : ∀ i, 0 ≤ i → i < 3040 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_93 (fun _ h1 h2 => treeBlockF_at nb_2_94 h1 h2)
theorem nj_2_95 : ∀ i, 0 ≤ i → i < 3072 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_94 (fun _ h1 h2 => treeBlockF_at nb_2_95 h1 h2)
theorem nj_2_96 : ∀ i, 0 ≤ i → i < 3104 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_95 (fun _ h1 h2 => treeBlockF_at nb_2_96 h1 h2)
theorem nj_2_97 : ∀ i, 0 ≤ i → i < 3136 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_96 (fun _ h1 h2 => treeBlockF_at nb_2_97 h1 h2)
theorem nj_2_98 : ∀ i, 0 ≤ i → i < 3168 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_97 (fun _ h1 h2 => treeBlockF_at nb_2_98 h1 h2)
theorem nj_2_99 : ∀ i, 0 ≤ i → i < 3200 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_98 (fun _ h1 h2 => treeBlockF_at nb_2_99 h1 h2)
theorem nj_2_100 : ∀ i, 0 ≤ i → i < 3232 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_99 (fun _ h1 h2 => treeBlockF_at nb_2_100 h1 h2)
theorem nj_2_101 : ∀ i, 0 ≤ i → i < 3264 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_100 (fun _ h1 h2 => treeBlockF_at nb_2_101 h1 h2)
theorem nj_2_102 : ∀ i, 0 ≤ i → i < 3296 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_101 (fun _ h1 h2 => treeBlockF_at nb_2_102 h1 h2)
theorem nj_2_103 : ∀ i, 0 ≤ i → i < 3328 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_102 (fun _ h1 h2 => treeBlockF_at nb_2_103 h1 h2)
theorem nj_2_104 : ∀ i, 0 ≤ i → i < 3360 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_103 (fun _ h1 h2 => treeBlockF_at nb_2_104 h1 h2)
theorem nj_2_105 : ∀ i, 0 ≤ i → i < 3392 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_104 (fun _ h1 h2 => treeBlockF_at nb_2_105 h1 h2)
theorem nj_2_106 : ∀ i, 0 ≤ i → i < 3424 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_105 (fun _ h1 h2 => treeBlockF_at nb_2_106 h1 h2)
theorem nj_2_107 : ∀ i, 0 ≤ i → i < 3456 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_106 (fun _ h1 h2 => treeBlockF_at nb_2_107 h1 h2)
theorem nj_2_108 : ∀ i, 0 ≤ i → i < 3488 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_107 (fun _ h1 h2 => treeBlockF_at nb_2_108 h1 h2)
theorem nj_2_109 : ∀ i, 0 ≤ i → i < 3520 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_108 (fun _ h1 h2 => treeBlockF_at nb_2_109 h1 h2)
theorem nj_2_110 : ∀ i, 0 ≤ i → i < 3552 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_109 (fun _ h1 h2 => treeBlockF_at nb_2_110 h1 h2)
theorem nj_2_111 : ∀ i, 0 ≤ i → i < 3584 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_110 (fun _ h1 h2 => treeBlockF_at nb_2_111 h1 h2)
theorem nj_2_112 : ∀ i, 0 ≤ i → i < 3616 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_111 (fun _ h1 h2 => treeBlockF_at nb_2_112 h1 h2)
theorem nj_2_113 : ∀ i, 0 ≤ i → i < 3648 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_112 (fun _ h1 h2 => treeBlockF_at nb_2_113 h1 h2)
theorem nj_2_114 : ∀ i, 0 ≤ i → i < 3680 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_113 (fun _ h1 h2 => treeBlockF_at nb_2_114 h1 h2)
theorem nj_2_115 : ∀ i, 0 ≤ i → i < 3712 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_114 (fun _ h1 h2 => treeBlockF_at nb_2_115 h1 h2)
theorem nj_2_116 : ∀ i, 0 ≤ i → i < 3744 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_115 (fun _ h1 h2 => treeBlockF_at nb_2_116 h1 h2)
theorem nj_2_117 : ∀ i, 0 ≤ i → i < 3776 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_116 (fun _ h1 h2 => treeBlockF_at nb_2_117 h1 h2)
theorem nj_2_118 : ∀ i, 0 ≤ i → i < 3808 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_117 (fun _ h1 h2 => treeBlockF_at nb_2_118 h1 h2)
theorem nj_2_119 : ∀ i, 0 ≤ i → i < 3840 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_118 (fun _ h1 h2 => treeBlockF_at nb_2_119 h1 h2)
theorem nj_2_120 : ∀ i, 0 ≤ i → i < 3872 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_119 (fun _ h1 h2 => treeBlockF_at nb_2_120 h1 h2)
theorem nj_2_121 : ∀ i, 0 ≤ i → i < 3904 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_120 (fun _ h1 h2 => treeBlockF_at nb_2_121 h1 h2)
theorem nj_2_122 : ∀ i, 0 ≤ i → i < 3936 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_121 (fun _ h1 h2 => treeBlockF_at nb_2_122 h1 h2)
theorem nj_2_123 : ∀ i, 0 ≤ i → i < 3968 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_122 (fun _ h1 h2 => treeBlockF_at nb_2_123 h1 h2)
theorem nj_2_124 : ∀ i, 0 ≤ i → i < 4000 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_123 (fun _ h1 h2 => treeBlockF_at nb_2_124 h1 h2)
theorem nj_2_125 : ∀ i, 0 ≤ i → i < 4032 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_124 (fun _ h1 h2 => treeBlockF_at nb_2_125 h1 h2)
theorem nj_2_126 : ∀ i, 0 ≤ i → i < 4064 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_125 (fun _ h1 h2 => treeBlockF_at nb_2_126 h1 h2)
theorem nj_2_127 : ∀ i, 0 ≤ i → i < 4096 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_126 (fun _ h1 h2 => treeBlockF_at nb_2_127 h1 h2)
theorem nj_2_128 : ∀ i, 0 ≤ i → i < 4128 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_127 (fun _ h1 h2 => treeBlockF_at nb_2_128 h1 h2)
theorem nj_2_129 : ∀ i, 0 ≤ i → i < 4160 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_128 (fun _ h1 h2 => treeBlockF_at nb_2_129 h1 h2)
theorem nj_2_130 : ∀ i, 0 ≤ i → i < 4192 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_129 (fun _ h1 h2 => treeBlockF_at nb_2_130 h1 h2)
theorem nj_2_131 : ∀ i, 0 ≤ i → i < 4224 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_130 (fun _ h1 h2 => treeBlockF_at nb_2_131 h1 h2)
theorem nj_2_132 : ∀ i, 0 ≤ i → i < 4256 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_131 (fun _ h1 h2 => treeBlockF_at nb_2_132 h1 h2)
theorem nj_2_133 : ∀ i, 0 ≤ i → i < 4288 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_132 (fun _ h1 h2 => treeBlockF_at nb_2_133 h1 h2)
theorem nj_2_134 : ∀ i, 0 ≤ i → i < 4320 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_133 (fun _ h1 h2 => treeBlockF_at nb_2_134 h1 h2)
theorem nj_2_135 : ∀ i, 0 ≤ i → i < 4352 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_134 (fun _ h1 h2 => treeBlockF_at nb_2_135 h1 h2)
theorem nj_2_136 : ∀ i, 0 ≤ i → i < 4384 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_135 (fun _ h1 h2 => treeBlockF_at nb_2_136 h1 h2)
theorem nj_2_137 : ∀ i, 0 ≤ i → i < 4416 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_136 (fun _ h1 h2 => treeBlockF_at nb_2_137 h1 h2)
theorem nj_2_138 : ∀ i, 0 ≤ i → i < 4448 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_137 (fun _ h1 h2 => treeBlockF_at nb_2_138 h1 h2)
theorem nj_2_139 : ∀ i, 0 ≤ i → i < 4480 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_138 (fun _ h1 h2 => treeBlockF_at nb_2_139 h1 h2)
theorem nj_2_140 : ∀ i, 0 ≤ i → i < 4512 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_139 (fun _ h1 h2 => treeBlockF_at nb_2_140 h1 h2)
theorem nj_2_141 : ∀ i, 0 ≤ i → i < 4544 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_140 (fun _ h1 h2 => treeBlockF_at nb_2_141 h1 h2)
theorem nj_2_142 : ∀ i, 0 ≤ i → i < 4576 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_141 (fun _ h1 h2 => treeBlockF_at nb_2_142 h1 h2)
theorem nj_2_143 : ∀ i, 0 ≤ i → i < 4608 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_142 (fun _ h1 h2 => treeBlockF_at nb_2_143 h1 h2)
theorem nj_2_144 : ∀ i, 0 ≤ i → i < 4640 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_143 (fun _ h1 h2 => treeBlockF_at nb_2_144 h1 h2)
theorem nj_2_145 : ∀ i, 0 ≤ i → i < 4672 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_144 (fun _ h1 h2 => treeBlockF_at nb_2_145 h1 h2)
theorem nj_2_146 : ∀ i, 0 ≤ i → i < 4704 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_145 (fun _ h1 h2 => treeBlockF_at nb_2_146 h1 h2)
theorem nj_2_147 : ∀ i, 0 ≤ i → i < 4736 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_146 (fun _ h1 h2 => treeBlockF_at nb_2_147 h1 h2)
theorem nj_2_148 : ∀ i, 0 ≤ i → i < 4768 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_147 (fun _ h1 h2 => treeBlockF_at nb_2_148 h1 h2)
theorem nj_2_149 : ∀ i, 0 ≤ i → i < 4800 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_148 (fun _ h1 h2 => treeBlockF_at nb_2_149 h1 h2)
theorem nj_2_150 : ∀ i, 0 ≤ i → i < 4832 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_149 (fun _ h1 h2 => treeBlockF_at nb_2_150 h1 h2)
theorem nj_2_151 : ∀ i, 0 ≤ i → i < 4864 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_150 (fun _ h1 h2 => treeBlockF_at nb_2_151 h1 h2)
theorem nj_2_152 : ∀ i, 0 ≤ i → i < 4896 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_151 (fun _ h1 h2 => treeBlockF_at nb_2_152 h1 h2)
theorem nj_2_153 : ∀ i, 0 ≤ i → i < 4928 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_152 (fun _ h1 h2 => treeBlockF_at nb_2_153 h1 h2)
theorem nj_2_154 : ∀ i, 0 ≤ i → i < 4960 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_153 (fun _ h1 h2 => treeBlockF_at nb_2_154 h1 h2)
theorem nj_2_155 : ∀ i, 0 ≤ i → i < 4992 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_154 (fun _ h1 h2 => treeBlockF_at nb_2_155 h1 h2)
theorem nj_2_156 : ∀ i, 0 ≤ i → i < 5024 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_155 (fun _ h1 h2 => treeBlockF_at nb_2_156 h1 h2)
theorem nj_2_157 : ∀ i, 0 ≤ i → i < 5056 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_156 (fun _ h1 h2 => treeBlockF_at nb_2_157 h1 h2)
theorem nj_2_158 : ∀ i, 0 ≤ i → i < 5088 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_157 (fun _ h1 h2 => treeBlockF_at nb_2_158 h1 h2)
theorem nj_2_159 : ∀ i, 0 ≤ i → i < 5120 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_158 (fun _ h1 h2 => treeBlockF_at nb_2_159 h1 h2)
theorem nj_2_160 : ∀ i, 0 ≤ i → i < 5152 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_159 (fun _ h1 h2 => treeBlockF_at nb_2_160 h1 h2)
theorem nj_2_161 : ∀ i, 0 ≤ i → i < 5184 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_160 (fun _ h1 h2 => treeBlockF_at nb_2_161 h1 h2)
theorem nj_2_162 : ∀ i, 0 ≤ i → i < 5216 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_161 (fun _ h1 h2 => treeBlockF_at nb_2_162 h1 h2)
theorem nj_2_163 : ∀ i, 0 ≤ i → i < 5248 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_162 (fun _ h1 h2 => treeBlockF_at nb_2_163 h1 h2)
theorem nj_2_164 : ∀ i, 0 ≤ i → i < 5280 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_163 (fun _ h1 h2 => treeBlockF_at nb_2_164 h1 h2)
theorem nj_2_165 : ∀ i, 0 ≤ i → i < 5312 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_164 (fun _ h1 h2 => treeBlockF_at nb_2_165 h1 h2)
theorem nj_2_166 : ∀ i, 0 ≤ i → i < 5344 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_165 (fun _ h1 h2 => treeBlockF_at nb_2_166 h1 h2)
theorem nj_2_167 : ∀ i, 0 ≤ i → i < 5376 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_166 (fun _ h1 h2 => treeBlockF_at nb_2_167 h1 h2)
theorem nj_2_168 : ∀ i, 0 ≤ i → i < 5408 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_167 (fun _ h1 h2 => treeBlockF_at nb_2_168 h1 h2)
theorem nj_2_169 : ∀ i, 0 ≤ i → i < 5440 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_168 (fun _ h1 h2 => treeBlockF_at nb_2_169 h1 h2)
theorem nj_2_170 : ∀ i, 0 ≤ i → i < 5472 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_169 (fun _ h1 h2 => treeBlockF_at nb_2_170 h1 h2)
theorem nj_2_171 : ∀ i, 0 ≤ i → i < 5504 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_170 (fun _ h1 h2 => treeBlockF_at nb_2_171 h1 h2)
theorem nj_2_172 : ∀ i, 0 ≤ i → i < 5536 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_171 (fun _ h1 h2 => treeBlockF_at nb_2_172 h1 h2)
theorem nj_2_173 : ∀ i, 0 ≤ i → i < 5568 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_172 (fun _ h1 h2 => treeBlockF_at nb_2_173 h1 h2)
theorem nj_2_174 : ∀ i, 0 ≤ i → i < 5600 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_173 (fun _ h1 h2 => treeBlockF_at nb_2_174 h1 h2)
theorem nj_2_175 : ∀ i, 0 ≤ i → i < 5632 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_174 (fun _ h1 h2 => treeBlockF_at nb_2_175 h1 h2)
theorem nj_2_176 : ∀ i, 0 ≤ i → i < 5664 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_175 (fun _ h1 h2 => treeBlockF_at nb_2_176 h1 h2)
theorem nj_2_177 : ∀ i, 0 ≤ i → i < 5696 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_176 (fun _ h1 h2 => treeBlockF_at nb_2_177 h1 h2)
theorem nj_2_178 : ∀ i, 0 ≤ i → i < 5728 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_177 (fun _ h1 h2 => treeBlockF_at nb_2_178 h1 h2)
theorem nj_2_179 : ∀ i, 0 ≤ i → i < 5760 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_178 (fun _ h1 h2 => treeBlockF_at nb_2_179 h1 h2)
theorem nj_2_180 : ∀ i, 0 ≤ i → i < 5792 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_179 (fun _ h1 h2 => treeBlockF_at nb_2_180 h1 h2)
theorem nj_2_181 : ∀ i, 0 ≤ i → i < 5824 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_180 (fun _ h1 h2 => treeBlockF_at nb_2_181 h1 h2)
theorem nj_2_182 : ∀ i, 0 ≤ i → i < 5856 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_181 (fun _ h1 h2 => treeBlockF_at nb_2_182 h1 h2)
theorem nj_2_183 : ∀ i, 0 ≤ i → i < 5888 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_182 (fun _ h1 h2 => treeBlockF_at nb_2_183 h1 h2)
theorem nj_2_184 : ∀ i, 0 ≤ i → i < 5920 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_183 (fun _ h1 h2 => treeBlockF_at nb_2_184 h1 h2)
theorem nj_2_185 : ∀ i, 0 ≤ i → i < 5952 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_184 (fun _ h1 h2 => treeBlockF_at nb_2_185 h1 h2)
theorem nj_2_186 : ∀ i, 0 ≤ i → i < 5984 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_185 (fun _ h1 h2 => treeBlockF_at nb_2_186 h1 h2)
theorem nj_2_187 : ∀ i, 0 ≤ i → i < 6016 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_186 (fun _ h1 h2 => treeBlockF_at nb_2_187 h1 h2)
theorem nj_2_188 : ∀ i, 0 ≤ i → i < 6048 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_187 (fun _ h1 h2 => treeBlockF_at nb_2_188 h1 h2)
theorem nj_2_189 : ∀ i, 0 ≤ i → i < 6080 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_188 (fun _ h1 h2 => treeBlockF_at nb_2_189 h1 h2)
theorem nj_2_190 : ∀ i, 0 ≤ i → i < 6112 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_189 (fun _ h1 h2 => treeBlockF_at nb_2_190 h1 h2)
theorem nj_2_191 : ∀ i, 0 ≤ i → i < 6144 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_190 (fun _ h1 h2 => treeBlockF_at nb_2_191 h1 h2)
theorem nj_2_192 : ∀ i, 0 ≤ i → i < 6176 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_191 (fun _ h1 h2 => treeBlockF_at nb_2_192 h1 h2)
theorem nj_2_193 : ∀ i, 0 ≤ i → i < 6208 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_192 (fun _ h1 h2 => treeBlockF_at nb_2_193 h1 h2)
theorem nj_2_194 : ∀ i, 0 ≤ i → i < 6240 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_193 (fun _ h1 h2 => treeBlockF_at nb_2_194 h1 h2)
theorem nj_2_195 : ∀ i, 0 ≤ i → i < 6272 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_194 (fun _ h1 h2 => treeBlockF_at nb_2_195 h1 h2)
theorem nj_2_196 : ∀ i, 0 ≤ i → i < 6304 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_195 (fun _ h1 h2 => treeBlockF_at nb_2_196 h1 h2)
theorem nj_2_197 : ∀ i, 0 ≤ i → i < 6336 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_196 (fun _ h1 h2 => treeBlockF_at nb_2_197 h1 h2)
theorem nj_2_198 : ∀ i, 0 ≤ i → i < 6368 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_197 (fun _ h1 h2 => treeBlockF_at nb_2_198 h1 h2)
theorem nj_2_199 : ∀ i, 0 ≤ i → i < 6400 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_198 (fun _ h1 h2 => treeBlockF_at nb_2_199 h1 h2)
theorem nj_2_200 : ∀ i, 0 ≤ i → i < 6432 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_199 (fun _ h1 h2 => treeBlockF_at nb_2_200 h1 h2)
theorem nj_2_201 : ∀ i, 0 ≤ i → i < 6464 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_200 (fun _ h1 h2 => treeBlockF_at nb_2_201 h1 h2)
theorem nj_2_202 : ∀ i, 0 ≤ i → i < 6496 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_201 (fun _ h1 h2 => treeBlockF_at nb_2_202 h1 h2)
theorem nj_2_203 : ∀ i, 0 ≤ i → i < 6528 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_202 (fun _ h1 h2 => treeBlockF_at nb_2_203 h1 h2)
theorem nj_2_204 : ∀ i, 0 ≤ i → i < 6560 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_203 (fun _ h1 h2 => treeBlockF_at nb_2_204 h1 h2)
theorem nj_2_205 : ∀ i, 0 ≤ i → i < 6592 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_204 (fun _ h1 h2 => treeBlockF_at nb_2_205 h1 h2)
theorem nj_2_206 : ∀ i, 0 ≤ i → i < 6624 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_205 (fun _ h1 h2 => treeBlockF_at nb_2_206 h1 h2)
theorem nj_2_207 : ∀ i, 0 ≤ i → i < 6656 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_206 (fun _ h1 h2 => treeBlockF_at nb_2_207 h1 h2)
theorem nj_2_208 : ∀ i, 0 ≤ i → i < 6688 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_207 (fun _ h1 h2 => treeBlockF_at nb_2_208 h1 h2)
theorem nj_2_209 : ∀ i, 0 ≤ i → i < 6720 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_208 (fun _ h1 h2 => treeBlockF_at nb_2_209 h1 h2)
theorem nj_2_210 : ∀ i, 0 ≤ i → i < 6752 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_209 (fun _ h1 h2 => treeBlockF_at nb_2_210 h1 h2)
theorem nj_2_211 : ∀ i, 0 ≤ i → i < 6784 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_210 (fun _ h1 h2 => treeBlockF_at nb_2_211 h1 h2)
theorem nj_2_212 : ∀ i, 0 ≤ i → i < 6816 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_211 (fun _ h1 h2 => treeBlockF_at nb_2_212 h1 h2)
theorem nj_2_213 : ∀ i, 0 ≤ i → i < 6848 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_212 (fun _ h1 h2 => treeBlockF_at nb_2_213 h1 h2)
theorem nj_2_214 : ∀ i, 0 ≤ i → i < 6880 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_213 (fun _ h1 h2 => treeBlockF_at nb_2_214 h1 h2)
theorem nj_2_215 : ∀ i, 0 ≤ i → i < 6912 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_214 (fun _ h1 h2 => treeBlockF_at nb_2_215 h1 h2)
theorem nj_2_216 : ∀ i, 0 ≤ i → i < 6944 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_215 (fun _ h1 h2 => treeBlockF_at nb_2_216 h1 h2)
theorem nj_2_217 : ∀ i, 0 ≤ i → i < 6976 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_216 (fun _ h1 h2 => treeBlockF_at nb_2_217 h1 h2)
theorem nj_2_218 : ∀ i, 0 ≤ i → i < 7008 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_217 (fun _ h1 h2 => treeBlockF_at nb_2_218 h1 h2)
theorem nj_2_219 : ∀ i, 0 ≤ i → i < 7040 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_218 (fun _ h1 h2 => treeBlockF_at nb_2_219 h1 h2)
theorem nj_2_220 : ∀ i, 0 ≤ i → i < 7072 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_219 (fun _ h1 h2 => treeBlockF_at nb_2_220 h1 h2)
theorem nj_2_221 : ∀ i, 0 ≤ i → i < 7104 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_220 (fun _ h1 h2 => treeBlockF_at nb_2_221 h1 h2)
theorem nj_2_222 : ∀ i, 0 ≤ i → i < 7136 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_221 (fun _ h1 h2 => treeBlockF_at nb_2_222 h1 h2)
theorem nj_2_223 : ∀ i, 0 ≤ i → i < 7168 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_222 (fun _ h1 h2 => treeBlockF_at nb_2_223 h1 h2)
theorem nj_2_224 : ∀ i, 0 ≤ i → i < 7200 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_223 (fun _ h1 h2 => treeBlockF_at nb_2_224 h1 h2)
theorem nj_2_225 : ∀ i, 0 ≤ i → i < 7232 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_224 (fun _ h1 h2 => treeBlockF_at nb_2_225 h1 h2)
theorem nj_2_226 : ∀ i, 0 ≤ i → i < 7264 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_225 (fun _ h1 h2 => treeBlockF_at nb_2_226 h1 h2)
theorem nj_2_227 : ∀ i, 0 ≤ i → i < 7296 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_226 (fun _ h1 h2 => treeBlockF_at nb_2_227 h1 h2)
theorem nj_2_228 : ∀ i, 0 ≤ i → i < 7328 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_227 (fun _ h1 h2 => treeBlockF_at nb_2_228 h1 h2)
theorem nj_2_229 : ∀ i, 0 ≤ i → i < 7360 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_228 (fun _ h1 h2 => treeBlockF_at nb_2_229 h1 h2)
theorem nj_2_230 : ∀ i, 0 ≤ i → i < 7392 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_229 (fun _ h1 h2 => treeBlockF_at nb_2_230 h1 h2)
theorem nj_2_231 : ∀ i, 0 ≤ i → i < 7424 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_230 (fun _ h1 h2 => treeBlockF_at nb_2_231 h1 h2)
theorem nj_2_232 : ∀ i, 0 ≤ i → i < 7456 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_231 (fun _ h1 h2 => treeBlockF_at nb_2_232 h1 h2)
theorem nj_2_233 : ∀ i, 0 ≤ i → i < 7488 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_232 (fun _ h1 h2 => treeBlockF_at nb_2_233 h1 h2)
theorem nj_2_234 : ∀ i, 0 ≤ i → i < 7490 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_233 (fun _ h1 h2 => treeBlockF_at nb_2_234 h1 h2)
theorem nc_2 : ∀ i, 0 ≤ i → i < 7490 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := nj_2_234
theorem lb_2 : LowerBin m_2 s_2 g_2 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def g_3 : Nat := 0x111f153f131f5f7f
def ep_3 : Nat := 0x2004a400000042000004c60000e002a000c0020000e040c020e0a0811101030131000201110150010105040
theorem epk_3 : ep_3 = edgePack fullMask g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 9, g_2)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_3 : ∀ b ∈ bds_3, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x7f 1 1 1 1 6 63 7 127
def f_3 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 fullMask g_3 ep_3 0 bds_3 (dagTraceF fullMask rootStock 8 f_3) (cur_3 0) rootStock 8 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 fullMask g_3 ep_3 bds_3 0 (dagTraceF fullMask rootStock 8 f_3) cur_3 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_3 : LowerBin fullMask rootStock g_3 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def wg : List Gate := [⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 12]⟩]
theorem wfits : Monotone2 ⟨wg, 15⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 15⟩ (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3974144128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717568 * 2 ^ 32 + 3974144128)) (10 - 1) := by
  rw [show canon fullMask (4007717568 * 2 ^ 32 + 3974144128) = g_3 by decide]
  exact lb_3

end PEqualNP.Outside.L_meta_123284

theorem PEqualNP.Outside.L_meta_123284 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717568 * 2 ^ 32 + 3974144128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3974144128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123284.table2_from_lowerBin (4007717568 * 2 ^ 32 + 3974144128) 10 PEqualNP.Outside.L_meta_123284.root_lb PEqualNP.Outside.L_meta_123284.wg 15 rfl PEqualNP.Outside.L_meta_123284.wfits PEqualNP.Outside.L_meta_123284.weval
