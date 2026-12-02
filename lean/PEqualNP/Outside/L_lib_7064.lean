import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7064
def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
def label (x : Fin 6 → Bool) : Prop :=
  Nat.testBit ((233893532 : Nat) + (1098284453 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true
def positive : Fin 31 → Nat := ![2, 2, 4, 4, 7, 7, 9, 9, 14, 14, 21, 22, 24, 24, 27, 27, 32, 32, 37, 37, 43, 43, 44, 44, 49, 49, 50, 50, 52, 62, 62]
def bucket (c : Fin 6 → Fin 3) : Finset (Fin 31) :=
  Finset.univ.filter (fun i => fits c (pt (positive i)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all_positive : ∀ i : Fin 31, label (pt (positive i)) := by
  unfold label
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bycode : ∀ i : Fin 64, label (pt i.val) ↔ ((233893532 : Nat) + (1098284453 : Nat) * 4294967296).testBit i.val = true := by
  unfold label
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def smallCube (a b c d e f : Fin 3) : Fin 6 → Fin 3 := ![a,b,c,d,e,f]
private def bound (c : Fin 6 → Fin 3) : Prop := (bucket c).card ≤ 2 ∨
  ∃ i : Fin 64, ((233893532 : Nat) + (1098284453 : Nat) * 4294967296).testBit i.val = false ∧ fits c (pt i.val)
private theorem block000 : ∀ d e f : Fin 3, bound (smallCube 0 0 0 d e f) := by unfold bound; decide +kernel
private theorem block001 : ∀ d e f : Fin 3, bound (smallCube 0 0 1 d e f) := by unfold bound; decide +kernel
private theorem block002 : ∀ d e f : Fin 3, bound (smallCube 0 0 2 d e f) := by unfold bound; decide +kernel
private theorem block010 : ∀ d e f : Fin 3, bound (smallCube 0 1 0 d e f) := by unfold bound; decide +kernel
private theorem block011 : ∀ d e f : Fin 3, bound (smallCube 0 1 1 d e f) := by unfold bound; decide +kernel
private theorem block012 : ∀ d e f : Fin 3, bound (smallCube 0 1 2 d e f) := by unfold bound; decide +kernel
private theorem block020 : ∀ d e f : Fin 3, bound (smallCube 0 2 0 d e f) := by unfold bound; decide +kernel
private theorem block021 : ∀ d e f : Fin 3, bound (smallCube 0 2 1 d e f) := by unfold bound; decide +kernel
private theorem block022 : ∀ d e f : Fin 3, bound (smallCube 0 2 2 d e f) := by unfold bound; decide +kernel
private theorem block100 : ∀ d e f : Fin 3, bound (smallCube 1 0 0 d e f) := by unfold bound; decide +kernel
private theorem block101 : ∀ d e f : Fin 3, bound (smallCube 1 0 1 d e f) := by unfold bound; decide +kernel
private theorem block102 : ∀ d e f : Fin 3, bound (smallCube 1 0 2 d e f) := by unfold bound; decide +kernel
private theorem block110 : ∀ d e f : Fin 3, bound (smallCube 1 1 0 d e f) := by unfold bound; decide +kernel
private theorem block111 : ∀ d e f : Fin 3, bound (smallCube 1 1 1 d e f) := by unfold bound; decide +kernel
private theorem block112 : ∀ d e f : Fin 3, bound (smallCube 1 1 2 d e f) := by unfold bound; decide +kernel
private theorem block120 : ∀ d e f : Fin 3, bound (smallCube 1 2 0 d e f) := by unfold bound; decide +kernel
private theorem block121 : ∀ d e f : Fin 3, bound (smallCube 1 2 1 d e f) := by unfold bound; decide +kernel
private theorem block122 : ∀ d e f : Fin 3, bound (smallCube 1 2 2 d e f) := by unfold bound; decide +kernel
private theorem block200 : ∀ d e f : Fin 3, bound (smallCube 2 0 0 d e f) := by unfold bound; decide +kernel
private theorem block201 : ∀ d e f : Fin 3, bound (smallCube 2 0 1 d e f) := by unfold bound; decide +kernel
private theorem block202 : ∀ d e f : Fin 3, bound (smallCube 2 0 2 d e f) := by unfold bound; decide +kernel
private theorem block210 : ∀ d e f : Fin 3, bound (smallCube 2 1 0 d e f) := by unfold bound; decide +kernel
private theorem block211 : ∀ d e f : Fin 3, bound (smallCube 2 1 1 d e f) := by unfold bound; decide +kernel
private theorem block212 : ∀ d e f : Fin 3, bound (smallCube 2 1 2 d e f) := by unfold bound; decide +kernel
private theorem block220 : ∀ d e f : Fin 3, bound (smallCube 2 2 0 d e f) := by unfold bound; decide +kernel
private theorem block221 : ∀ d e f : Fin 3, bound (smallCube 2 2 1 d e f) := by unfold bound; decide +kernel
private theorem block222 : ∀ d e f : Fin 3, bound (smallCube 2 2 2 d e f) := by unfold bound; decide +kernel
private theorem allBlocks (a b c d e f : Fin 3) : bound (smallCube a b c d e f) := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact block000 d e f
  · exact block001 d e f
  · exact block002 d e f
  · exact block010 d e f
  · exact block011 d e f
  · exact block012 d e f
  · exact block020 d e f
  · exact block021 d e f
  · exact block022 d e f
  · exact block100 d e f
  · exact block101 d e f
  · exact block102 d e f
  · exact block110 d e f
  · exact block111 d e f
  · exact block112 d e f
  · exact block120 d e f
  · exact block121 d e f
  · exact block122 d e f
  · exact block200 d e f
  · exact block201 d e f
  · exact block202 d e f
  · exact block210 d e f
  · exact block211 d e f
  · exact block212 d e f
  · exact block220 d e f
  · exact block221 d e f
  · exact block222 d e f
lemma bound_or_outside : ∀ c : Fin 6 → Fin 3, (bucket c).card ≤ 2 ∨
  ∃ i : Fin 64, ((233893532 : Nat) + (1098284453 : Nat) * 4294967296).testBit i.val = false ∧ fits c (pt i.val) := by
  intro c
  have he : c = smallCube (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by funext i; fin_cases i <;> rfl
  change bound c
  rw [he]
  exact allBlocks _ _ _ _ _ _
end PEqualNP.Outside.L_lib_7064

open PEqualNP.Outside.L_lib_7064 in
theorem PEqualNP.Outside.L_lib_7064 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((233893532 : Nat) + (1098284453 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cov,hk,eq⟩ := h
  change ∀ x, label x ↔ ∃ c ∈ cov, fits c x at eq
  have local_bound (c) (hc : c ∈ cov) : (bucket c).card ≤ 2 := by
    rcases bound_or_outside c with sz | ⟨i,ho,hi⟩
    · exact sz
    · have yes := (bycode i).mp ((eq _).mpr ⟨c,hc,hi⟩)
      rw [ho] at yes
      cases yes
  have all : (Finset.univ : Finset (Fin 31)) ⊆ cov.biUnion bucket := by
    intro i _
    obtain ⟨c,hc,hf⟩ := (eq _).mp (all_positive i)
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩
  have nle := Finset.card_le_card all
  have ub := Finset.card_biUnion_le_card_mul cov bucket 2 local_bound
  simp only [Finset.card_univ, Fintype.card_fin] at nle
  omega
