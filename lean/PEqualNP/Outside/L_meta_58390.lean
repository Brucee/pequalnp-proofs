import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58390

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates := [
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.or, [4, 11]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.or, [8, 17]⟩,
    ⟨GateOp.or, [16, 18]⟩
    ],
    output := 19 }

lemma fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma eval_ok : ∀ i j : Fin 6, witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114596 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58390

theorem PEqualNP.Outside.L_meta_58390 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114596 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58390.witness, PEqualNP.Outside.L_meta_58390.fanInTwo, by decide, PEqualNP.Outside.L_meta_58390.eval_ok⟩
