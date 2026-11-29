import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62930_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def circ : Circuit := ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩
theorem mono : Monotone2 circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circ := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel
theorem rep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790117 (5 * i.val + j.val)) circ := by decide +kernel
end PEqualNP.Outside.L_meta_62930_aux

open PEqualNP.Outside.L_meta_62930_aux in
theorem PEqualNP.Outside.L_meta_62930 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790117 (5 * i.val + j.val)) C) := by
  exact ⟨circ, mono, back, by decide, rep⟩
