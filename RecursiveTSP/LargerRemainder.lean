import RecursiveTSP.LargerWitness
import RecursiveTSP.OddShore

/-! The two main interfaces are disjoint and leave little residual LP mass. -/
noncomputable section
namespace RecursiveTSP.Classification
open Finset TSPGap Price Retention

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {S D Q K : Shore n}

theorem larger_remainder (hx : x ∈ subtourLP n) (hs : Small x r S)
    (hq : Small x r Q) (hd : SplitWitness r S D) (he : Same D S Q)
    (hD : cutSum x D ≤ 2.017) (ha : AvoidsRootEdge r K) (hk : cutSum x K ≤ 2.017)
    (hw : SplitWitness r S (Q ∩ K)) :
    (∑ e ∈ cutEdges S \ (interface D S ∪ interface (Q ∩ K) S), x e) ≤ 0.017+1.5*0.00025 := by
  have hsep : Disjoint (D \ S) ((Q ∩ K) \ S) := by
    refine disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp hi).2 ?_
    have h : i ∈ D ∩ Q := mem_inter.mpr
      ⟨(mem_sdiff.mp hi).1,(mem_inter.mp (mem_sdiff.mp hi').1).1⟩
    exact (mem_inter.mp ((show D ∩ S = D ∩ Q from he).symm.subset h)).2
  refine remainder_mass hs.mass (interface_subset _ _) (interface_subset _ _)
    (disjoint_interfaces hsep) ?_
  linarith only [hd.interface_mass hx,hD,larger_mass hx hq ha hk hw]

end RecursiveTSP.Classification
