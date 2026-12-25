import CloudFlexBPriority
import Reservations.PathCountLedger
import Reservations.PathRestrict

/-! # Regional optimal covering trees, with no block enumeration -/

noncomputable section
namespace Reservations.Paper.Basis
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Paths.Graphic Bands Region.Schedule
set_option maxHeartbeats 1900000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    (q : R.Schedule R.children) {T : Labels q.final.card}

def internal := q.heavyEdges.filter fun e => ∀ i ∈ e, q.U i ∈ q.ordinary
def Fits (T : Labels q.final.card) := Priority T q.F q.heavyEdges (internal q) q.cap
def Optimal (A : q.BlockTrees) : Prop := A.Priority ∧ ∀ B : q.BlockTrees,
    (∀ J ∈ q.blocks.blocks, B.locked J = A.locked J) → B.Optimizes A

theorem internal_eq (J) : internal q ∩ q.blockEdges J = q.insideLinks J := by
  ext e
  simp only [internal,insideLinks,heavyPool,mem_filter,mem_inter]
  tauto

theorem portion (h : Fits q T) (J) (hj : J ∈ q.blocks.blocks) :
    Priority (q.portion T J) (q.blockEdges J) (q.heavyPool J) (q.insideLinks J) q.cap := by
  have sp : spans T (q.blockEdges J) := (q.portion_forest h.tree hj).reach
  rw [← internal_eq]
  exact h.restrict q.F_sub (filter_subset _ _) (filter_subset _ _) (q.block_sub J) sp

theorem blocks (hx : x ∈ subtourLP n) (h : Fits q T) :
    ∃ A : q.BlockTrees, A.all = T ∧ Optimal q A := by
  let H := fun J => q.portion T J ∩ q.heavyPool J
  have basis (J) (hj : J ∈ q.blocks.blocks) : Forest (H J) (q.heavyPool J) :=
    (portion q h J hj).tree.restrict (portion q h J hj).heavy
  have best (J) (hj : J ∈ q.blocks.blocks) : Covers (q.portion T J) (q.blockEdges J) (H J) q.cap :=
    (portion q h J hj).covers ((q.block_sub J).trans q.F_sub) inter_subset_right
      (fun e _ => q.cap_nn hx e)
  let A : q.BlockTrees := ⟨H,q.portion T,basis,best⟩
  have locked (J) : A.locked J = q.portion T J ∩ q.insideLinks J := by
    change (q.portion T J ∩ q.heavyPool J) ∩ q.insideLinks J = _
    rw [inter_assoc,inter_eq_right.mpr (show q.insideLinks J ⊆ q.heavyPool J from filter_subset _ _)]
  refine ⟨A,q.portion_all h.tree.sub,?_,?_⟩
  · intro J hj
    refine ⟨basis J hj,?_⟩
    change (edgeGraph (A.locked J)).Reachable = _
    rw [locked J]
    exact (portion q h J hj).initial
  intro B same
  constructor
  · intro J hj
    rw [same J hj]
    exact inter_subset_left
  intro J hj Y hY keep
  rw [same J hj,locked J] at keep
  exact (portion q h J hj).best ((q.block_sub J).trans q.F_sub)
    inter_subset_right (filter_subset _ _) (fun e _ => q.cap_nn hx e) hY keep

end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.blocks

