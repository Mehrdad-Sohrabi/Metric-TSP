import CloudJointInstructions
import Reservations.ProposalPlan
import Reservations.PathTour
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A ranked cut test can be priced by the machine that restores exactly
the missed reservations.  The replacement label need not be added if a
join edge in the allowed set already witnesses the separating cut. -/
namespace Reservations.Exterior.Code
open TSPGap RecursiveTSP.Pricing Finset Paper.Cable Paths
noncomputable section
variable {n : ℕ} {ι : Type} {F : Edges n} {D : Finset ι} {p : ι → Label n}
  {B : ι → Finset (Label n)} {U : ι → Finset (Fin n)} {rank : ι → ℕ}

def allowed (U : ι → Finset (Fin n)) (B : ι → Finset (Label n)) (i : ι) :=
  cutEdges (U i) \ B i

theorem ranked_restore (h : RankedTests F D p B U rank) (J : Finset (Label n)) :
    (RecursiveTSP.Pricing.support (F + J.val + copies (missed D (allowed U B) J) p)).Connected := by
  refine connected_of_closed h.1 fun A ha => ?_
  obtain ⟨hF,hm⟩ := closed_add.mp ha
  obtain ⟨hf,hj⟩ := closed_add.mp hF
  rw [closed_copies] at hm
  refine closed_add.mpr ⟨hf,closed_copies.mpr ?_⟩
  intro i hi hiA
  have ne : (D.filter fun j => p j ∈ cutEdges A).Nonempty := ⟨i,mem_filter.mpr ⟨hi,hiA⟩⟩
  obtain ⟨j,hj',lo⟩ := exists_min_image _ rank ne
  obtain ⟨hD,hA⟩ := mem_filter.mp hj'
  refine hm j (mem_filter.mpr ⟨hD,disjoint_left.mpr ?_⟩) hA
  intro e he he'
  obtain ⟨hc,hb⟩ := mem_sdiff.mp he'
  exact hj e (mem_val.mpr he) (h.2.2 j hD A hA hf
    (fun k hk lt hK => (not_lt.mpr (lo k (mem_filter.mpr ⟨hk,hK⟩))) lt) e hc hb)

theorem allowed_charge {x : Vec n} (hx : x ∈ subtourLP n) (i : ι) :
    ∑ e ∈ cutEdges (U i) \ allowed U B i, x e ≤ ∑ e ∈ B i, x e := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hx.1 e)
  intro e he
  obtain ⟨hc,hn⟩ := mem_sdiff.mp he
  exact Classical.byContradiction fun hb => hn (mem_sdiff.mpr ⟨hc,hb⟩)
end
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.ranked_restore
