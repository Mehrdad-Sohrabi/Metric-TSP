import Reservations.CloudWallLifted
import Reservations.MixedActual
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Bound the total loss on a family of regional children using a
single fixed shore containing them, for the original joint tree law. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore n} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x))

open Proposals

theorem losses_subset (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (off : Shore n → Prop) {W : Shore (n+1)}
    (sub : W ⊆ castShore P) (cover : ∀ U ∈ listAt L P, off U → castShore U ⊆ W) :
    (∑ U ∈ (listAt L P).filter off, (share P x U - prob hx ν P hp U)) ≤
      outerLoss ν (castShore P) W := by
  let S := (listAt L P).filter off
  let f := fun e => edgeMean ν e - conditionalEdge ν P e
  have part (U) (hu : U ∈ listAt L P) : U ⊆ P := by
    obtain ⟨d,rfl,rfl⟩ := available L h.1 U hu
    exact d.sub
  have dis (U) (hu : U ∈ S) (V) (hv : V ∈ S) (ne : U ≠ V) :
      Disjoint (labels P U) (labels P V) :=
    outer_apart (image_subset_image (part U (mem_filter.mp hu).1))
      (L.siblings _ h.1 _ (from_list L h.1 (mem_filter.mp hu).1).1 _
        (from_list L h.1 (mem_filter.mp hv).1).1 (cast_inj.ne ne))
  have sep : (S : Set (Shore n)).PairwiseDisjoint (fun i => lifted (labels P i)) := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp (dis i hi j hj hij)
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have subset : S.biUnion (fun i => lifted (labels P i)) ⊆ lifted (outer (castShore P) W) := by
    intro e he
    obtain ⟨i,hi,he'⟩ := mem_biUnion.mp he
    have inside := cover i (mem_filter.mp hi).1 (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,between_mono inside (mem_filter.mp he').2⟩
  have ex : Conditioned.ExteriorLabels P (lifted (outer (castShore P) W)) :=
    Conditioned.away_cut _ (outer_in_cut sub)
  rw [outerLoss,root_omit]
  calc
    _ = ∑ i ∈ S, ∑ e ∈ lifted (labels P i), f e := by
      refine sum_congr rfl fun U hu => ?_
      have mass : lpCost (indicator (labels P U)) x = share P x U :=
        L.mass_eq h.1 (from_list L h.1 (mem_filter.mp hu).1).1
      rw [prob,Conditioned.change_of_mean,mass,sub_sub_cancel]
    _ ≤ ∑ e ∈ lifted (outer (castShore P) W), f e := by
      rw [← sum_biUnion sep]
      exact sum_le_sum_of_subset_of_nonneg subset fun e he _ =>
        sub_nonneg.mpr ((conditional_shift hx ν hν P hP hp).2.1 e
          (fun hi => ex e he (mem_internalEdges.mp hi).2))

end Reservations.Exterior.Controls.Region.Stage
#print axioms Reservations.Exterior.Controls.Region.Stage.losses_subset
