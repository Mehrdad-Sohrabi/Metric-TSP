import Reservations.SiteConnectorClass
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Comparing the two exterior masses with the two incidence budgets

For either end, edges to the exterior of its original parent are
forbidden by the inactive connector test. Summing both estimates
pays the two omitted contributions using b and the mate difference.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 3100000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (L : Schedules d hx) (i : Fin L.m)

theorem exterior_forbidden (hx : x ∈ subtourLP n) (R : d.Region)
    {U V : Piece n} (hu : U ⊆ R.P) (hv : V ⊆ R.P) :
    R.outer U ≤ ∑ e ∈ cutEdges U \ betweenEdges U V, x e := by
  have hd : Disjoint U R.Pᶜ := disjoint_left.mpr fun _ h h' => mem_compl.mp h' (hu h)
  rw [Region.outer,← sum_betweenEdges x hd]
  refine mass_sub hx ?_
  intro e he
  refine mem_sdiff.mpr ⟨between_sub_cut hd he,?_⟩
  obtain ⟨u,hu',v,hv',rfl⟩ := (mem_filter.mp he).2
  intro hc
  rcases mem_betweenEdges_pair.mp hc with ⟨_,h⟩|⟨h,_⟩
  · exact mem_compl.mp hv' (hv h)
  exact mem_compl.mp hv' (hu h)

theorem principal_inside : L.C i ⊆ (L.site i).P := by
  intro v hv
  obtain ⟨A,hA,hv⟩ := mem_biUnion.mp hv
  exact ((L.site i).mem_children.mp ((L.avail i).sub (L.C_live hA))).2 hv

theorem exterior_bounds :
    (L.site i).outer (L.U i) ≤ (L.trial i).b ∧ (L.site i).outer (L.V i) ≤ L.outsideW i := by
  have hu : L.U i ⊆ (L.site i).P :=
    ((L.site i).mem_children.mp (L.removal_parent i (mem_insert_self _ _))).2
  have hv : L.V i ⊆ (L.site i).P :=
    ((L.site i).mem_children.mp (L.removal_parent i (mem_insert_of_mem (mem_singleton_self _)))).2
  exact ⟨(exterior_forbidden hx _ hu (union_subset hv (L.principal_inside i))).trans_eq
    ((L.forbidden_off_eq i).trans (L.trial_eq i).2.symm),exterior_forbidden hx _ hv (union_subset hu (L.principal_inside i))⟩

end Reservations.Bands.Schedules

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 3100000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (i : Fin L.m)

theorem exterior_pair :
    1.26*(gamma:ℝ)*((L.site i).outer (L.U i) + (L.site i).outer (L.V i)) ≤
      2.52*(gamma:ℝ)*(L.trial i).b + 1.26*(gamma:ℝ)*mateDifference x (L.step i) := by
  obtain ⟨h₁,h₂⟩ := L.exterior_bounds i
  rw [outsideW_eq] at h₂
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (Rat.cast_nonneg.mpr (by decide +kernel : 0 ≤ gamma) : 0 ≤ (gamma:ℝ))]

end Reservations.Assembly
#print axioms Reservations.Assembly.exterior_pair
