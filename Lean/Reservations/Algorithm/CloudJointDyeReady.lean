import CloudJointDyeBatch
import CloudJointDyeTime
import Reservations.CloudAchievedGroups
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Bridge and spine inputs for the physical price comparisons -/
namespace Reservations.Paper.Cable.Coloring
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1650000
set_option maxRecDepth 11200

section
attribute [local irreducible] encPair encList encRat encBits encNat encUnary entries sites

theorem divide_poly (b : Bool) : ComputableInPolyTime (divide b)
    OldRows.layoutCode OldRows.layoutCode := by
  have first := fst OldRows.firstCode OldRows.chosenCode
  have rest := snd OldRows.firstCode OldRows.chosenCode
  exact first.prod (((sites_poly b).comp entries_poly).prod rest.snd')

end

noncomputable section
open Classical TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly.Discount.Cutoff
open Manuscript.Sparse Manuscript.Sparse.Triangle Manuscript.Sparse.Shore
open OldRows
variable {n : ℕ} {c x' : Vec (n+1)} {d : Bands c x'} {hx : x' ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {S : Finset (Fin L.m)}
  {r : OldRows.Layout} {pay : Fin L.m → ℝ}

theorem regular_quote (full : ∀ R, (L.localPlan R).Full)
    (P : Reservations.Manuscript.Sparse.Prices W pay) :
    Quoted W pay (regularSites L pay) :=
  quote_distant P _ (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2) full

theorem spine_selection (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full)
    (P : Reservations.Manuscript.Sparse.Prices W pay)
    (ok : Recorded W code ((regularSites L pay).filter (Stayed L)) r) :
    ∃ b, ∃ A : Finset (Fin L.m), Quoted W pay A ∧ PathCuts L T A ∧
      (∀ i ∈ A, Stayed L i) ∧ Recorded W code A (divide b r) ∧
      Batch.Network.priceCap W (∑ i ∈ A, pay i) ≤ spineCost W pay := by
  let H := regular_quote full P
  have reg {i} (hi : i ∈ (regularSites L pay).filter (Stayed L)) := (mem_filter.mp hi).1
  obtain ⟨all,b,half⟩ := divided hc hT full P ok
    (fun _ hi => (mem_filter.mp (reg hi)).1) (fun _ hi => H.regular _ (reg hi))
  obtain ⟨sub,cuts,valid⟩ := all b
  refine ⟨b,_,H.sub (fun _ hi => reg (sub hi)),cuts,
    fun _ hi => (mem_filter.mp (sub hi)).2,valid,?_⟩
  unfold spineCost Batch.Network.priceCap
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith only [half]) (by norm_num)) _

end
end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.divide_poly
#print axioms Reservations.Paper.Cable.Coloring.spine_selection
