import Reservations.ProposalTodayEndpoint
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Choosing the table at sites with an unassigned end

An unassigned member can use the ordinary coefficient. When the
mate is kept the additional direction also allows the ordinary table
at its assigned partner. This removes the leakage at those members.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount HeadSite.Access
open Exterior.Proposals.Small.Survivor (Choice Simple)
set_option maxHeartbeats 2800000
set_option maxRecDepth 7800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def useOrdinary (i : Fin L.m) (U : Piece (n+1)) :=
  lowOpen L i ∧ (unassigned L i U ∨ keepMate L i)

def siteColumn (i : Fin L.m) (U : Piece (n+1)) : ℚ :=
  if U = smallerEnd L i then exactSmall L rx i else exactLarge L rx i

def revisedRate (i : Fin L.m) (U : Piece (n+1)) : ℝ :=
  if useOrdinary L i U then Sites.Low.coeff (siteColumn L rx i U) else bonusRate L rx i U

theorem site_column_eq {i : Fin L.m} {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    cutSum x U - 2 = (siteColumn L rx i U:ℝ) := by
  rw [siteColumn]
  split
  next h => rw [h, (smallerEnd_spec L i).2,exactSmall_cast]
  next h =>
    have h' : U = largerEnd L i := by
      have hp : U = (L.step i).U ∨ U = (L.step i).V :=
        (mem_insert.mp hu).imp_right mem_singleton.mp
      unfold largerEnd
      unfold smallerEnd at h
      split <;> split at h <;> tauto
    rw [h',(largerEnd_spec L i).2,exactLarge_cast]

theorem revised_range (i : Fin L.m) (U : Piece (n+1)) :
    revisedRate L rx i U ∈ Set.Icc (0:ℝ) 1 := by
  rw [revisedRate]
  split
  · have h₀ : 0 ≤ siteColumn L rx i U := by
      apply (Rat.cast_le (K:=ℝ)).mp
      rw [Rat.cast_zero,siteColumn]
      split
      · rw [exactSmall_cast];exact high_small_nn L i
      rw [exactLarge_cast];exact high_large_nn L i
    obtain ⟨h₁,h₂,_⟩ := Sites.Low.bonus_bounds h₀
    exact ⟨Rat.cast_nonneg.mpr h₁, by rw [← Rat.cast_one]; exact Rat.cast_le.mpr h₂⟩
  exact bonusRate_range L rx i U

theorem revised_column {U : Piece (n+1)} (hm : U ∈ L.removals) :
    Choice (Grid.excess x U) (rateMap (L:=L) (revisedRate L rx) U) := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
  rw [rateMap_eq _ i hi,revisedRate]
  split
  · exact ⟨siteColumn L rx i U,(HeadPole.child_excess_eq (L.site i) (L.removal_parent i hi)).trans
      (site_column_eq L rx hi),.inr (.inl rfl)⟩
  rw [← rateMap_eq (L:=L) (bonusRate L rx) i hi]
  exact actual_head_column L rx (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)

theorem revised_simple {i : Fin L.m} {U : Piece (n+1)}
    (hu : U ∈ (L.step i).ends) (ho : useOrdinary L i U) (b : ℝ) :
    Simple (Grid.excess x U) (rateMap (L:=L) (revisedRate L rx) U) b := by
  rw [rateMap_eq _ i hu,revisedRate,ite_eq_left ho]
  exact ⟨siteColumn L rx i U,(HeadPole.child_excess_eq (L.site i) (L.removal_parent i hu)).trans
    (site_column_eq L rx hu),.inr (.inl rfl)⟩

theorem revised_ordinary {i : Fin L.m} {U : Piece (n+1)}
    (hu : U ∈ (L.step i).ends) (ho : useOrdinary L i U)
    {j : ℚ} (hj : cutSum x U - 2 = (j:ℝ)) :
    revisedRate L rx i U = (Sites.Low.coeff j:ℝ) := by
  have eq : siteColumn L rx i U = j :=
    Rat.cast_injective (α:=ℝ) ((site_column_eq L rx hu).symm.trans hj)
  rw [revisedRate,ite_eq_left ho,eq]

theorem revised_other {i : Fin L.m} (h : ¬lowOpen L i) (U : Piece (n+1)) :
    revisedRate L rx i U = bonusRate L rx i U :=
  ite_eq_right (fun t => h t.1)

end Reservations.Assembly
#print axioms Reservations.Assembly.revised_column
