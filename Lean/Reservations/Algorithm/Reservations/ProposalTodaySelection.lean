import Reservations.ProposalTodaySettlement
import Reservations.SiteBonusChoice
import Reservations.SiteBonusLedger
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The scalar coefficient family at the actual ends of removed members -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access
open Exterior.Proposals.Small.Survivor (Choice)
set_option maxHeartbeats 5500000
set_option maxRecDepth 13000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem actual_head_column {U : Piece (n+1)} (hm : U ∈ L.removals) :
    Choice (Grid.excess x U) (rateMap (L:=L) (bonusRate L rx) U) := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
  rw [rateMap_eq _ i hi,HeadPole.child_excess_eq (L.site i) (L.removal_parent i hi)]
  have ends : U = smallerEnd L i ∨ U = largerEnd L i := by
    have h : U = (L.step i).U ∨ U = (L.step i).V :=
      (mem_insert.mp hi).imp_right mem_singleton.mp
    rw [smallerEnd,largerEnd]
    split
    · exact h
    exact h.symm
  rcases ends with rfl|rfl
  · refine ⟨exactSmall L rx i, (smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm,?_⟩
    rw [bonusRate]
    split
    · rw [ite_eq_left rfl]
      split
      · exact .inr (.inr (.inl rfl))
      exact .inr (.inl rfl)
    split
    · rw [ite_eq_left rfl]
      exact .inr (.inr (.inr rfl))
    exact .inl rfl
  refine ⟨exactLarge L rx i, (largerEnd_spec L i).2.trans (exactLarge_cast L rx i).symm,?_⟩
  have hn : largerEnd L i ≠ smallerEnd L i := by
    unfold largerEnd smallerEnd
    have hne : (L.step i).U ≠ (L.step i).V := (L.avail i).adj.ne
    split
    · exact hne.symm
    exact hne
  rw [bonusRate]
  split
  · exact .inl rfl
  split
  · exact .inr (.inr (.inr rfl))
  exact .inl rfl

end Reservations.Assembly
#print axioms Reservations.Assembly.actual_head_column
