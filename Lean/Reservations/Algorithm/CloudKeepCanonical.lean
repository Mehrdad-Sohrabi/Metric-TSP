import CloudKeepEditList
import Reservations.PathSelectedEdits
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The schedule pivots are exactly the least-city choices -/
noncomputable section
namespace Reservations.Paper.Basis.Sections
open TSPGap Finset Bands Region.Schedule RecursiveTSP.Price RecursiveTSP.Pricing
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B}

theorem canonical (A : RegionalDirections B P.tree) (G : Edges n) :
    Canonical A G := by
  intro U hu V hv same
  obtain ⟨D,_,rfl⟩ := mem_image.mp hu
  exact A.pivot_least G D hv (same.symm.trans (A.pivot_info G D).2)

end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.canonical
