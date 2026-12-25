import CloudKeepScan
import CloudKeepMeasures
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Lists carrying the selected regional search edges -/
namespace Reservations.Paper.Basis.ScanPrice
open Finset TSPGap RecursiveTSP RecursiveTSP.Price
open Bands Region.Schedule SmallCut

abbrev Row := (Flex.Measure.Arc × Flex.Index) × (Bool × Bool) × ℚ

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}

structure RowFor (P : PriceRun S B) (e : Label q.final.card) (r : Row) : Prop where
  ends : ∃ i j : Fin q.final.card, e = s(i,j) ∧
    members n r.1.1.1 = q.U i ∧ members n r.1.1.2 = q.U j
  label : ∃ a b : Fin n, r.1.2 = (a.val,b.val) ∧ P.labels e = s(a,b)
  heavy : r.2.1.1 = true ↔ e ∈ q.heavyEdges
  bridge : r.2.1.2 = true ↔ e ∈ q.largeBridges
  price : (r.2.2 : ℝ) = S.book.rate B.prescribed paperStop e

def Describes (P : PriceRun S B) (rows : List Row) : Prop :=
  ∃ (I : List (Label q.final.card)) (f : Label q.final.card → Row),
    I.Nodup ∧ I.toFinset = P.tree ∧ rows = I.map f ∧ ∀ e ∈ P.tree, RowFor P e (f e)

end
end Reservations.Paper.Basis.ScanPrice
