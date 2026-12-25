import Reservations.ProposalTodayFormula
import Reservations.ProposalTodaySettlement
import Reservations.ProposalReduction
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Applying the independent pricing calculation to the original §8 formulas -/
noncomputable section
namespace Reservations.Review.Initial.Access
open Exterior.Proposals Laminar.HeadSite.Access
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

theorem row_equiv (e : ℝ) : RowFailure e ↔ Small.Survivor.rowFailure e := Iff.rfl

theorem chart_equiv (e b : ℝ) :
    ChartFailure e b ↔ Small.Survivor.chartFailure e b := Iff.rfl

theorem payment_equiv (e u T l t : ℝ) :
    Small.guaranteed e u T l t = Small.Survivor.guaranteed e u T l t := rfl

theorem no_surviving_failure (e : ℝ) : ¬ RowFailure e :=
  Small.Survivor.no_row e

theorem no_surviving_chart {e : ℝ} (he : e < 0.093) : ¬ ChartFailure e (benchmark e) :=
  fun h => no_surviving_failure e (surviving_failure he h)

theorem no_ordinary_chart (j : ℚ) : ¬ ChartFailure j (Sites.Low.coeff j) := by
  rintro ⟨u,T,t,l,hn,he,hu,hi,hT,hl,_,_,_,_,first,_⟩
  exact lt_irrefl _ (Small.Survivor.ordinary_clear (j:=j) (u:=u) (T:=T)
    ⟨hn,he,hu,hi,hT,hl,first⟩)

theorem assigned_chart_example : ChartFailure 0.20 (Sites.Low.assignedCoeff 0.20) :=
  Small.Survivor.assigned_obstruction

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.no_surviving_failure
#print axioms Reservations.Review.Initial.Access.no_surviving_chart
#print axioms Reservations.Review.Initial.Access.no_ordinary_chart
#print axioms Reservations.Review.Initial.Access.assigned_chart_example
