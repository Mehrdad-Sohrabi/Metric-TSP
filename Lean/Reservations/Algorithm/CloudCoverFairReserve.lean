import CloudCoverFairFloor
import CloudCoverFairOriented
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The deterministic first comparison carries both rounding
allowances. The second need only attain its conservative envelope. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 11300

variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype Ω] {S : D.SelectiveScan Ω} (a : S.Allocation)

variable [Fintype I]

def reserve (u : I → ℝ) (r t m : J → ℝ) :=
  buffer*((∑ i, |u i|) + ∑ j, (|m j|+|r j|+|t j|))

def goalPrice (u : I → ℝ) (r t m : J → ℝ) :=
  (1+T+V)*Cover.pHat*D.evaluation u r t m (fun _ => 1) + reserve u r t m -
    T*floorPrice a u r t m - V*D.third u r t m

theorem floor_target (hh : D.Distinct) (g : D.Regular)
    (hl : ShiftBound D a.shifts adjustmentLimit) (u : I → ℝ) (r t m : J → ℝ)
    (hu : D.UnmarkedSupport u) (hs : D.Single u) (hm : ∀ j, 0 ≤ m j) :
    ∃ Q : Plan J A, D.Donors Q u ∧ ErrorBound D Q errorLimit ∧
      goalPrice a u r t m ≤
        (∑ i, u i * ordinaryPrice (u i)) + ∑ j, D.donorPrice Q j (m j) (r j) (t j) := by
  let w := coefficients r t
  let P := D.invoice u (revise a.Z w a.shifts)
  obtain ⟨hf,hx,h₄,h₅⟩ := a.cuts w
  have hP : D.Donors P u := D.invoice_donors hh hu hs hf hx h₄ h₅
  have hseed (j) : S.Seed P j (a.Z j) (extraE a j) (extraK a j) (r j) (t j) :=
    (a.means j).seed w g hh u (allowance a hh g j)
  let target := fun j => raiseBy a j (m j) (r j) (t j)
  have eq (j) : target j = raiseBy a j (m j) (r j) (t j) := rfl
  let Q := D.enhance P (D.augment P target)
  have hQ : D.Donors Q u := D.enhance_ok hh hu hP
    (fun j b => (adjust_floor a hh g (hseed j) (m j) (eq j) b).1)
  refine ⟨Q,hQ,hl.enhanced hh a.Z w u _,?_⟩
  have prices (j) := pay_owner a (hm j) (lifted_floor a hh g (hseed j) (m j) (eq j))
  have ordinary := sum_le_sum (s := univ) (fun i _ => ordinary_reserve (u i))
  have owners := sum_le_sum (s := univ) (fun j _ => prices j)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at ordinary owners
  unfold goalPrice floorPrice evaluation third Q reserve
  simp only [mul_one,sum_add_distrib]
  linarith only [ordinary,owners]

theorem floor_screen (u : I → ℝ) (r t m : J → ℝ) (y : ℝ)
    (h : goalPrice a u r t m ≤ y)
    (s : floorPrice a u r t m ≤ y + reserve u r t m)
    (v : D.third u r t m ≤ y + reserve u r t m) :
    Cover.pHat*D.evaluation u r t m (fun _ => 1) ≤ y := by
  have hp : 0 ≤ reserve u r t m := by unfold reserve buffer; positivity
  unfold goalPrice T V at h
  linarith only [h,s,v,hp]

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.floor_target
#print axioms Reservations.Paper.Fair.floor_screen
