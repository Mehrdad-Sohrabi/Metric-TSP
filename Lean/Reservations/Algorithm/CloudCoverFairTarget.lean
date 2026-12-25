import CloudCoverFairAllocation
import CloudCoverFairOriented
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The actual allocation attains the first-comparison threshold
on the finite sample after the scalar owner-price enhancement.
The threshold uses the manuscript's selective second comparison. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 13500

variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] [Fintype Ω] {M : D.SelectiveScan Ω}

def secondPrice (M : D.SelectiveScan Ω) (u : I → ℝ) (r t m : J → ℝ) :=
  (∑ i, u i * (7/12)) + ∑ j, M.second j (m j) (r j) (t j)

def firstThreshold (M : D.SelectiveScan Ω) (u : I → ℝ) (r t m : J → ℝ) :=
  (1+T+V)*Cover.pHat*D.evaluation u r t m (fun _ => 1) -
    T*secondPrice M u r t m - V*D.third u r t m

theorem panel_target (hh : D.Distinct) (g : D.Regular) (a : M.Allocation)
    (hl : ShiftBound D a.shifts adjustmentLimit) (u : I → ℝ) (r t m : J → ℝ)
    (hu : D.UnmarkedSupport u) (hs : D.Single u) (hm : ∀ j, 0 ≤ m j) :
    ∃ Q : Plan J A, D.Donors Q u ∧ ErrorBound D Q errorLimit ∧
      firstThreshold M u r t m ≤
        (∑ i, u i * ordinaryPrice (u i)) + ∑ j, D.donorPrice Q j (m j) (r j) (t j) := by
  let w := coefficients r t
  let P := D.invoice u (revise a.Z w a.shifts)
  obtain ⟨hf,hx,h₄,h₅⟩ := a.cuts w
  have hP : D.Donors P u := D.invoice_donors hh hu hs hf hx h₄ h₅
  have h₀ : ∀ j, ∃ (p : D.Profile j) (e k : ℝ), M.Seed P j p e k (r j) (t j) := by
    intro j
    exact ⟨a.Z j,_,_,(a.means j).seed w g hh u (M.allowances hh g a.gains j)⟩
  choose p e k hseed using h₀
  let target := fun j => M.level j (p j).rates (e j) (m j) (r j) (t j)
  have eq (j) : target j = M.level j (p j).rates (e j) (m j) (r j) (t j) := rfl
  let Q := D.enhance P (D.augment P target)
  have hQ : D.Donors Q u := D.enhance_ok hh hu hP
    (fun j b => ((hseed j).adjust (m j) (eq j) b).1)
  refine ⟨Q,hQ,hl.enhanced hh a.Z w u _,?_⟩
  have prices (j) := M.paid_owner (p j).calibrated (p j).checked (hseed j).allowance
    (hm j) ((hseed j).lifted hh (m j) (eq j))
  have ordinary := sum_le_sum (s := univ) (fun i _ => ordinary_budget (u i))
  have owners := sum_le_sum (s := univ) (fun j _ => prices j)
  simp only [sum_sub_distrib,← mul_sum] at ordinary owners
  unfold firstThreshold secondPrice evaluation third Q
  simp only [mul_one]
  linarith only [ordinary,owners]

theorem screen (M : D.SelectiveScan Ω) (u : I → ℝ) (r t m : J → ℝ) (y : ℝ)
    (h : firstThreshold M u r t m ≤ y)
    (s : secondPrice M u r t m ≤ y) (v : D.third u r t m ≤ y) :
    Cover.pHat*D.evaluation u r t m (fun _ => 1) ≤ y := by
  unfold firstThreshold T V at h
  linarith only [h,s,v]

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.panel_target
