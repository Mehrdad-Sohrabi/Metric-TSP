import Reservations.PaperCatBoth
import Reservations.PaperAllocation

/-!
# Remaining single-representation estimates for the selective comparison

With the test families and panel data supplied, only the estimates outside
`KnownGain` and `LossCase` remain to be checked. In particular no double
or unrepresented gain estimates enter the remaining hypotheses.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1600000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

/-- Type 2 uses the basic gain, with no type-1 additions. -/
def extra (D : System I J A) (N : J → Totals) (j : J) : ℝ :=
  if D.pairedChild j then 0 else (N j).e

def KnownGain {j : J} (q : D.SinglePair j) (e : ℝ) : Prop :=
  M.GainCase q e ∨ (D.ht q.i ≤ D.height (D.mark q.k) ∧ D.LowCountP q e)

structure SingleRemainder (Z : D.Family) (N : J → Totals) : Prop where
  collapse : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    ¬LossCase q (N j).τ →
    M.loss j ≤ 1/16 - (N j).τ/(4*16384*(Signed.T:ℝ))
  saving : ∀ j (q : D.SinglePair j), Z j = .single q →
    ¬M.KnownGain q (extra D N j) → ∀ b,
    33/256 + extra D N j/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b

def drawGain (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {Z : D.Family} {N : J → Totals} (R : M.SingleRemainder Z N) :
    D.DrawGainP Z M.w M.tests := by
  have single (j : J) (q : D.SinglePair j) (hz : Z j = .single q) (b : Bool) :
      33/256 + extra D N j/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b := by
    by_cases h : M.KnownGain q (extra D N j)
    · rcases h with h|⟨hl,h⟩
      · exact M.gain_case hh g S q h b
      exact M.all_low hh g S q hl h b
    exact R.saving j q hz h b
  refine ⟨N,?_,?_,?_⟩
  · intro j q hz hc
    by_cases h : LossCase q (N j).τ
    · exact M.loss_case hh g S q h
    rw [(Profile.single q).calibrated.reserve,ite_eq_right q.single]
    exact R.collapse j q hz hc h
  · intro j q b hz hc
    have h := single j q hz b
    rw [extra,ite_eq_right hc] at h
    rw [D.rates_g_single q]
    exact h
  · intro j p b hz h200
    cases p with
    | empty no => simp [Profile.code,number] at h200
    | single q =>
      have hc : D.pairedChild j := by
        by_contra h
        simp [Profile.code,h,number] at h200
      have h := single j q hz b
      rw [extra,ite_eq_left hc,zero_div,add_zero] at h
      rw [D.rates_g_single q]
      exact h
    | double p =>
      rw [D.rates_g_double p]
      exact M.double_gain hh g S p b

structure Panels (Z : D.Family) (N : J → Totals) where
  shifts : J → Shift J A
  means : ∀ j, let one := number (Z j).code = 100
               PanelLimits (Z j) (shifts j)
                 (if one then (5/6)*(N j).τ/16384 else 0)
                 (if one then (5/6)*((N j).τ+(N j).ρ-443)/16384 else 0)
  cuts : ∀ w : J → Bool → ℝ, let f := revise Z w shifts
    D.Size f ∧ D.FourMixed f ∧ D.FourSlots f ∧ D.FiveSlots f

def allocation (hh : D.Distinct) (g : D.Regular) (S : M.Shapes) {Z : D.Family}
    {N : J → Totals} (P : Panels Z N) (R : M.SingleRemainder Z N) :
    M.Allocation :=
  ⟨Z,P.shifts,M.drawGain hh g S R,P.means,P.cuts⟩

end Reservations.Selection.System.SelectiveScan

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Selection.System
open scoped Classical
set_option maxHeartbeats 1100000
variable {n : ℕ} {I K E Ω : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx) [Fintype Ω]

theorem signed_of_selective_cases (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) (M : o.system.SelectiveScan Ω) (S : M.Shapes)
    {Z : o.system.Family} {N : _ → Totals} (P : SelectiveScan.Panels Z N)
    (R : M.SingleRemainder Z N) : A.SignedOK f :=
  A.signed_of_selective_allocation o span cut del M
    (M.allocation (A.system_distinct o del cut) (A.regular o span cut) S P R)

end Reservations.Cover.CycleTree.Physical
