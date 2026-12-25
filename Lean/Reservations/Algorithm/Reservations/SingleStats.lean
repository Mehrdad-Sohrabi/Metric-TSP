import Reservations.SingleShift

/-!
# Cancellation of both single-panel reimbursements

The interpolated B and C costs have opposite rho terms. The net change
in the C difference is independent of both source parameters.
-/
noncomputable section
namespace Reservations.Selection.System.SingleSources
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1400000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j : J} {p : D.Profile j}
  (a : SingleSources p) (reg : D.Regular) (hh : D.Distinct)
include reg hh

theorem B_neg (b : Bool) :
    D.statistic j a.shift b false false =
      (5/6)*(2112+a.numbers.τ+a.numbers.α-a.numbers.ρ)/16384 := by
  simp only [statistic,shift]
  rw [D.stage_mul,D.stage_sub,a.raised reg hh,a.B_mean]
  simp only [Totals.takeB,Totals.refill,Bool.false_eq_true,ite_false]
  ring

theorem B_pos (b : Bool) :
    D.statistic j a.shift b false true = -(5/6)*a.numbers.α/16384 := by
  simp only [statistic,shift]
  have hm : D.stageMean j b false true (a.rebateC b false) = a.numbers.takeC :=
    a.C_mean b false
  rw [D.stage_mul,D.stage_sub,D.stage_mul,hm,p.type1_freq reg hh a.layout _ _ _ 55 (by decide)]
  unfold Totals.takeC
  ring

theorem C_neg (b : Bool) :
    D.statistic j a.shift b true false =
      (5/6)*(2560+a.numbers.τ+a.numbers.ρ)/16384 := by
  simp only [statistic,shift]
  have hm : D.stageMean j b true false (a.rebateC b true) = a.numbers.takeC :=
    a.C_mean b true
  rw [D.stage_mul,D.stage_add,D.stage_sub,D.stage_sub,a.raised reg hh,a.B_mean,hm,
    p.type1_freq reg hh a.layout _ _ _ 55 (by decide)]
  simp only [Totals.takeB,Totals.takeC,Totals.refill,ite_true]
  ring

theorem C_pos (b : Bool) :
    D.statistic j a.shift b true true = -(5/6)*448/16384 := by
  simp only [statistic,shift]
  rw [D.stage_mul,p.type1_freq reg hh a.layout _ _ _ 55 (by decide)]
  ring

theorem totals (b : Bool) :
    D.totalShift j a.shift b = 2*(5/6)*(2112+a.numbers.τ)/16384 := by
  rw [totalShift,a.B_neg reg hh,a.B_pos reg hh,a.C_neg reg hh,a.C_pos reg hh]
  ring

theorem difference (b : Bool) :
    D.creditShift j a.shift b = (5/6)*(3008+a.numbers.τ+a.numbers.ρ)/16384 := by
  rw [creditShift,a.C_neg reg hh,a.C_pos reg hh]
  ring

theorem limits :
    Limits p a.shift ((5/6)*a.numbers.τ/16384)
      ((5/6)*(a.numbers.τ+a.numbers.ρ-443)/16384) := by
  have hq : (p.rates.charge:ℝ) = (5/6)*2112/16384 := by
    norm_num [Profile.rates,Rates.ofLayout,Rates.charge,Rates.data,a.layout,Signed.E,Signed.N]
  have he : (p.rates.extra:ℝ) = (5/6)*1339/16384 := by
    norm_num [Profile.rates,Rates.ofLayout,Rates.data,a.layout,Signed.E,Signed.N]
  have hd : (p.rates.debit:ℝ) = (5/6)*400/16384 := by
    norm_num [Profile.rates,Rates.ofLayout,Rates.data,a.layout,Signed.E,Signed.N]
  constructor
  · exact D.type_one_allowance a.numbers.tau.1 a.numbers.combine a.loss a.gain
  · intro b
    rw [a.C_neg reg hh,a.layout]
    norm_num [holdback,Signed.E]
    linarith only [a.numbers.tau,a.numbers.rho]
  · rw [a.totals reg hh,a.totals reg hh,hq]
    exact le_of_eq (by ring)
  · intro b
    rw [a.difference reg hh,hq,he]
    exact le_of_eq (by ring)
  · intro b
    rw [a.difference reg hh,hq,he,hd]
    linarith only [a.numbers.tau,a.numbers.rho]

end Reservations.Selection.System.SingleSources
#print axioms Reservations.Selection.System.SingleSources.limits
