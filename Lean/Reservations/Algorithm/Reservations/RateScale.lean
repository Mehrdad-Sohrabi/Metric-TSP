import Reservations.RateCard

/-!
# Matching each real mask comparison to its panel layout
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1300000

namespace Rates

theorem real_T : (Signed.T : ℝ) = T := by norm_num [Signed.T,T]
theorem real_V : (Signed.V : ℝ) = V := by norm_num [Signed.V,V]
theorem real_q : (Signed.q : ℝ) = q := by norm_num [Signed.q,q]
theorem real_sig : (Signed.σ : ℝ) = sig := by norm_num [Signed.σ,sig]
theorem real_eta : (Signed.η : ℝ) = eta := by
  have he : Signed.η = 138214262451171875/1873099570460181204 := by decide +kernel
  rw [he]
  norm_num [eta]
theorem real_lowQ : (Signed.L Signed.q : ℝ) = lowQ := by
  simp only [Signed.L,Signed.u,ite_true,Rat.cast_mul,real_q,real_eta,lowQ]
  ring
theorem real_lowS : (Signed.L Signed.σ : ℝ) = eta := by
  rw [Signed.L,ite_eq_right (by decide +kernel),real_eta]
theorem real_highS : (Signed.U Signed.σ : ℝ) = highS := by
  simp only [Signed.U,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,Rat.cast_one,
    real_sig,real_lowS,highS]
theorem real_b₀ : (Signed.b₀ : ℝ) = b₀ := by
  norm_num [Signed.b₀,b₀,real_eta]
theorem real_b₁ : (Signed.b₁ : ℝ) = b₁ := by norm_num [Signed.b₁,b₁]
theorem real_b₃ : (Signed.b₃ : ℝ) = b₃ := by norm_num [Signed.b₃,b₃,real_sig]
theorem real_D₀ : (Signed.D₀ : ℝ) = D₀ := by
  norm_num [Signed.D₀,D₀,real_sig,real_q,real_b₀,real_highS,real_eta]
theorem real_D₁ : (Signed.D₁ : ℝ) = D₁ := by
  norm_num [Signed.D₁,D₁,real_sig,real_q,real_lowQ,real_eta]
theorem real_D₃ : (Signed.D₃ : ℝ) = D₃ := by norm_num [Signed.D₃,D₃,real_sig,real_eta]

end Rates

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}

def Profile.rates (p : D.Profile j) := Rates.ofLayout p.code

structure Calibrated (D : System I J A) (j : J) (a : Rates) : Prop where
  bias : (a.z:ℝ) = D.bias j
  cap : (a.b:ℝ) = D.markCap j
  joint : (a.d:ℝ) = D.jointCap j
  lower : (Signed.L a.z : ℝ) = D.capL j
  reserve : (a.c:ℝ) = if D.Double j then 0 else 1/16
  gain : (a.g:ℝ) = if D.Double j then 60/256 else if D.Represented (D.mark j) then 33/256 else 0

theorem Profile.calibrated (p : D.Profile j) : D.Calibrated j p.rates := by
  have zero : D.kind j = 0 ↔ ¬D.Represented (D.mark j) := by
    by_cases hr : D.Represented (D.mark j)
    · obtain h|h|h := D.positive_kind j hr <;> simp [hr,h]
    · have hd : ¬D.Double j := fun h => hr (D.double_repr j h)
      have hp : ¬D.pairedChild j := fun h => hr (D.paired_repr j h)
      simp [kind,hr,hd,hp]
  have few : D.kind j < 3 ↔ ¬ D.Double j := by unfold kind; split_ifs <;> simp_all
  constructor <;> simp only [rates,Rates.ofLayout,Rates.data,p.kind_eq,beq_iff_eq,zero,few,
    bias,markCap,jointCap,capL]
  all_goals
    by_cases hd : D.Double j
    · have hr := D.double_repr j hd
      norm_num [hd,hr,Rates.real_sig,Rates.real_b₃,Rates.real_lowS,Rates.real_D₃]
    · by_cases hr : D.Represented (D.mark j) <;>
        norm_num [hd,hr,Rates.real_sig,Rates.real_b₁,Rates.real_lowS,Rates.real_D₁,
          Rates.real_q,Rates.real_b₀,Rates.real_lowQ,Rates.real_D₀]

theorem Profile.checked (p : D.Profile j) : p.rates.Bounds := Rates.checked p.code

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Profile.calibrated
