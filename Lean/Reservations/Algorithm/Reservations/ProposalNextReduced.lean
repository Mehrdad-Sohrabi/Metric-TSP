import Reservations.ProposalNextQuotient
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Reserving exactly the nonmixed attachment quotient -/
noncomputable section
namespace Reservations.Laminar.HeadSite.HighGrid
open Access Finset Column HeadPole
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

variable {U : Type*} {m e d p : ℝ} {S T : Finset U} {b μ : U → ℝ}

theorem interpolated (hm₀ : 0 ≤ m) (hm : m ≤ 0.7115) (hd : 0 ≤ d)
    (he₀ : 0.4 ≤ e) (he : e ≤ 2) (hn : ∀ v ∈ S, 0 ≤ μ v)
    (hu : ∀ v ∈ S, μ v ≤ b v) (sub : T ⊆ S)
    (ht : ∀ v ∈ T, heavyCut m ≤ b v) (hl : ∀ v ∈ S \ T, b v ≤ heavyCut m)
    (total : d + ((∑ v ∈ S \ T, b v) + (∑ v ∈ T, b v)) = 2+e)
    (hp : 2+e/2 ≤ p) (dec : debit S b μ ≤ 2+e-p) (hk : T.card ≤ 19)
    (hc : (∑ v ∈ T, b v) ≤ min ((T.card:ℝ)*m)
      (m + (1+e)*(1-1/(T.card:ℝ)))) :
    headCoeff*(Child.localRebate e-(m+d)) ≤
      (cQ:ℝ)*fraction e p*(2.35*numerator S b μ) := by
  have hcap : (∑ v ∈ T, b v) ≤ upper T.card (den T.card) m e := by
    rcases T.eq_empty_or_nonempty with h|h
    · rw [h,card_empty,den,upper,sum_empty]
      norm_num [hm₀]
    have h' : den T.card = T.card := max_eq_right (by exact_mod_cast h.card_pos)
    rw [h',Int.cast_natCast]
    exact hc
  let C := ∑ v ∈ T, b v
  let Z := max 0 (0.356*(T.card:ℝ)-C)
  let u := gap m*(2+e/2-C-d)+heavyCut m*Z
  have hgap := gap_pos hm
  have hnn : 0 ≤ heavyCut m := le_trans (by norm_num) (le_max_left (0.20:ℝ) _)
  have hC : (T.card:ℝ)*heavyCut m ≤ C := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum ht
  have hZ : Z ≤ (T.card:ℝ)*gap m := by
    refine max_le (by positivity) ?_
    rw [gap]
    linarith only [hC]
  have hZ' : heavyCut m*Z ≤ gap m*C := by
    linarith only [mul_le_mul_of_nonneg_left hZ hnn,mul_le_mul_of_nonneg_left hC hgap.le]
  have hh := high_bound hk hm₀ hm he₀ he hcap
  have hu' : saving T.card m e C ≤ max 0 u + gap m*d := by
    refine max_le (add_nonneg (le_max_left _ _) (mul_nonneg hgap.le hd)) ?_
    change gap m*(2+e/2-C)+heavyCut m*Z ≤ _
    have h := le_max_right (0:ℝ) u
    unfold u at h ⊢
    linarith only [h]
  have hprice : Child.localRebate e-(m+d) ≤ weight m e*max 0 u := by
    have hv := mul_le_mul_of_nonneg_left hu' (weight_nn hm he₀ he)
    have hw := mul_le_mul_of_nonneg_right (weight_cap hm e) hd
    unfold C at hv
    linarith only [hv,hw,hh]
  refine (mul_le_mul_of_nonneg_left hprice head_nn).trans
    (regional_fraction hm he₀ he hp (numerator_nn b hn) (le_max_left _ _) ?_ ?_)
  · refine max_le (mul_nonneg hgap.le (by linarith only [he₀])) ?_
    unfold u
    linarith only [hZ',mul_nonneg hgap.le hd]
  intro hx
  rw [max_eq_right ((lt_max_iff.mp hx).resolve_left (lt_irrefl _)).le]
  have h := cap_lower hm hn hu sub ht hl
  have h' := mul_le_mul_of_nonneg_left dec hgap.le
  have hh' := congrArg (fun x => gap m*x) total
  unfold u Z C
  linarith only [h,h',hh']

end Reservations.Laminar.HeadSite.HighGrid
#print axioms Reservations.Laminar.HeadSite.HighGrid.interpolated
