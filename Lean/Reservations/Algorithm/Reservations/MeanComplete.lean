import Reservations.MeanPrices
import Reservations.MeanBinomial
import Reservations.CertReduction

/-!
# The mean interpolation bound in §5.4

The three products in the test have rescaled second derivative bounds
0.0018, 0.000032 and 0.01022. Their sum is strictly below 121/10000.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mean
open Finset PanelChart
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

theorem path_eq (v : Knot) (q : LawData) (z : Fin 8 → ℝ) (hz1 : ∑ i,z i = 1)
    (s : ℕ) (a x y : ℝ) :
    let g := total (100*q.k+s) x y
    let p := fun t : ℝ => trialRate q.m q.y (s+t)
    let q₂ := second x y a
    let q₃ := third x y a
    meanPath v q z s a x y =
    fun t => pressure g t * (1-q.d*(1-q₂ t)*(1-q₃ t)*(if q.k = 0 then (1-p t)^q.m else 0)) -
      massAt q.d g t * priceAt v (pressure g t) -
      (pressure g t * massAt q.d g t) *
        (∑ o, MatrixLaw.pr q.d (q₂ t) (q₃ t) (BinomialLaw.binLaw q.k q.m (p t)) o *
          bilinear z (physical v q.M o)) := by
  intro g p q₂ q₃
  funext t
  have hsum : q₂ t + q₃ t = affL t x y / 100 := trialSum _ _
  have hs (b : ℝ) : b + q₂ t + q₃ t + (100*q.k + (s+t))/100 = b + g t/100 := by
    unfold g total
    push_cast
    linarith only [hsum]
  change physicalTest v q.M (max 2 (1 + q₂ t + q₃ t + (100*q.k + (s+t))/100))
    (1-q.d + q₂ t + q₃ t + (100*q.k + (s+t))/100) q.d (q₂ t) (q₃ t)
    (BinomialLaw.binLaw q.k q.m (p t)) z = _
  rw [hs,hs,physicalTest,hz1,one_pow,mul_one,average_eq,Compose.binLaw_zero]
  rfl

theorem mean_curvature {v : Knot} (hv : Safe v) : MeanCurvature v := by
  intro q z hz hz1 s u a x y hu _ hs ha hc
  obtain ⟨hg,hcell,hg'⟩ := total_rates hc
  obtain ⟨b,c,h₂,h₃,hbc⟩ := ordered_rates hc.wcell hc.high hc.low ha
  obtain ⟨r,hp,hm⟩ := bin_rate hu hs
  have hm' := moving_mass q.hd hg hg'
  have hf := failure_bound q.hd h₂ h₃ hp hbc q.k q.m hm
  have hpr := moving_pressure hg hcell hg'
  have ht := moving_price hv hg hcell hg'
  have hb := mixed_charge q.hd h₂ h₃ hp hbc q.k q.m hm _ (bilinear_range hv q.M z hz hz1)
  rw [path_eq v q z hz1]
  exact Bounds.curvature (hpr.prod hf) (hm'.prod ht) ((hpr.prod hm').prod hb)
    (by norm_num [meanBudget])

theorem mean_estimates : meanEstimates := fun _ ht => mean_curvature (safe_spec ht)

end Reservations.Exterior.CertKernel.Mean
