import Reservations.SiteNet
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Low-rate exterior prices and the actual half-incoming surcharge

For a selected member the mixed estimate returns γφ₀j/2. Through the mixed
partner interval the tangent to the price curve at y bounds the bill.
The nonmixed price at larger excess uses r_H(2−e) ≥ 4+e throughout [y,a_H].
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Exterior.Controls.Region Reservations.Directed
set_option maxHeartbeats 3000000
set_option maxRecDepth 6700

def baseExterior (e : ℝ) := (cQ:ℝ)*chi*phiBill e + (Column.gamma:ℝ)*e/2
def halfExterior (e : ℝ) := baseExterior e + (chi:ℝ)*max 0 (HeadSite.halfExtra e)

theorem selected_exterior {e : ℝ} (he : 0 ≤ e) (hy : e ≤ (y:ℝ)) :
    halfExterior e + (Column.gamma:ℝ)/2*Column.phi*e ≤ (Sites.Ss:ℝ)*e := by
  have hs : (Sites.Ss:ℝ) = (cStar:ℝ)*chi*Column.phi + (Column.gamma:ℝ)/2 := by
    exact_mod_cast (by decide +kernel : Sites.Ss = cStar*chi*Column.phi + Column.gamma/2)
  rw [halfExterior,baseExterior,hs]
  rcases le_total 0 (HeadSite.halfExtra e) with h|h
  · rw [max_eq_right h]
    linarith only [small_half_price he hy]
  rw [max_eq_left h]
  have hl := phiBill_small_le he hy
  rw [show φ = (Column.phi:ℝ) by norm_num [φ,Column.phi]] at hl
  have hn : (0:ℝ) ≤ (cQ:ℝ)*chi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ*chi)
  have hp : (0:ℝ) ≤ Column.phi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.phi)
  have hσ : (cStar:ℝ)*chi = (cQ:ℝ)*chi + Column.gamma := by
    exact_mod_cast (by decide +kernel : cStar*chi = cQ*chi+Column.gamma)
  rw [hσ]
  linarith only [mul_le_mul_of_nonneg_left hl hn,mul_nonneg gamma_nn (mul_nonneg hp he)]

theorem low_plain_eq {e : ℝ} (hy : (y:ℝ) < e) (he : e ≤ (aH:ℝ)) :
    phiBill e = φ*e := by
  have hp : (0:ℝ) ≤ e := (by norm_num [y] : (0:ℝ) ≤ y).trans hy.le
  have h1 : e ≤ 1 := he.trans (by norm_num [aH])
  have h2 : (0.020:ℝ) < e := lt_trans (by norm_num [y]) hy
  have h3 : 1 ≤ Exterior.Score.scale (rH:ℝ) e := by
    rw [Exterior.Score.scale,le_div_iff₀ (by linarith only [hp] : 0 < 4+e)]
    norm_num [aH,rH] at he ⊢
    linarith only [he]
  rw [phiBill,ite_eq_right h2.not_ge,ite_eq_right hy.not_ge,ite_eq_left h1,max_eq_left]
  have hh := mul_le_mul_of_nonneg_right h3
    (show 0 ≤ 2 + (1-φ)*e by
      exact add_nonneg (by norm_num) (mul_nonneg (by norm_num [φ]) hp))
  rw [Exterior.Score.regionPrice]
  linarith only [hh]

theorem plain_exterior {e : ℝ} (hy : (y:ℝ) < e) (he : e ≤ (aH:ℝ)) :
    baseExterior e ≤ (Sites.Sh:ℝ)*e := by
  have hp : (0:ℝ) ≤ e := (by norm_num [y] : (0:ℝ) ≤ y).trans hy.le
  have hs : (cQ:ℝ)*chi*Column.phi + (Column.gamma:ℝ)/2 ≤ (Sites.Sh:ℝ) := by
    exact_mod_cast (by decide +kernel : cQ*chi*Column.phi+Column.gamma/2 ≤ Sites.Sh)
  rw [baseExterior,low_plain_eq hy he,show φ = (Column.phi:ℝ) by norm_num [φ,Column.phi]]
  linarith only [mul_le_mul_of_nonneg_right hs hp]

theorem mixed_tangent {e : ℝ} (he : 0 ≤ e) :
    Exterior.Score.regionPrice (Column.r0:ℝ) e φ ≤
      (Sites.curve Sites.r₀ Sites.y:ℝ) +
        (Sites.curveSlope Sites.r₀ Sites.y:ℝ)*(e-(y:ℝ)) := by
  have h1 : (0:ℝ) ≤ y := by norm_num [y]
  have h2 : 0 < 4+e := by linarith only [he]
  have h3 : 0 < 4+(y:ℝ) := by linarith only [h1]
  have hr : (0:ℝ) ≤ Column.r0 := by norm_num [Column.r0]
  have hf : 0 ≤ 2*φ-1 := by norm_num [φ]
  have hR : (Sites.r₀:ℝ) = (Column.r0:ℝ) := by exact_mod_cast (by decide +kernel : Sites.r₀ = Column.r0)
  have hφ : (Sites.φ:ℝ) = φ := by norm_num [Sites.φ,φ]
  have h : 0 ≤ 12*(Column.r0:ℝ)*(e-(y:ℝ))^2*(2*φ-1)/((4+e)*(4+(y:ℝ))^2) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) (sq_nonneg _)) hf)
      (mul_nonneg h2.le (sq_nonneg _))
  rw [Sites.curve,Sites.curveSlope,Exterior.Score.regionPrice,Exterior.Score.scale]
  push_cast
  rw [hR,hφ,show Sites.y = y from rfl]
  apply sub_nonneg.mp
  refine h.trans_eq ?_
  field_simp
  ring

theorem mixed_exterior {E : ℚ} (hy : Sites.y < E) (ha : E ≤ Sites.aH) :
    halfExterior (E:ℝ) ≤ (Sites.mixed E:ℝ) := by
  have hy' : (y:ℝ) < (E:ℝ) := Rat.cast_lt.mpr hy
  have he : (0:ℝ) ≤ E := (show (0:ℝ) ≤ y by norm_num [y]).trans hy'.le
  have ha' : (E:ℝ) ≤ (aH:ℝ) := Rat.cast_le.mpr ha
  have h0 : 0.020 < (E:ℝ) := lt_trans (by norm_num [y]) hy'
  let G := max (φ*(E:ℝ)) ((Sites.curve Sites.r₀ Sites.y:ℝ) +
        (Sites.curveSlope Sites.r₀ Sites.y:ℝ)*((E:ℝ)-(y:ℝ)))
  have hb : mixedBill E ≤ G := by
    rw [mixedBill,ite_eq_right h0.not_ge,ite_eq_right hy'.not_ge]
    exact max_le_max le_rfl (mixed_tangent he)
  have hf : φ*(E:ℝ) ≤ G := le_max_left ..
  have hn : 0 ≤ φ*(E:ℝ) := mul_nonneg (by norm_num [φ]) he
  have hs : (cQ:ℝ) ≤ cStar := by exact_mod_cast (by decide +kernel : cQ ≤ cStar)
  have hk : (0:ℝ) ≤ chi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ chi)
  have hc : (0:ℝ) ≤ cStar := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cStar)
  have eq : (Sites.mixed E:ℝ) = (chi:ℝ)*((cStar:ℝ)*G + (cQ:ℝ)*φ*E)/2 +
      (Column.gamma:ℝ)*E/2 := by
    rw [Sites.mixed]
    simp only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_max,Rat.cast_sub,
      show ((2:ℚ):ℝ) = 2 by norm_num,show (Sites.φ:ℝ) = φ by norm_num [Sites.φ,φ]]
    rfl
  rw [eq,halfExterior,baseExterior,low_plain_eq hy' ha']
  rcases le_total 0 (HeadSite.halfExtra E) with ht|ht
  · rw [max_eq_right ht,HeadSite.halfExtra,low_plain_eq hy' ha']
    linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hk hc)]
  rw [max_eq_left ht]
  linarith only [mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hs hn).trans (mul_le_mul_of_nonneg_left hf hc)) hk]

end Reservations.Assembly
