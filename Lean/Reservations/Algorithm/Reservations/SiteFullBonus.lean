import Reservations.SiteHeadActivation
import Reservations.SiteChargedHead
import Reservations.SiteHeadOrdinary
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The full-table activation formula pays the signed high-site head term (§§8,12)

The remaining positive part is the gain of the activated estimate over
the ordinary half incoming estimate. The exterior return pays the ordinary
surcharge, and the signed shortfall retains the entire restoration reserve.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Exterior.Controls.Region Reservations.Directed
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem endpoint_excess (x : Vec (n+1)) (U : Piece (n+1)) {j : ℝ}
    (he : cutSum x U - 2 = j) (h0 : 0 ≤ j) : Grid.excess x U = j := by
  have hn : U ≠ univ := by
    intro hu
    have hem : cutEdges (univ : Finset (Fin (n+1))) = ∅ := by
      ext e
      induction e using Sym2.inductionOn with
      | _ u v => simp [mem_cutEdges_pair]
    have hh : cutSum x univ = 0 := by simp [cutSum,hem]
    rw [hu,hh] at he
    linarith only [he,h0]
  rw [Grid.excess,ite_eq_right hn,he]

theorem small_half_price {j : ℝ} (h0 : 0 ≤ j) (hj : j ≤ (y:ℝ)) :
    (chi:ℝ)*HeadSite.halfExtra j + (Column.gamma:ℝ)/2*Column.phi*j ≤
      (cStar:ℝ)*chi*Column.phi*j - (cQ:ℝ)*chi*phiBill j := by
  have hφ : φ = ((Column.phi:ℚ):ℝ) := by norm_num [φ,Column.phi]
  have hm : mixedBill j ≤ φ*j := by
    have he : mixedBill j = phiBill j := by
      simp only [mixedBill,phiBill,ite_eq_left hj]
    rw [he]
    exact phiBill_small_le h0 hj
  have he : (cStar:ℝ)*chi = (cQ:ℝ)*chi+Column.gamma := by
    exact_mod_cast (by decide +kernel : cStar*chi = cQ*chi+Column.gamma)
  have hn : (0:ℝ) ≤ (cStar:ℝ)*chi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cStar*chi)
  rw [hφ] at hm
  rw [HeadSite.halfExtra,hφ]
  linarith only [mul_le_mul_of_nonneg_left hm hn,
    congrArg (fun w : ℝ => w*(Column.phi:ℝ)*j) he]

theorem high_half_return (i : Fin L.m) :
    (chi:ℝ)*HeadSite.halfExtra (smallEx L i) + (Column.gamma:ℝ)/2*Column.phi*smallEx L i ≤
      highExteriorReturn L i := by
  rw [highExteriorReturn,endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i)]
  exact small_half_price (high_small_nn L i) (high_small_bound L i)

def activeGain (a e p : ℝ) :=
  (Column.gamma:ℝ)/2 * a * max 0 (p - (3+(Column.phi:ℝ))*e)

theorem gain_shift {a e p u : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : p ≤ u) :
    activeGain a e u - (Column.gamma:ℝ)*(u-p)/2 ≤ activeGain a e p := by
  have hm : max 0 (u-(3+(Column.phi:ℝ))*e) ≤
      max 0 (p-(3+(Column.phi:ℝ))*e)+(u-p) := by
    refine max_le (add_nonneg (le_max_left ..) (sub_nonneg.mpr hp)) ?_
    linarith only [le_max_right 0 (p-(3+(Column.phi:ℝ))*e)]
  have hb : a*max 0 (u-(3+(Column.phi:ℝ))*e) ≤
      a*max 0 (p-(3+(Column.phi:ℝ))*e)+(u-p) := by
    linarith only [mul_le_mul_of_nonneg_left hm ha,
      mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hp)]
  unfold activeGain
  linarith only [mul_le_mul_of_nonneg_left hb gamma_nn]

theorem full_bonus_cast {j : ℚ} (hj : 0 ≤ j) (hy : j ≤ Sites.y) {p : ℝ}
    (hp : p ≤ (Sites.U:ℝ)) :
    (Sites.Gstar:ℝ) - (Sites.T:ℝ)*j - (Column.gamma:ℝ)*((Sites.U:ℝ)-p)/2 ≤
      (Column.gamma:ℝ)/2*Column.phi*j + activeGain (Sites.Low.coeff j) j p -
        (Column.gamma:ℝ)*((j:ℝ)/2) := by
  have hb := Grid.sc_le (Sites.head_support Sites.Spr Sites.U (by decide +kernel) hj hy)
  have hs : (Sites.Spr:ℝ) = (Sites.T:ℝ)-(Column.gamma:ℝ)/2 := by
    exact_mod_cast (by decide +kernel : Sites.Spr = Sites.T-Column.gamma/2)
  obtain ⟨_,hw⟩ := Sites.Low.witness Sites.f j le_rfl (by decide +kernel) hj hy
  have ha : 0 ≤ (Sites.Low.coeff j:ℝ) := by exact_mod_cast hw.fullLo
  have ha' : (Sites.Low.coeff j:ℝ) ≤ 1 := by exact_mod_cast hw.fullHi
  have hh := gain_shift (e := (j:ℝ)) ha ha' hp
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_zero,Rat.cast_max,
    show ((2:ℚ):ℝ) = 2 by norm_num,show ((3:ℚ):ℝ) = 3 by norm_num,hs,
    show Sites.φ = Column.phi from rfl,show Sites.γ = Column.gamma from rfl,
    show Sites.Fh Sites.Spr Sites.U = Sites.Gstar from rfl] at hb
  unfold activeGain at hh ⊢
  linarith only [hb,hh]

end Reservations.Assembly
