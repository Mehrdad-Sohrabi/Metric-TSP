import Reservations.SiteHighRates

/-! # The exterior budget at a high site with exactly one small child (§12)
The two members' actual bills use at most the nonmixed exterior price.
This retains the small-member credit (T-c)j and the additional clipped
excess term needed in the high-rate comparison.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Exterior.Controls.Region Reservations.Directed
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx)

theorem large_member_bill (U : Piece (n+1)) {e : ℝ}
    (he : e = cutSum x U-2) (h0 : 0 ≤ e) :
    phiBill (Grid.excess x U) ≤ e + min e 2 := by
  rcases sc_excess_cases (x := x) U with h|h
  · rw [h,phiBill_at_zero]
    exact add_nonneg h0 (le_min h0 (by norm_num))
  rw [h,← he]
  exact phiBill_le_double h0

theorem high_small_nn (i : Fin L.m) : 0 ≤ smallEx L i :=
  le_min (sc_cut L i).1 (sc_cut L i).2

theorem high_large_nn (i : Fin L.m) : 0 ≤ largeEx L i :=
  (sc_cut L i).1.trans (le_max_left _ _)

theorem high_small_bound (i : Fin L.m) : smallEx L i ≤ (y:ℝ) := by
  have h : (L.trial i).eligible Incidence.paperPolicy := (L.selected i).eligible
  rcases h.1 with h|h
  · exact (min_le_left _ _).trans h
  exact (min_le_right _ _).trans h

theorem high_member_prices (i : Fin L.m) :
    memberBill L i ≤ (cQ:ℝ)*(chi:ℝ)*((Column.phi:ℝ)*smallEx L i +
      (largeEx L i + min (largeEx L i) 2)) := by
  have hφ : φ = ((Column.phi:ℚ):ℝ) := by norm_num [φ, Column.phi]
  have hφ0 : (0:ℝ) ≤ φ := by norm_num [φ]
  obtain ⟨hl,hr⟩ := sc_cut L i
  have hsmall := high_small_bound L i
  have hcc : (0:ℝ) ≤ (cQ:ℝ)*(chi:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ*chi)
  refine mul_le_mul_of_nonneg_left ?_ hcc
  rw [← hφ,smallEx,largeEx]
  rw [smallEx] at hsmall
  rcases le_total (L.trial i).left (L.trial i).right with h|h
  · rw [min_eq_left h,max_eq_right h]
    rw [min_eq_left h] at hsmall
    exact add_le_add (sc_bill_member (L.U i) (rfl : (L.trial i).left = _) hl hφ0
      (phiBill_small_le hl hsmall)) (large_member_bill (L.V i) rfl hr)
  rw [min_eq_right h,max_eq_left h,add_comm]
  rw [min_eq_right h] at hsmall
  exact add_le_add (sc_bill_member (L.V i) (rfl : (L.trial i).right = _) hr hφ0
    (phiBill_small_le hr hsmall)) (large_member_bill (L.U i) rfl hl)

def highExteriorExtra (i : Fin L.m) :=
  (cQ:ℝ)*(chi:ℝ)*max 0 (smallEx L i-max 0 (L.excess i-2))

theorem high_exterior (i : Fin L.m) :
    memberBill L i + ((Sites.T:ℝ)-(Sites.c:ℝ))*smallEx L i + highExteriorExtra L i ≤
      (cQ:ℝ)*(chi:ℝ)*(L.excess i + min (L.excess i) 2) := by
  have hbill := high_member_prices L i
  have hcc : (0:ℝ) ≤ (cQ:ℝ)*(chi:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ*chi)
  have hs : (Sites.T:ℝ)-(Sites.c:ℝ) ≤ (cQ:ℝ)*(chi:ℝ)*(1-(Column.phi:ℝ)) := by
    exact_mod_cast (by decide +kernel : Sites.T-Sites.c ≤ cQ*chi*(1-Column.phi))
  have hh := mul_le_mul_of_nonneg_right hs (high_small_nn L i)
  have hj := high_small_nn L i
  have he := small_add_large L i
  have hc : largeEx L i + min (largeEx L i) 2 + smallEx L i +
      max 0 (smallEx L i-max 0 (L.excess i-2)) ≤ L.excess i + min (L.excess i) 2 := by
    rcases le_total (L.excess i) 2 with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_zero,max_eq_right hj,
        min_eq_left (by linarith only [h,he,hj] : largeEx L i ≤ 2)]
      linarith only [he]
    rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    rcases le_total (largeEx L i) 2 with h'|h'
    · rw [min_eq_left h',max_eq_right (by linarith only [he,h'] : 0 ≤ smallEx L i-(L.excess i-2))]
      linarith only [he]
    rw [min_eq_right h',max_eq_left (by linarith only [he,h'] : smallEx L i-(L.excess i-2) ≤ 0)]
    linarith only [he]
  rw [highExteriorExtra]
  linarith only [hbill,hh,mul_le_mul_of_nonneg_left hc hcc]

end Reservations.Assembly
