import Reservations.CollisionHit
import Reservations.FeeRegion

/-!
# A uniform child coefficient at the scale of the paper's nonmixed price

The collision estimate prices arbitrary sublists. At the threshold
mass, 0.178 of the tent-shaped fee survives before the parent excess
and conditioning losses. This is enough for the coefficient cQ in
the paper with its common exterior budget.
-/
noncomputable section
namespace Reservations.Exterior.Single
open Incidence
set_option maxHeartbeats 1300000

def width (b : ℝ) := if b ≤ 0.42 then (0.818:ℝ) else if b ≤ 0.50 then 0.80 else 0.71

def quality (b : ℝ) := min 0.34427 (0.4889-rate b)

def space (b : ℝ) := min 0.518612 (width b*(1-b))

def winner (b p : ℝ) := 0.978/p-rate b

theorem quality_bounds {b : ℝ} (h : 0 ≤ b) (hu : b ≤ 1) :
    0 ≤ quality b ∧ quality b ≤ 0.34427 ∧ 0 ≤ space b ∧ space b ≤ 0.518612 := by
  have hl : 0 ≤ width b := by unfold width; split_ifs <;> norm_num
  exact ⟨le_min (by norm_num) (by linarith only [(rate_bounds h hu).2]),min_le_left _ _,
    le_min (by norm_num) (mul_nonneg hl (sub_nonneg.mpr hu)),min_le_left _ _⟩

theorem quality_fee {b : ℝ} (h : 0 ≤ b) (hu : b ≤ 1) :
    0.178*tau paperPolicy.θ b ≤ b * (quality b * space b) := by
  by_cases hb : b ≤ 0.366
  · have hq : quality b = 0.34427 := by
      rw [quality,rate,ite_eq_left (by linarith : b ≤ 0.60),min_eq_left (by linarith)]
    have hs : space b = 0.518612 := by
      rw [space,width,ite_eq_left (by linarith : b ≤ 0.42),min_eq_left (by linarith)]
    rw [hq,hs]
    linarith only [h,show tau paperPolicy.θ b ≤ b from min_le_left _ _]
  have hn : 0.366 ≤ b := le_of_not_ge hb
  have hq : quality b = 0.4889-rate b := by
    unfold quality rate
    split <;> exact min_eq_right (by linarith)
  have hs : space b = width b*(1-b) := by
    have hw : width b ≤ 0.818 := by unfold width; split_ifs <;> norm_num
    exact min_eq_right (by linarith only [hn,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hu)])
  have ht : tau paperPolicy.θ b ≤ 0.578*(1-b) := by
    refine le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hu))
    norm_num [paperPolicy,odds,Column.theta]
  have h1 : 0.178*0.578 ≤ b*quality b*width b := by
    rw [hq]
    by_cases h2 : b ≤ 0.42
    · rw [width,ite_eq_left h2,rate,ite_eq_left (by linarith : b ≤ 0.60)]
      linarith only [hn,mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h2)]
    rw [width,ite_eq_right h2]
    by_cases h3 : b ≤ 0.50
    · rw [ite_eq_left h3,rate,ite_eq_left (by linarith : b ≤ 0.60)]
      have hh := le_of_not_ge h2
      linarith only [hh,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h3)]
    rw [ite_eq_right h3,rate]
    split
    · rename_i h4
      have hh := le_of_not_ge h3
      linarith only [hh,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h4)]
    · rename_i h4
      have hh := le_of_not_ge h4
      linarith only [hh,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hu)]
  rw [hs]
  linarith only [ht,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hu)]

theorem width_estimate {b e d ρ : ℝ} (hb : b ≤ 1) (he : 0 ≤ e) (hd : d ≤ 0.284)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 0.073) :
    space b - 0.073*e ≤ max (0.71*(1-b)-0.073*e) (1-b-2*ρ*(1-b+(e+d)/2)) := by
  apply le_trans (sub_le_sub (min_le_right _ _) le_rfl)
  have h1 := mul_le_mul_of_nonneg_left (show 1-b+(e+d)/2 ≤ 1-b+(e+0.284)/2 by linarith) hr
  have h2 := mul_le_mul_of_nonneg_right hr' (show 0 ≤ 1-b+(e+0.284)/2 by linarith)
  unfold width
  split
  · exact le_trans (by linarith) (le_max_right _ _)
  split
  · exact le_trans (by linarith) (le_max_right _ _)
  exact le_max_left _ _

theorem winner_pos {p b : ℝ} (hp : 2 ≤ p) (hp' : p ≤ 3) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 ≤ winner b p - 1/1000000/p := by
  have hp0 : 0 < p := by linarith
  rw [winner,sub_right_comm,← sub_div]
  exact sub_nonneg.mpr ((rate_bounds hb hb').2.trans ((le_div_iff₀ hp0).mpr (by linarith)))

theorem winner_loss {p b : ℝ} (hp : 2 ≤ p) :
    quality b - 0.2445*(p-2) ≤ winner b p - 1/1000000/p := by
  have hp0 : 0 < p := by linarith
  rw [winner,sub_right_comm (0.978/p),← sub_div,le_sub_iff_add_le,le_div_iff₀ hp0]
  have hq : quality b ≤ 0.4889-rate b := min_le_right _ _
  linarith only [hp,mul_le_mul_of_nonneg_right hq hp0.le,sq_nonneg (p-2)]

def loss (p e : ℝ) := 0.127*(p-2) + 0.0252*e

theorem winner_child {p b m r t e : ℝ} (hp : 2 ≤ p) (hp' : p ≤ 3)
    (hm : 0 ≤ m) (hm' : m ≤ b) (hb : b ≤ 1) (he : 0 ≤ e) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (price : 2*t*(space b-0.073*e) ≤ r) :
    (2*t)*(0.178*tau paperPolicy.θ b - 0.178*(b-m) - loss p e*m) ≤
      m*((winner b p - 1/1000000/p)*r) := by
  have hb0 := hm.trans hm'
  obtain ⟨hq0,hq1,hs0,hs1⟩ := quality_bounds hb0 hb
  have hs : 0 ≤ 2*t := by positivity
  let f := min (quality b) (winner b p - 1/1000000/p)
  have hf : 0 ≤ f := le_min hq0 (winner_pos hp hp' hb0 hb)
  have hq : f ≤ 0.34427 := (min_le_left _ _).trans hq1
  have hlow : quality b - 0.2445*(p-2) ≤ f :=
    le_min (by linarith) (winner_loss hp)
  have hmul : quality b*space b - loss p e ≤ f*(space b-0.073*e) := by
    unfold loss
    linarith only [hp,he,mul_le_mul_of_nonneg_right hlow hs0,
      mul_le_mul_of_nonneg_right hs1 (sub_nonneg.mpr hp),mul_le_mul_of_nonneg_right hq he]
  have hbal : 0.178*tau paperPolicy.θ b - 0.178*(b-m) ≤ m*(quality b*space b) := by
    by_cases hh : 0.178 ≤ quality b*space b
    · linarith only [mul_le_mul_of_nonneg_left hh hm,
        show tau paperPolicy.θ b ≤ b from min_le_left _ _]
    linarith only [quality_fee hb0 hb,mul_le_mul_of_nonneg_left
      (le_of_not_ge hh) (sub_nonneg.mpr hm')]
  have h1 : 0.178*tau paperPolicy.θ b - 0.178*(b-m) - loss p e*m ≤ m*(f*(space b-0.073*e)) :=
    by linarith only [hbal,mul_le_mul_of_nonneg_left hmul hm]
  have h2 := (mul_le_mul_of_nonneg_left price hf).trans
    (mul_le_mul_of_nonneg_right (show f ≤ winner b p - 1/1000000/p from min_le_right _ _) hr)
  linarith only [mul_le_mul_of_nonneg_left h1 hs,mul_le_mul_of_nonneg_left h2 hm]

end Reservations.Exterior.Single
