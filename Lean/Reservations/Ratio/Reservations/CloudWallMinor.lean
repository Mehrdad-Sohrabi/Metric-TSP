import Reservations.CloudWallSmallMass
import Reservations.CloudWallIncoming

/-! The common price row for a pole, a minor off-pole child and the
possible exceptional child. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Score
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 5500

def limitAt (z : ℝ) : ℝ := if z ≤ 0.115 then 0.29 else 0.335

private theorem ordinary_off {b m e z v u Y : ℝ} {a : Prop} (hz : 0 ≤ z)
    (hb : b ≤ limitAt z) (hb' : b ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : 2*v ≤ e) (hx : v+u/2 ≤ 0.30)
    (p : 0 < b → Payoff true 0.516 b (v+u/2) Y) :
    ω .mixed b - (b-m) - (costs true b u v e-s0*v+baseRate z a*v) ≤
      3/4*cr .mixed*(m*Y) := by
  have nn := mul_nonneg (base_bounds hz a).1 hv
  have rest := cost_rest (v:=v) (E:=e) hb' hu
  have le : ω .mixed b ≤ b := Stage.price_le .combined _
  have hc := add_nonneg (sub_nonneg.mpr rest) nn
  have main : ω .mixed b + b*0 - (costs true b u v e-s0*v+baseRate z a*v) ≤
      3/4*cr .mixed*b*Y := by
    rcases (hm.trans hm').eq_or_lt with h|h
    · subst b
      rw [mul_zero,mul_zero,zero_mul]
      linarith only [le,rest,nn]
    by_cases short : z ≤ 0.115
    · rw [limitAt,ite_eq_left short] at hb
      have light := small_mass h hb (by positivity) hx (p h)
      linarith only [mul_le_mul_of_nonneg_left light h.le,le,rest,nn]
    rw [limitAt,ite_eq_right short] at hb
    rw [baseRate,ite_eq_right short,sub_add_cancel,mul_zero,add_zero]
    have nil : surcharge b = 0 := by rw [surcharge_cases];split_ifs <;> linarith
    simpa only [nil,add_zero] using selective_child h hb' hu hv hv'
      (hx.trans (by norm_num [maxX])) (p h)
  linarith only [weight_child hm hm' le hc main]

private theorem pole_half {b : ℝ} (hb : 0.70 ≤ b) : ω .mixed b ≤ b/2 := by
  have t : τ b ≤ (1-b)*bStar := min_le_right _ _
  simp only [ω,ite_true]
  norm_num [splitWeight,bStar] at t ⊢
  linarith only [hb,t,min_le_right b (1-b)]

theorem side_price {b m e z D v u Y : ℝ} {a off : Prop}
    (he : 0 ≤ e) (he' : e ≤ 0.312) (hz : 0 ≤ z) (hd : 0 ≤ D)
    (hb' : b ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ b)
    (large : ¬off → 0.70 ≤ b) (charge : off → limitAt z < b → cutAt a ≤ b ∧ m ≤ e/2+z+D)
    (ha : off → 0.335 < b → a)
    (hu : 0 ≤ u) (hu' : u ≤ (Column.y:ℝ)) (hv : 0 ≤ v) (hv' : 2*v ≤ e)
    (p : 0 < b → Payoff true 0.516 b (v+u/2) Y) :
    ω .mixed b - (b-m)/2 - (if off then b-m else 0)/2 -
      (costs true b u v e-s0*v+sideRate z b a off*v) -
      (if off ∧ limitAt z < b then targetFee e z a + 0.125*D else 0) ≤ 3/4*cr .mixed*(m*Y) := by
  have hx : v+u/2 ≤ 0.30 := by norm_num [Column.y] at hu';linarith only [hu',hv',he']
  have hx' : v+u/2 ≤ maxX .mixed := hx.trans (by norm_num [maxX])
  by_cases on : off
  · rw [ite_eq_left on,sideRate,ite_eq_left on]
    rcases le_or_gt b (limitAt z) with small|other
    · rw [ite_eq_right (fun h => small.not_gt h.2)]
      linarith only [ordinary_off (a:=a) hz small hb' hm hm' hu hv hv' hx p]
    rw [ite_eq_left (show off ∧ limitAt z < b from ⟨on,other⟩)]
    obtain ⟨cut,mi⟩ := charge on other
    have pos : 0 < b := by linarith only [(offRate z a).1,cut]
    linarith only [discount_payment he he' hz hd cut hb' hm hm' mi (ha on) hu hv hv' hx' (p pos)]
  rw [ite_eq_right on,sideRate,ite_eq_right on,ite_eq_right (fun h => on h.1)]
  have tall := large on
  have half := pole_half tall
  have point := tall_shift tall hb' hu hv hv' hx' (p (by linarith only [tall]))
  have hc := add_nonneg (sub_nonneg.mpr (cost_rest (v:=v) (E:=e) hb' hu))
    (mul_nonneg (pole_bounds hb').1 hv)
  have q := weight_child (a:=ω .mixed b + b/2) (g:=-1/2) (C:=3/4*cr .mixed) (Y:=Y)
    hm hm' (by linarith only [half]) hc (by linarith only [point])
  linarith only [q]

end Reservations.Exterior.Controls.Region
#print axioms Reservations.Exterior.Controls.Region.side_price
