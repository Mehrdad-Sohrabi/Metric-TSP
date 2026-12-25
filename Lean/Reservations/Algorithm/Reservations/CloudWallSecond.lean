import Reservations.CloudWallScalar
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8, second witness case. Pair the two singleton factors at the common lower link rate. -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Mid
open Real HeadPole Laminar.HeadTripod.Middle
set_option maxHeartbeats 3200000
set_option maxRecDepth 6400

def box (e z : ℝ) := 1-e/2-0.008-z
def floorLink (e t : ℝ) := max 0 (0.5-t-e)
def base (t z : ℝ) := 0.303 * (1-1.5*(t-z))

theorem paired_price {x y L R X Y b d z a g Δ : ℝ}
    (hg : 0 ≤ g) (hb : 0 ≤ b) (hd : 0 ≤ d) (_hz : 0 ≤ z)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=z)
    (hL : d ≤ L) (hR : d ≤ R) (ha : a ≤ L+R) (hX : g ≤ X) (hY : g ≤ Y)
    (hΔ : 2*g+Δ ≤ X+Y) :
    g * (b*a+z*d) + b*d*Δ ≤ (b+y)*R*X + (b+x)*L*Y := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hX)
  have h₂ := mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hY)
  have h₃ : a*g + d*Δ ≤ R*X + L*Y := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hΔ hd,mul_le_mul_of_nonneg_right ha hg]
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul hR hX hg (hd.trans hR)) hy
  have h₅ := mul_le_mul_of_nonneg_left (mul_le_mul hL hY hg (hd.trans hL)) hx
  rw [← hs]
  linarith only [mul_le_mul_of_nonneg_left h₃ hb,h₄,h₅]

variable {e a j u l t z Δ : ℝ} {v w : Pole} (D : Data e a j u l t z v w)
    (B : CaseY e a j u v w)

include D
theorem Data.base_pos : 0 ≤ base t z := by
  unfold base
  linarith only [D.z0,D.upper]
theorem Data.base_le : base t z ≤ h u := by
  refine le_trans ?_ (chord D.share_min D.share_max)
  unfold base
  rw [D.share]
  exact le_of_eq (by ring)
theorem Data.box_pos : 0 ≤ box e z := by
  unfold box
  linarith only [D.cap,D.zt,D.upper]
theorem Data.V_pos : 0 ≤ V e-z := by
  unfold V
  linarith only [D.cap,D.zt,D.upper]
theorem Data.total_fees : v.top+v.j e+(w.top+w.j e) = z := by
  have p := D.price
  unfold target total at p
  linarith only [p]
theorem Data.inside_box : box e z + (w.top+w.j e) ≤ v.p.inside := by
  have h := D.inside
  unfold Pole.z at h
  unfold box
  linarith only [D.total_fees,h,v.top_lower]

theorem Data.adjusted : V e - z + a/2 ≤ v.p.link + w.p.link := by
  have L := D.links
  have Y := D.bigY
  have h₁ := v.top_lower
  have h₂ := w.top_lower
  unfold Pole.σ at L
  unfold Pole.y at Y
  unfold Pole.w at h₁ h₂
  unfold V
  linarith only [L,Y,h₁,h₂,D.total_fees,D.left.j_nn,D.right.j_nn,D.witness]

include B
theorem Y_mass : u ≤ v.p.mass := by
  linarith only [B.yv,D.witness,D.a0,D.left.outside]

theorem Y_single : base t z ≤ v.p.single :=
  D.base_le.trans (clamp (by linarith only [D.low]) (by linarith only [D.share_max,D.cap])
    (Y_mass D B) D.left.massBound)

theorem Y_pair_gain (hc : e ≤ 0.312) : 2 * base t z + 0.0335 ≤ v.p.single + w.p.single := by
  have hq := paired (e:=e) (m:=u) (M:=u+0.141) (x:=v.p.mass) (y:=w.p.mass)
    (by linarith only [D.low]) (by linarith) (by linarith only [D.share_max,hc])
    (Y_mass D B) (Y_mass D.swap B.swap) D.left.massBound D.right.massBound
    (by linarith only [D.exits,B.yv,B.yw,D.a0,D.low])
  refine le_trans ?_ hq
  linarith only [D.base_le,h_gain D.share_max]

theorem Y_q_min : u-e/2+a+v.w ≤ v.q := by
  have y := D.bigY
  have h := B.yw
  unfold Pole.y at y h
  unfold Pole.w
  linarith only [y,h,D.witness]

theorem Y_link : floorLink e t ≤ v.p.link := by
  refine max_le D.left.link0 ?_
  linarith only [D.link_min,Y_q_min D B,D.share,D.a0,D.total_fees,
    D.left.j_nn,D.right.j_nn,v.top_lower,w.top_nn]

theorem Y_term : (box e z + (w.top+w.j e))*w.p.link*v.p.single * max 0 (u-e/2-l) ≤
    v.term w := by
  have hn : 0 ≤ v.p.single := h_nn D.left.mass0
  have hm : u-e/2-l ≤ v.saving := by
    unfold Pole.saving
    linarith only [Y_q_min D B,D.a0,D.H_min]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right D.inside_box D.right.link0) hn)
      (max_le_max le_rfl hm) (le_max_left _ _)
      (mul_nonneg (mul_nonneg D.inside_nn D.right.link0) hn)

theorem second_both (hh : 2*base t z + Δ ≤ v.p.single + w.p.single) :
    (base t z * (box e z * (V e-z+a/2) + z*floorLink e t) + box e z * floorLink e t * Δ) *
      max 0 (u-e/2-l) ≤ v.term w + w.term v := by
  have hh' := paired_price D.base_pos D.box_pos (le_max_left 0 (0.5-t-e)) D.z0
    (add_nonneg v.top_nn D.left.j_nn) (add_nonneg w.top_nn D.right.j_nn) D.total_fees
    (Y_link D B) (Y_link D.swap B.swap) D.adjusted (Y_single D B) (Y_single D.swap B.swap) hh
  refine le_trans (mul_le_mul_of_nonneg_right hh' (le_max_left _ _)) ?_
  rw [add_mul]
  exact add_le_add (Y_term D B) (Y_term D.swap B.swap)

end Reservations.Exterior.Proposals.Small.Mid
#print axioms Reservations.Exterior.Proposals.Small.Mid.Y_pair_gain
#print axioms Reservations.Exterior.Proposals.Small.Mid.second_both
