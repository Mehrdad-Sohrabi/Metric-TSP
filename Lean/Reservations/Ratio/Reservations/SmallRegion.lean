import Reservations.SmallBudget

/-!
# Small-parent regional prices and the cancellation of the 1.1 scaling
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Score
set_option maxHeartbeats 1450000
set_option maxRecDepth 4096

def earlyRate (mix : Bool) :=
  if mix then (0.9661:ℝ)*(Column.r0:ℝ) else (Column.rH:ℝ)
def earlyPrice (E : ℝ) := φ*E-s0*min E (Column.y0:ℝ)

theorem early_rate (mix : Bool) {E : ℝ} (h : 0 ≤ E) (a : E ≤ 0.020) :
    1 ≤ Score.scale (earlyRate mix/1.1) E := by
  rw [Score.scale,le_div_iff₀ (by linarith)]
  cases mix <;> norm_num [earlyRate,Column.r0,Column.rH] <;> linarith

theorem fee_nn (mix : Bool) {z u : ℝ} (a : z ≤ 1) (b : 0 ≤ u) : 0 ≤ fee mix z u := by
  have h : 0 ≤ s0 := by norm_num [s0,φ]
  have c : 0 ≤ (Column.toll:ℝ) := by norm_num [Column.toll]
  have f : 0 ≤ (Column.fixed:ℝ) := by norm_num [Column.fixed]
  have z0 := sub_nonneg.mpr a
  unfold fee
  split_ifs <;> positivity

theorem small_le (mix : Bool) (z : ℝ) : smallWeight mix z ≤ z := by
  cases mix
  · exact Stage.price_le .ordinary _
  · exact Stage.price_le .combined _

theorem small_price (mix : Bool) {A E ξ Q D : ℝ} (e0 : 0 ≤ E) (e1 : E ≤ 0.020)
    (ha : A ≤ 2+E) (hξ : ξ ≤ E/2) (hq : 0 ≤ Q) (hd : 0 ≤ D)
    (h : (1-E/2)*(A-ξ-(s0*max 0 (E-Column.y0)+D))/(2+E-ξ) ≤
      3/4*(1.1*smallRate mix)*Q) :
    A ≤ 3/4*smallRate mix*earlyRate mix*Q+earlyPrice E+D := by
  have r : 0 ≤ earlyRate mix/1.1 := by cases mix <;> norm_num [earlyRate,Column.r0,Column.rH]
  have c : 0 ≤ smallRate mix := le_trans (by norm_num) (small_bounds mix).1
  have p : 0 ≤ s0 := by norm_num [s0,φ]
  have ss := Score.substitute e0 (by linarith only [e1]) hξ ha
    (add_nonneg (mul_nonneg p (le_max_left _ _)) hd) h _ r
  rw [show earlyRate mix/1.1*(3/4*(1.1*smallRate mix)*Q) =
    3/4*smallRate mix*earlyRate mix*Q by ring,← sub_sub] at ss
  have t : 0 ≤ earlyRate mix := by cases mix <;> norm_num [earlyRate,Column.r0,Column.rH]
  have z := Score.spend_full (early_rate mix e0 e1) (by positivity) ss
  have eq : E-max 0 (E-Column.y0) = min E (Column.y0:ℝ) := clip_eq _ _
  unfold earlyPrice
  rw [← eq]
  unfold s0 at z ⊢
  linarith only [z]

theorem small_sum (mix : Bool) {I : Type} (S : Finset I) (z u v m Y : I → ℝ)
    {E ξ θ : ℝ} (e0 : 0 ≤ E) (e1 : E ≤ 0.020)
    (ht : 1-E/2 ≤ θ) (hξ : ξ ≤ E/2)
    (hb : ∑ i ∈ S, z i ≤ 2+E) (hξ' : ∑ i ∈ S, (z i-m i) ≤ ξ)
    (hz : ∀ i ∈ S, z i ≤ 1) (hm : ∀ i ∈ S, 0 ≤ m i ∧ m i ≤ z i)
    (hu : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ (Column.y:ℝ))
    (hv : ∀ i ∈ S, 0 ≤ v i ∧ 2*v i ≤ E) (total : ∑ i ∈ S, v i ≤ E)
    (hy : ∀ i ∈ S, 0 ≤ Y i)
    (h : ∀ i ∈ S, 0 < z i → Payoff mix (smallPenalty mix) (z i) (v i+u i/2) (Y i)) :
    (∑ i ∈ S, smallWeight mix (z i)) ≤
      3/4*smallRate mix*earlyRate mix*Score.regional (2+E-ξ) θ S m Y+
      earlyPrice E + ∑ i ∈ S, fee mix (z i) (u i) := by
  let d := fun i => s0*shifted (v i)+fee mix (z i) (u i)
  let C := 3/4*(1.1*smallRate mix)
  have sp : 0 ≤ s0 := by norm_num [s0,φ]
  have θ0 : 0 ≤ θ := by linarith only [e1,ht]
  have pp : 0 < 2+E-ξ := by linarith only [e0,hξ]
  have cn : 0 ≤ C := by
    have k : 0 ≤ smallRate mix := le_trans (by norm_num) (small_bounds mix).1
    unfold C; positivity
  have fn (i) (hi : i ∈ S) := fee_nn mix (hz i hi) (hu i hi).1
  have dn (i) (hi : i ∈ S) : 0 ≤ d i :=
    add_nonneg (mul_nonneg sp (shifted_bounds (hv i hi).1).1) (fn i hi)
  have sm (i) (hi : i ∈ S) := small_le mix (z i)
  have point (i) (hi : i ∈ S) :
      smallWeight mix (z i)+z i*0-d i ≤ C*z i*Y i := by
    rw [mul_zero,add_zero]
    rcases ((hm i hi).1.trans (hm i hi).2).eq_or_lt with eq|lt
    · rw [show C*z i*Y i = 0 by rw [← eq,mul_zero,zero_mul]]
      exact sub_nonpos.mpr ((sm i hi).trans (eq.ge.trans (dn i hi)))
    unfold d C
    rw [← sub_sub]
    exact small_child mix lt (hz i hi) (hu i hi).1 (hu i hi).2 (hv i hi).1
      (hv i hi).2 e1 (h i hi lt) (hy i hi)
  have hq := Score.weight_sum S m z (fun i => smallWeight mix (z i)) d (fun _ => 0) Y C ξ
    (fun i hi => (hm i hi).1) (fun i hi => (hm i hi).2) sm dn point hξ'
  simp only [d,sum_add_distrib,← mul_sum,mul_zero,sum_const_zero,add_zero] at hq
  have ny : 0 ≤ ∑ i ∈ S, m i*Y i :=
    sum_nonneg fun i hi => mul_nonneg (hm i hi).1 (hy i hi)
  apply small_price mix e0 e1 ((sum_le_sum sm).trans hb) hξ
    (mul_nonneg (div_nonneg θ0 pp.le) ny) (sum_nonneg fn)
  apply Score.quotient pp ht (by linarith only [e1]) (mul_nonneg (mul_nonneg cn θ0) ny)
  linarith only [hq,mul_le_mul_of_nonneg_left (shifted_total S v hv total) sp]

end Reservations.Exterior.Controls.Region
