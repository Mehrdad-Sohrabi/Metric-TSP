import Reservations.RegionalFamily

/-!
# Absorbing the mixed incoming charges into unused exterior mass
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset
set_option maxHeartbeats 1350000

def cutoff := Score.threshold (Column.r0:ℝ)

theorem cutoff_bounds : (Column.y:ℝ) ≤ cutoff ∧ cutoff ≤ 0.283 ∧
    pivot = ((Column.y:ℝ)+cutoff)/2 := by
  norm_num [cutoff,Score.threshold,Column.r0,Column.y,pivot]

theorem toll_gap {z : ℝ} (_hz : 0 ≤ z) (_hz' : z ≤ 1) :
    charge true z ≤ 0.29*(z-ω .mixed z) := by
  have q : ω .mixed z ≤ z := price_le .combined z
  simp only [charge,chargeL,ite_true]
  split_ifs with a d
  · linarith
  · have h : τ z ≤ (1-z)*bStar := min_le_right _ _
    have g := min_le_left z (1-z)
    have u : 0 ≤ splitWeight := by norm_num [splitWeight]
    have v : 0 ≤ 1-splitWeight := by norm_num [splitWeight]
    have k : ω .mixed z ≤ splitWeight*((1-z)*bStar)+(1-splitWeight)*z :=
      add_le_add (mul_le_mul_of_nonneg_left h u) (mul_le_mul_of_nonneg_left g v)
    unfold splitWeight bStar at k
    linarith only [a,k]
  · linarith

theorem lossJ_each {E z u v : ℝ} (he : cutoff ≤ E)
    (hu : u ≤ (Column.y:ℝ)) (hv : 2*v ≤ E) :
    lossJ .combined z (v+u/2) ≤ (z-ω .mixed z)*(E-cutoff)/2 := by
  have h : max 0 (v+u/2-pivot) ≤ (E-cutoff)/2 :=
    max_le (by linarith only [he]) (by linarith only [hu,hv,cutoff_bounds.2.2])
  have g := mul_le_mul_of_nonneg_left h (j_nonneg z)
  simp only [lossJ,mix,ite_true]
  simp only [chargeJ,ite_true] at g ⊢
  linarith only [g]

theorem lossL_each {E z : ℝ} (he : cutoff ≤ E) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    lossL .combined z E ≤ 0.29*(E-cutoff)*(z-ω .mixed z) := by
  have e : max 0 (E-0.31) ≤ E-cutoff :=
    max_le (by linarith only [he]) (by linarith only [cutoff_bounds.2.1])
  have d := mul_le_mul (toll_gap hz hz') e (le_max_left _ _) (by
    linarith only [(charge_bounds true z).1,toll_gap hz hz'])
  unfold lossL mix
  linarith only [d]

theorem charges {I : Type} (S : Finset I) (z u v : I → ℝ) {E : ℝ}
    (he : cutoff ≤ E) (hz : ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ 1)
    (hu : ∀ i ∈ S, u i ≤ (Column.y:ℝ)) (hv : ∀ i ∈ S, 2*v i ≤ E)
    (hm : ∑ i ∈ S, z i ≤ 2+E) :
    let A := ∑ i ∈ S, ω .mixed (z i)
    A ≤ 2+E ∧
    ∑ i ∈ S, lossJ .combined (z i) (v i+u i/2) ≤ (2+E-A)*(E-cutoff)/2 ∧
    ∑ i ∈ S, lossL .combined (z i) E ≤ 0.29*(E-cutoff)*(2+E-A) := by
  intro A
  have r : ∑ i ∈ S, (z i-ω .mixed (z i)) ≤ 2+E-A := by
    rw [sum_sub_distrib]
    exact sub_le_sub_right hm _
  have j := sum_le_sum (s:=S) fun i hi =>
    lossJ_each (z:=z i) he (hu i hi) (hv i hi)
  have l := sum_le_sum (s:=S) fun i hi =>
    lossL_each he (hz i hi).1 (hz i hi).2
  rw [← sum_div,← sum_mul] at j
  rw [← mul_sum] at l
  exact ⟨(sum_le_sum (s:=S) (fun i _ => price_le .combined (z i))).trans hm,
    j.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right r (sub_nonneg.mpr he))
      (by norm_num)),
    l.trans (mul_le_mul_of_nonneg_left r (mul_nonneg (by norm_num) (sub_nonneg.mpr he)))⟩

theorem absorb {I : Type} (S : Finset I) (z u v : I → ℝ) {E : ℝ}
    (he : cutoff ≤ E) (he' : E ≤ 0.4) (hz : ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ 1)
    (hu : ∀ i ∈ S, u i ≤ (Column.y:ℝ)) (hv : ∀ i ∈ S, 2*v i ≤ E)
    (hm : ∑ i ∈ S, z i ≤ 2+E) :
    let A := ∑ i ∈ S, ω .mixed (z i)
    let J := ∑ i ∈ S, lossJ .combined (z i) (v i+u i/2)
    let L := ∑ i ∈ S, lossL .combined (z i) E
    let R := Score.scale (Column.r0:ℝ) E
    R*(J+L) ≤ (1-R)*(2+E-A) := by
  have c : 0.28 ≤ cutoff := by norm_num [cutoff,Score.threshold,Column.r0]
  obtain ⟨ha,hj,hl⟩ := charges S z u v he hz hu hv hm
  exact Score.mixed_offset (by norm_num [Column.r0]) (c.trans he) he' he ha hj hl

end Reservations.Exterior.Controls.Region.Stage
