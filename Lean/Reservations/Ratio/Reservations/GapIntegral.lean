import Reservations.Unused

/-! # Integrating unchanged cells exactly, including formation at zero -/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Grid Column
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    (P : Schedules d hx) {T : Labels n} {t : ℝ} {U : Piece n}

theorem at_origin (d : Bands c x) (ht : 0 ≤ t) :
    d.compress (basePrice d.u t) = scale*basePrice d.u t ∧
    d.compress ((mu:ℝ)*basePrice d.u t) = scale*((mu:ℝ)*basePrice d.u t) := by
  rcases ht.eq_or_lt with h|h
  · simp [← h,basePrice,d.compress_zero]
  obtain ⟨j,ej,_,_⟩ := predecessor h (shift_ok d)
  have he : basePrice d.u t = d.s j := by
    rw [basePrice,ej,Bands.s,Bands.factor,mul_comm]
  rw [he,← Bands.factor,← d.succ,d.compress_at,d.compress_at]
  exact ⟨rfl,rfl⟩

theorem elapsed (d : Bands c x) (hc : IsMetric c) (hm : U ∈ members c) :
    d.compress (arrival hc d.u U) - d.compress ((mu:ℝ)*birth hc d.u U) =
      (ds:ℝ)*skipped hc d.u U := by
  obtain ⟨nn,le⟩ := bounds hc hm
  rw [skipped,arrival,birth]
  split_ifs
  · rw [(at_origin d (nn.trans le)).1,(at_origin d nn).2]
    norm_num [scale,ds,rho,Column.u]
    ring
  · simp [d.compress_zero]

def complete (hc : IsMetric c) := P.points ∪
  ((members c).image (arrival hc d.u) ∪ (members c).image fun U => (mu:ℝ)*birth hc d.u U)

theorem complete_nn (hc : IsMetric c) : ∀ t ∈ P.complete hc, 0 ≤ t := by
  intro t ht
  rcases mem_union.mp ht with h|h
  · exact P.nonneg_points hc _ h
  rcases mem_union.mp h with h|h
  · obtain ⟨U,hu,rfl⟩ := mem_image.mp h
    exact (prices_nn hc (shift_ok d) hu).1
  · obtain ⟨U,hu,rfl⟩ := mem_image.mp h
    exact mul_nonneg (by linarith [mu_gt]) (prices_nn hc (shift_ok d) hu).2.1

theorem integrated_clear (hc : IsMetric c) {w : ℝ → ℝ}
    (hs : ∀ s ∈ P.complete hc,
    (∑ t ∈ P.complete hc, if t ≤ s then w t else 0) = d.compress s)
    (f : Piece n → ℝ) :
    (∑ t ∈ P.complete hc, w t * ∑ U ∈ unchanged d hc t, f U) =
    (ds:ℝ) * ∑ U ∈ members c, skipped hc d.u U * f U := by
  simp only [unchanged,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U hu => ?_
  have hl : (mu:ℝ)*birth hc d.u U ∈ P.complete hc :=
    mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hu))
  have hr : arrival hc d.u U ∈ P.complete hc :=
    mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hu))
  have le : (mu:ℝ)*birth hc d.u U ≤ arrival hc d.u U := by
    have H := (prices_nn hc (shift_ok d) hu).2.2.1
    have r : 0 < (rho:ℝ) := by norm_num [rho]
    rw [skipped,le_div_iff₀ r,zero_mul] at H
    exact sub_nonneg.mp H
  rw [← mul_assoc,← elapsed d hc hu,← d.layer_interval hs hl hr le,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  split <;> simp

end Reservations.Bands.Schedules
