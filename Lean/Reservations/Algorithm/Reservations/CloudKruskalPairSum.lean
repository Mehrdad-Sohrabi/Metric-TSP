import Reservations.CloudKruskalMate

/-! # Charging two links per omission

The first links are all different. A second link may pay for several
omissions at the same terminal, in which case we need only one of them.
This counting inequality simultaneously pays for the incidences and
their premium, without rounding either factor.
-/
noncomputable section
namespace Reservations.Paths.Search
open Finset Classical
set_option maxHeartbeats 3000000

theorem pair_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : Finset α} {K : Finset β} (a b : α → β) (w : β → ℝ) (g : α → ℝ)
    {c : ℝ} (hn : 0 ≤ c) (hmax : ∀ e ∈ K, w e ≤ c) (nonempty : F.Nonempty)
    (ha : ∀ p ∈ F, a p ∈ K) (hb : ∀ p ∈ F, b p ∈ K)
    (inj : Set.InjOn a (↑F : Set α)) (apart : ∀ p ∈ F, ∀ q ∈ F, a p ≠ b q)
    (wa : ∀ p ∈ F, w (a p) ≤ g p) (wb : ∀ p ∈ F, w (b p) ≤ g p)
    (nn : ∀ p ∈ F, 0 ≤ g p) :
    (∑ e ∈ K, w e) + 2*c*((F.card:ℝ)+1) ≤
      2*c*(K.card:ℝ) + 2*(∑ p ∈ F, g p) := by
  obtain ⟨q,hq⟩ := nonempty
  let R := insert (b q) (F.image a)
  have notin : b q ∉ F.image a := by
    intro h
    obtain ⟨p,hp,eq⟩ := mem_image.mp h
    exact apart p hp q hq eq
  have sub : R ⊆ K := insert_subset (hb q hq) (image_subset_iff.mpr ha)
  have step : (∑ e ∈ R, w e) ≤ 2*(∑ p ∈ F, g p) := by
    unfold R
    rw [sum_insert notin,sum_image inj,two_mul]
    exact add_le_add ((wb q hq).trans (single_le_sum nn hq)) (sum_le_sum wa)
  have upper : (∑ e ∈ K \ R, w e) ≤ 2*c*((K \ R).card:ℝ) := by
    have h := sum_le_sum (s:=K \ R) fun e he => hmax e (mem_sdiff.mp he).1
    rw [sum_const,nsmul_eq_mul,mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hn]) (Nat.cast_nonneg _))
  have cnt : (↑(K \ R).card:ℝ) + ((F.card:ℝ)+1) = K.card := by
    have h := card_sdiff_add_card_eq_card sub
    have size : R.card = F.card + 1 := by
      unfold R
      rw [card_insert_of_notMem notin,card_image_of_injOn inj]
    rw [size] at h
    exact_mod_cast h
  linarith only [step,upper,sum_sdiff sub (f:=w),congrArg (fun r : ℝ => 2*c*r) cnt]

end Reservations.Paths.Search
#print axioms Reservations.Paths.Search.pair_sum
