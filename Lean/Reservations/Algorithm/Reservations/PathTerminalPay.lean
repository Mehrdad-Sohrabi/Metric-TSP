import Reservations.PathTerminalCharges

/-! # Covering each private terminal using its actual block and exposure -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Exposure
variable {A B C D : Finset (Piece n)} {s t : Step n}

def rankExcess (U : Piece n) :=
  if U ∈ q.joints then max 0 (2 * leafAllowance x U - q.loss U)
  else if cutSum x U - 2 ≤ Incidence.paperPolicy.y then
    if U ∈ q.other ∧ q.loss U ≤ thresholdQ then (cutSum x U - 2)/(2*thresholdQ) else 0
  else max 0 (1-q.loss U)

def rankBudget (U : Piece n) :=
  q.loss U + q.exposedFee U + q.rankExcess U + q.otherFee U / oddsQ +
    q.markFee U + q.endpointFee U / (2 * thresholdQ)

theorem theta_twice : 0 < 2*thresholdQ := mul_pos (by norm_num) theta_pos

theorem rankExcess_nn (hx : x ∈ subtourLP n) (hu : U ∈ q.final) :
    0 ≤ q.rankExcess U := by
  rw [rankExcess]
  split
  · exact le_max_left _ _
  split
  · exact ite_nonneg (div_nonneg (R.child_excess hx (q.final_sub hu)) theta_twice.le) le_rfl
  exact le_max_left _ _

theorem basic_budget (U) :
    q.loss U + q.exposedFee U + q.rankExcess U + q.otherFee U / oddsQ ≤ q.rankBudget U := by
  exact (le_add_of_nonneg_right (q.markFee_nn U)).trans (le_add_of_nonneg_right
    (div_nonneg (q.endpointFee_nn U) theta_twice.le))

theorem loss_coverage (hx : x ∈ subtourLP n) (U) :
    q.loss U + q.exposedFee U + q.rankExcess U ≤ q.rankBudget U :=
  (le_add_of_nonneg_right (div_nonneg (q.otherFee_nn hx U) oddsQ_pos.le)).trans
    (q.basic_budget _)

theorem triple_payment (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J \ q.joints) (ho : U ∈ q.other) (hl : q.loss U ≤ thresholdQ) :
    1 ≤ q.rankBudget U := by
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  have hh := (mem_filter.mp (mem_sdiff.mp ho).1).2.2.2.2.1
  have hd : 3 ≤ (usable R.graph J U).card := by
    have h := (mem_filter.mp hj).2.two hu
    by_contra! bad
    obtain ⟨hc,h'⟩ := mem_sdiff.mp ho
    obtain ⟨hb,hj⟩ := mem_filter.mp hj
    exact h' (mem_filter.mpr ⟨hc,hl,J,hb,hj,hu,by omega⟩)
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq hd
  have hm := q.positive_mark_le hx hq hj hu ho hl ha hc
  have he := div_le_div_of_nonneg_right (q.triple_surcharge hj hu ho hl ha) theta_twice.le
  have h₁ : q.loss U + q.loss U/oddsQ = 2*q.loss U/(2*thresholdQ) := by
    have hp : 0 < thresholdQ := theta_pos
    have hn : 0 < 1-thresholdQ := sub_pos.mpr Incidence.paperPolicy.theta_lt
    rw [oddsQ,Incidence.odds]
    field_simp
    ring
  rw [rankBudget,rankExcess,ite_eq_right hn,ite_eq_left hh,ite_eq_left (And.intro ho hl),
    otherFee,ite_eq_left ho,Incidence.tau_small Incidence.paperPolicy.theta_lt hl]
  rw [mark] at hm
  change 1 - (2*q.loss U+(cutSum x U-2)+(∑ V ∈ A, surcharge x V))/(2*thresholdQ) ≤ _ at hm
  rw [add_div,add_div] at hm
  linarith only [hm,he,h₁,q.exposedFee_nn U]

theorem private_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J \ q.joints) (ho : U ∉ q.ordinary) : 1 ≤ q.rankBudget U := by
  have hv := q.blocks.sub _ (mem_filter.mp hj).1 (mem_sdiff.mp hu).1
  have h₁ := q.loss_coverage hx U
  have h₂ := q.rankExcess_nn hx hv
  have h₃ := q.exposedFee_nn U
  rcases le_or_gt 1 (q.loss U) with h|h
  · linarith only [h,h₁,h₂,h₃]
  by_cases ha : ∃ a, q.Safe U a
  · by_cases he : cutSum x U - 2 ≤ Incidence.paperPolicy.y
    · have hf : U ∈ q.other := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv,
        ⟨J,(mem_filter.mp hj).1,(mem_filter.mp hj).2,(mem_sdiff.mp hu).1⟩,
        q.private_connected hj hu,ha,he,h⟩,ho⟩
      rcases le_or_gt (q.loss U) thresholdQ with hl|hl
      · exact q.triple_payment hx hq hj hu hf hl
      have hb := q.basic_budget U
      rw [otherFee,ite_eq_left hf,Incidence.tau_large Incidence.paperPolicy.theta_lt hl.le,
        show Incidence.odds thresholdQ = oddsQ from rfl,mul_div_cancel_left₀ _ oddsQ_pos.ne'] at hb
      linarith only [hb,h₂,h₃]
    rw [rankExcess,ite_eq_right (mem_sdiff.mp hu).2,ite_eq_right he] at h₁
    linarith only [h₁,h₃,le_max_right 0 (1-q.loss U)]
  have hz : q.isolatedByRemoval U := ⟨⟨J,hj,hu⟩,ha⟩
  rw [exposedFee,ite_eq_left hz] at h₁
  linarith only [h₁,h₂,le_max_right 0 (1-q.loss U)]

theorem budget_pays (hx : x ∈ subtourLP n) (hq : q.Full) : q.Pays q.rankBudget := by
  refine ⟨fun U hu => ?_,fun _ hj _ hu ho => q.private_paid hx hq hj hu ho,fun U hu => ?_⟩
  · linarith only [q.loss_coverage hx U,q.rankExcess_nn hx hu,q.exposedFee_nn U]
  have h := q.loss_coverage hx U
  rw [rankExcess,ite_eq_left hu] at h
  linarith only [h,q.exposedFee_nn U,le_max_right 0 (2*leafAllowance x U-q.loss U)]

end Reservations.Bands.Region.Schedule
