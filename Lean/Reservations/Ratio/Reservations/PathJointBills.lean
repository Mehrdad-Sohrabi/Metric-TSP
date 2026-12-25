import Reservations.PathLeafStar
import Reservations.PathArticulationPrice

/-!
# Lemma 6.2, summing the block count

A joint pays its billed leaves and the full V_a allowance together.
At most one unit per billed leaf is used, with the sharper leaf
payment on the first. A component made entirely of billed leaves
uses the separate star cut.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Exposure
open BlockTrees
set_option maxHeartbeats 2300000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U : Piece n} {J : Finset (Piece n)}

theorem bill_complex_count (hx : x ∈ subtourLP n) (hq : q.Full) (U) :
    (q.bills U).card + (q.complexAt U).card ≤ q.frequency U := by
  have hd : Disjoint (q.bills U) (q.complexAt U) :=
    disjoint_left.mpr fun _ hb hc => q.bill_not_complex hx hq hb (mem_filter.mp hc).2
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem fees_first (hx : x ∈ subtourLP n) (hn : (q.bills U).Nonempty) :
    q.fee U ≤ ((q.bills U).card:ℝ) - 1 + leafAllowance x U := by
  obtain ⟨J,hj⟩ := hn
  have hh : q.privateSum J ≤ (∑ B ∈ q.bills U, q.privateSum B) :=
    single_le_sum (fun B hb => q.privateSum_nn hx
      (q.member_iff.mp (mem_filter.mp hb).1).1) hj
  rw [fee,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith only [q.bill_limit hx hj,hh]

theorem joint_payment (hx : x ∈ subtourLP n) (hq : q.Full) (hc : q.NeedsCut)
    (hu : U ∈ q.joints) :
    q.fee U + q.drawVa U / (Column.R:ℝ) ≤ (q.frequency U:ℝ) - 2 + q.incidenceFunds U := by
  have hd := q.bill_complex_count hx hq U
  have ht := (mem_filter.mp hu).2
  have hi : ((q.bills U).card:ℝ) + (q.complexAt U).card ≤ q.frequency U :=
    by exact_mod_cast hd
  by_cases h : 2 ≤ (q.complexAt U).card
  · rcases (q.bills U).eq_empty_or_nonempty with he|hn
    · rw [fee,he,sum_empty,zero_add]
      have hh : ((q.complexAt U).card:ℝ) ≤ q.frequency U := by exact_mod_cast
        (show (q.complexAt U).card ≤ q.frequency U by omega)
      linarith only [q.drawVa_limit hx hu h,hh]
    have hh : (2:ℝ) ≤ (q.complexAt U).card := by exact_mod_cast h
    linarith only [q.fees_first hx hn,q.drawVa_half h,q.funds_joint hx hu,hi,hh]
  rw [show q.drawVa U = 0 from ite_eq_right h,zero_div,add_zero]
  by_cases he : q.bills U = q.memberOf U
  · exact q.star_paid hx hq hc hu he
  have hs : q.bills U ⊂ q.memberOf U := ssubset_iff_of_subset
    (filter_subset _ _) |>.mpr (by
      by_contra! hb
      exact he (Subset.antisymm (filter_subset _ _) (fun J hj => hb J hj)))
  have hh : ((q.bills U).card:ℝ) + 1 ≤ q.frequency U := by
    exact_mod_cast (card_lt_card hs)
  rcases (q.bills U).eq_empty_or_nonempty with hz|hn
  · rw [fee,hz,sum_empty]
    have h₂ : (2:ℝ) ≤ q.frequency U := by exact_mod_cast ht
    linarith only [h₂,q.funds_nn hx (mem_filter.mp hu).1]
  linarith only [hh,q.fees_first hx hn,q.funds_joint hx hu]

theorem slot_all (hx : x ∈ subtourLP n) (hq : q.Full) (hc : q.NeedsCut)
    (hu : U ∈ q.final) :
    (q.frequency U:ℝ) * q.incidenceSlot U + q.fee U + q.drawVa U / (Column.R:ℝ) ≤
      q.incidenceFunds U + 2*((q.frequency U:ℝ)-1) := by
  by_cases hj : U ∈ q.joints
  · rw [incidenceSlot,ite_eq_left hj,mul_one]
    linarith only [q.joint_payment hx hq hc hj]
  have he : q.bills U = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => hj (q.bill_joint h)
  rw [incidenceSlot,ite_eq_right hj,fee,he,sum_empty,q.drawVa_zero hj hu,zero_div]
  have hh : ¬ 2 ≤ q.frequency U := fun h => hj (mem_filter.mpr ⟨hu,h⟩)
  rcases (by omega : q.frequency U = 0 ∨ q.frequency U = 1) with hz|hz
  · rw [hz,Nat.cast_zero]
    linarith only [q.funds_absent hx hu hz]
  rw [hz,Nat.cast_one]
  linarith

theorem block_count_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hc : q.NeedsCut) :
    q.terminalRank + q.QC + 2*(q.pieces.card:ℝ) + q.localVa / (Column.R:ℝ) ≤
      ∑ U ∈ q.final, q.incidenceFunds U := by
  have h₁ := sum_le_sum (s := q.blocks.blocks) fun _ hj => q.slot_payment hx hq hc hj
  have h₂ := sum_le_sum (s := q.final) fun _ hu => q.slot_all hx hq hc hu
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,q.rank_all,q.hard_total,
    sum_add_distrib,q.frequency_sum,q.fee_total] at h₁
  rw [sum_add_distrib,sum_add_distrib,← sum_div,sum_add_distrib,← mul_sum,q.rank_frequencies] at h₂
  rw [localVa]
  linarith only [h₁,h₂]

theorem complete_count (hx : x ∈ subtourLP n) (hq : q.Full) :
    q.terminalRank + q.QC + 2*q.creation + q.localVa / (Column.R:ℝ) ≤
      q.D + ∑ U ∈ q.final, (q.incidenceFunds U - q.loss U) := by
  by_cases hc : q.NeedsCut
  · rw [sum_sub_distrib,creation]
    linarith only [q.block_count_paid hx hq hc,q.piece_count,
      show (∑ U ∈ q.final, q.loss U)-2 ≤ q.D from le_max_left _ _]
  have hp : R.P = univ := by_contra fun h => hc (.inl h)
  have hn : ¬q.HasComplex := fun h => hc (.inr h)
  obtain ⟨ht,hq⟩ := q.no_complex hn
  have hv : q.localVa = 0 := by
    refine sum_eq_zero fun U _ => ?_
    have he : q.complexAt U = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun J h => hn ⟨J,(mem_filter.mp h).2⟩)
    rw [drawVa,he,card_empty,ite_eq_right (by decide : ¬2 ≤ (0:ℕ))]
  rw [ht,hq,zero_add,zero_add,hv,zero_div,add_zero,creation]
  refine le_add_of_le_of_nonneg (by linarith only [q.components hx]) (sum_nonneg fun U hu => ?_)
  apply sub_nonneg.mpr
  by_cases ho : U ∈ q.ordinary
  · exact q.funds_ordinary hx ho
  have hb : R.outer U = 0 := by simp [outer,hp,pairSum]
  have h := q.funds_floor hx ho
  rw [netArt] at h
  linarith only [h,hb,q.reserves_fit hx hu,q.allowance_nn hx hu,q.witnessPay_nn U]

end Reservations.Bands.Region.Schedule
