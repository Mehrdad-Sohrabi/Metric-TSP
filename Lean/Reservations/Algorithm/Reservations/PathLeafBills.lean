import Reservations.PathIncidenceFunds
import Reservations.PathStarCuts

/-!
# Lemma 6.2, block payments and underfunded leaves

A leaf is billed to its attachment only if its private vertices have less
than a unit. In that case every private child still supplies its complete
missing incidence. Complex blocks never generate this bill.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Exposure
open BlockTrees
set_option maxHeartbeats 2500000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n} {J : Finset (Piece n)}

def privateSum (J : Finset (Piece n)) := ∑ V ∈ J \ q.joints, q.incidenceFunds V
def bills (U : Piece n) := (q.memberOf U).filter fun J =>
  J ∩ q.joints = {U} ∧ q.privateSum J < 1
def fee (U : Piece n) := ∑ J ∈ q.bills U, (1 - q.privateSum J)
def billAt (J : Finset (Piece n)) :=
  ∑ U ∈ q.final, if J ∈ q.bills U then 1 - q.privateSum J else 0

theorem privateSum_nn (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) :
    0 ≤ q.privateSum J :=
  sum_nonneg fun _ hu => q.funds_nn hx (q.blocks.sub _ hj (mem_sdiff.mp hu).1)

theorem private_loss (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks)
    (hu : U ∈ J \ q.joints) (hs : q.privateSum J < 1) :
    q.loss U ≤ q.incidenceFunds U := by
  have h : q.incidenceFunds U ≤ q.privateSum J := single_le_sum
    (fun V hv => q.funds_nn hx (q.blocks.sub _ hj (mem_sdiff.mp hv).1)) hu
  exact (q.funds_private hx hj hu).resolve_right (fun hh => hs.not_ge
    ((le_add_of_nonneg_right (q.leaf_nn hx (q.blocks.sub _ hj (mem_sdiff.mp hu).1))).trans
      (hh.trans h)))

theorem isolated_paid (hx : x ∈ subtourLP n) (hc : q.NeedsCut)
    (hj : J ∈ q.blocks.blocks) (hn : ¬ (J ∈ q.cyclic ∧ q.complex J))
    (hz : J ∩ q.joints = ∅) : 2 ≤ q.privateSum J := by
  have h := q.isolated_lower hx hc hj hn
  have he : J \ q.joints = J := sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr hz)
  have hp (V) (hv : V ∈ J) : V ∈ J \ q.joints := he.symm ▸ hv
  rw [privateSum,he]
  by_cases hv : ∀ V ∈ J, q.loss V ≤ q.incidenceFunds V
  · rw [q.private_all hj hz] at h
    exact h.trans (sum_le_sum hv)
  push Not at hv
  obtain ⟨U,hu,hl⟩ := hv
  have hU := (q.funds_private hx hj (hp U hu)).resolve_left hl.not_ge
  rw [← add_sum_erase _ _ hu]
  have ht := q.less_one_lower hx (q.blocks.sub _ hj) hu (q.blocks.size_two hj) h
  have hb := q.leaf_nn hx (q.blocks.sub _ hj hu)
  by_cases hall : ∀ V ∈ J.erase U, q.loss V ≤ q.incidenceFunds V
  · have hh := sum_le_sum (s := J.erase U) (f := q.exposureAt J) (g := q.incidenceFunds)
      (fun V hv => (q.exposure_private hj (hp V (mem_erase.mp hv).2)).trans_le (hall V hv))
    linarith only [ht,hh,hU]
  push Not at hall
  obtain ⟨V,hv,hw⟩ := hall
  have hV := (q.funds_private hx hj (hp V (mem_erase.mp hv).2)).resolve_left hw.not_ge
  have h' := single_le_sum (s := J.erase U) (f := q.incidenceFunds)
    (fun W hw => q.funds_nn hx (q.blocks.sub _ hj (mem_erase.mp hw).2)) hv
  linarith only [h',hV,hU,hb,q.leaf_nn hx (q.blocks.sub _ hj (mem_erase.mp hv).2)]

theorem bill_joint (hb : J ∈ q.bills U) : U ∈ q.joints := by
  have h : U ∈ J ∩ q.joints := by rw [(mem_filter.mp hb).2.1]; exact mem_singleton_self _
  exact (mem_inter.mp h).2

theorem bill_not_complex (hx : x ∈ subtourLP n) (hq : q.Full) (hb : J ∈ q.bills U) :
    ¬ (J ∈ q.cyclic ∧ q.complex J) := by
  rintro ⟨hj,hc⟩
  obtain ⟨hm,he,hl⟩ := mem_filter.mp hb
  have hs : (q.terminals J).card ≤ 1 := by
    refine (card_le_card (t := ({U} : Finset _)) ?_).trans (by simp)
    intro V hv
    obtain ⟨hv,ho⟩ := mem_sdiff.mp hv
    by_cases hh : V ∈ q.joints
    · rw [← he]
      exact mem_inter.mpr ⟨hv,hh⟩
    have hp := mem_sdiff.mpr ⟨hv,hh⟩
    have hf := q.blocks.sub _ (mem_filter.mp hj).1
    have h : q.incidenceFunds V ≤ q.privateSum J := single_le_sum
      (fun W hw => q.funds_nn hx (hf (mem_sdiff.mp hw).1)) hp
    exact (hl.not_ge ((q.funds_terminal hx hq hj hp ho).trans h)).elim
  have := q.complexity hc
  omega

theorem bill_limit (hx : x ∈ subtourLP n) (hb : J ∈ q.bills U) :
    1-q.privateSum J ≤ leafAllowance x U := by
  obtain ⟨hm,he,hl⟩ := mem_filter.mp hb
  have hj := (q.member_iff.mp hm).1
  have hs : (∑ V ∈ J \ q.joints, q.loss V) ≤ q.privateSum J :=
    sum_le_sum fun _ hv => q.private_loss hx hj hv hl
  linarith only [hs,q.leaf_lower hx hj he]

theorem fee_total : (∑ J ∈ q.blocks.blocks, q.billAt J) = ∑ U ∈ q.final, q.fee U := by
  rw [show (∑ J ∈ q.blocks.blocks, q.billAt J) = _ from sum_comm
    (s := q.blocks.blocks) (t := q.final)
    (f := fun J U => if J ∈ q.bills U then (1:ℝ)-q.privateSum J else 0)]
  refine sum_congr rfl fun U _ => ?_
  have hi : q.bills U ⊆ q.blocks.blocks := (filter_subset _ _).trans (filter_subset _ _)
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi,fee]

theorem billAt_nn (J) : 0 ≤ q.billAt J := by
  refine sum_nonneg fun U _ => ?_
  split
  next h => exact sub_nonneg.mpr (mem_filter.mp h).2.2.le
  exact le_rfl

theorem billAt_le (hb : J ∈ q.bills U) : 1 - q.privateSum J ≤ q.billAt J := by
  have hu := (mem_filter.mp (q.bill_joint hb)).1
  have h : (if J ∈ q.bills U then 1-q.privateSum J else 0) ≤ q.billAt J := by
    refine single_le_sum (s := q.final) (f := fun V => if J ∈ q.bills V then 1-q.privateSum J else 0) ?_ hu
    intro V _
    split
    next h => exact sub_nonneg.mpr (mem_filter.mp h).2.2.le
    exact le_rfl
  rwa [ite_eq_left hb] at h

def incidenceSlot (U : Piece n) := if U ∈ q.joints then 1 else q.incidenceFunds U

theorem slot_split (J) :
    (∑ U ∈ J, q.incidenceSlot U) = ((J ∩ q.joints).card:ℝ) + q.privateSum J := by
  rw [← sum_inter_add_sum_sdiff J q.joints]
  congr 1
  · rw [← mul_one ((J ∩ q.joints).card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun U hu => ite_eq_left (mem_inter.mp hu).2
  exact sum_congr rfl fun U hu => ite_eq_right (mem_sdiff.mp hu).2

theorem complex_paid (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ∈ q.cyclic) (hh : q.complex J) :
    rankCost q J + q.hardLoss J + 2 ≤ ∑ U ∈ J, q.incidenceSlot U := by
  have hb := (mem_filter.mp hj).1
  have hf := q.blocks.sub _ hb
  have hm : q.hardLoss J ≤ ∑ U ∈ J ∩ q.ordinary, q.incidenceSlot U := by
    have h : J ∩ q.complexChildren ⊆ J ∩ q.ordinary :=
      inter_subset_inter Subset.rfl (filter_subset _ _)
    refine (sum_le_sum_of_subset_of_nonneg h (f := q.loss)
      fun U hu _ => q.loss_nn hx (hf (mem_inter.mp hu).1)).trans ?_
    refine sum_le_sum fun U hu => ?_
    obtain ⟨hu,ho⟩ := mem_inter.mp hu
    rw [incidenceSlot,ite_eq_right (q.ordinary_avoids hb hu ho)]
    exact q.funds_ordinary hx ho
  have ht : ((q.terminals J).card:ℝ) ≤ ∑ U ∈ q.terminals J, q.incidenceSlot U := by
    rw [← mul_one ((q.terminals J).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun U hu => ?_
    obtain ⟨hu,ho⟩ := mem_sdiff.mp hu
    rw [incidenceSlot]
    split
    · exact le_rfl
    next hn => exact q.funds_terminal hx hq hj (mem_sdiff.mpr ⟨hu,hn⟩) ho
  have ha := add_le_add hm ht
  rw [terminals,sum_inter_add_sum_sdiff] at ha
  rw [rankCost,Nat.cast_sub (q.complexity hh),Nat.cast_ofNat,terminals]
  linarith only [ha]

theorem slot_payment (hx : x ∈ subtourLP n) (hq : q.Full) (hc : q.NeedsCut)
    (hj : J ∈ q.blocks.blocks) :
    rankCost q J + q.hardLoss J + 2 ≤ (∑ U ∈ J, q.incidenceSlot U) + q.billAt J := by
  by_cases hh : J ∈ q.cyclic ∧ q.complex J
  · exact (q.complex_paid hx hq hh.1 hh.2).trans (le_add_of_nonneg_right (q.billAt_nn J))
  rw [q.rank_off hj hh,q.hard_off hj hh,zero_add,zero_add,q.slot_split]
  have hn := q.billAt_nn J
  rcases lt_or_ge (J ∩ q.joints).card 2 with h|h
  · rcases (by omega : (J ∩ q.joints).card = 0 ∨ (J ∩ q.joints).card = 1) with h|h
    · rw [h,Nat.cast_zero,zero_add]
      exact (q.isolated_paid hx hc hj hh (card_eq_zero.mp h)).trans (le_add_of_nonneg_right hn)
    rw [h,Nat.cast_one]
    rcases lt_or_ge (q.privateSum J) 1 with hl|hl
    · obtain ⟨U,hu⟩ := card_eq_one.mp h
      have hu' : U ∈ J ∩ q.joints := by rw [hu]; exact mem_singleton_self _
      have hb : J ∈ q.bills U := mem_filter.mpr
        ⟨q.member_iff.mpr ⟨hj,(mem_inter.mp hu').1⟩,hu,hl⟩
      linarith only [q.billAt_le hb]
    linarith only [hl,hn]
  have h' : (2:ℝ) ≤ (J ∩ q.joints).card := by exact_mod_cast h
  linarith only [h',hn,q.privateSum_nn hx hj]

end Reservations.Bands.Region.Schedule
