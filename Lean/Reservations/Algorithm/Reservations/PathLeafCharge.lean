import Reservations.PathShoreBudget

/-! # Leaf blocks with zero or one articulation -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Exposure
variable {A B C D : Finset (Piece n)} {s t : Step n}

def leafAllowance (x : Vec n) (U : Piece n) := min 1 ((cutSum x U - 2) / 2)
def jointPay (x : Vec n) (U : Piece n) := 1 + leafAllowance x U

theorem private_all (hj : J ∈ q.blocks.blocks) (ha : J ∩ q.joints = ∅) :
    q.edgeExposure J = ∑ U ∈ J, q.loss U := by
  have h : J \ q.joints = J := sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr ha)
  exact sum_congr rfl fun U hu => q.exposure_private hj (h.symm ▸ hu)

theorem leaf_eq (hj : J ∈ q.blocks.blocks) (ha : J ∩ q.joints = {U}) :
    (∑ V ∈ J \ q.joints, q.loss V) =
      q.edgeExposure (J \ q.joints) - ∑ V ∈ J \ q.joints, q.bond q.F U V := by
  let B := J \ q.joints
  have hu : U ∈ J ∩ q.joints := by rw [ha]; exact mem_singleton_self _
  have hn : U ∉ B := fun h => (mem_sdiff.mp h).2 (mem_inter.mp hu).2
  have he : insert U B = J := by
    rw [← singleton_union,← ha]
    ext V
    simp only [B,mem_union,mem_inter,mem_sdiff]
    tauto
  rw [edgeExposure,← sum_sub_distrib]
  refine sum_congr rfl fun V hv => ?_
  rw [← q.exposure_private hj hv]
  change q.exposureAt J V = q.exposureAt B V - _
  rw [← he,exposureAt,exposureAt,sum_insert hn,q.bond_rev q.F V U]
  ring

theorem leaf_lower (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks)
    (ha : J ∩ q.joints = {U}) :
    1 ≤ (∑ V ∈ J \ q.joints, q.loss V) + leafAllowance x U := by
  let B := J \ q.joints
  have hu : U ∈ J ∩ q.joints := by rw [ha]; exact mem_singleton_self _
  have hn : U ∉ B := fun h => (mem_sdiff.mp h).2 (mem_inter.mp hu).2
  have he : insert U B = J := by
    rw [← singleton_union,← ha]
    ext V
    simp only [B,mem_union,mem_inter,mem_sdiff]
    tauto
  have hf := q.blocks.sub _ hj
  have hp : ¬ q.final ⊆ J := fun h => notMem_empty U ((q.no_others hj h) ▸ hu)
  have hb : B ⊆ J := sdiff_subset
  have hne : B.Nonempty := by
    have g := congrArg card he
    rw [card_insert_of_notMem hn] at g
    have := q.blocks.size_two hj
    exact card_pos.mp (by omega)
  have h₁ := q.exposure_two hx (hb.trans hf) hne (fun h => hp (h.trans hb))
  have h₂ := q.exposure_two hx hf (q.blocks.nonempty hj) hp
  have he' := q.bond_ins hn
  rw [he] at he'
  have hz : 0 ≤ ∑ V ∈ B, q.loss V :=
    sum_nonneg fun _ h => q.loss_nn hx (hf (hb h))
  have hl : (∑ V ∈ B, q.loss V) =
      q.edgeExposure B - ∑ V ∈ B, q.bond q.F U V := q.leaf_eq hj ha
  change 1 ≤ (∑ V ∈ B, q.loss V) + leafAllowance x U
  rw [leafAllowance,add_min]
  exact le_min (by linarith only [hz]) (by linarith only [h₁,h₂,he',hl])

theorem leaf_nn (hx : x ∈ subtourLP n) (hu : U ∈ q.final) : 0 ≤ leafAllowance x U :=
  le_min zero_le_one (div_nonneg (R.child_excess hx (q.final_sub hu)) (by norm_num))

theorem small_payment (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks)
    (hp : ¬q.final ⊆ J) :
    2 ≤ (∑ U ∈ J ∩ q.joints, jointPay x U) + ∑ U ∈ J \ q.joints, q.loss U := by
  rcases lt_or_ge (J ∩ q.joints).card 2 with h|h
  · rcases (by omega : (J ∩ q.joints).card = 0 ∨ (J ∩ q.joints).card = 1) with h|h
    · have he := card_eq_zero.mp h
      have he' : J \ q.joints = J :=
        sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr he)
      rw [he,he',sum_empty,zero_add,← q.private_all hj he]
      exact q.exposure_two hx (q.blocks.sub _ hj) (q.blocks.nonempty hj) hp
    obtain ⟨U,hu⟩ := card_eq_one.mp h
    rw [hu,sum_singleton,jointPay]
    linarith only [q.leaf_lower hx hj hu]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ hu =>
    q.loss_nn hx (q.blocks.sub _ hj (mem_sdiff.mp hu).1))
  have hr : (2 : ℝ) ≤ (J ∩ q.joints).card := by exact_mod_cast h
  refine hr.trans ?_
  rw [← mul_one ((J ∩ q.joints).card:ℝ),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hu => le_add_of_nonneg_right (q.leaf_nn hx
    (q.blocks.sub _ hj (mem_inter.mp hu).1))

end Reservations.Bands.Region.Schedule

