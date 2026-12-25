import Reservations.PathLeafCharge

/-! # An incidence bound for one block with private and shared vertices -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Exposure
variable {A B C D : Finset (Piece n)} {s t : Step n}

variable {P : Piece n → ℝ}
open BlockTrees

def HasComplex := ∃ J ∈ q.cyclic, q.complex J

def occurrenceCost (P : Piece n → ℝ) (U : Piece n) :=
  if U ∈ q.joints then jointPay x U else P U

structure Pays (P : Piece n → ℝ) : Prop where
  covers : ∀ U ∈ q.final, q.loss U ≤ P U
  terminal : ∀ J ∈ q.cyclic, ∀ U ∈ J \ q.joints, U ∉ q.ordinary → 1 ≤ P U
  shared : ∀ U ∈ q.joints, 2 * leafAllowance x U ≤ P U

theorem ordinary_avoids (hj : J ∈ q.blocks.blocks) (hu : U ∈ J) (ho : U ∈ q.ordinary) :
    U ∉ q.joints := (mem_sdiff.mp (q.ordinary_private hj hu ho)).2

theorem hard_off (hj : J ∈ q.blocks.blocks) (hh : ¬(J ∈ q.cyclic ∧ q.complex J)) :
    q.hardLoss J = 0 := by
  apply sum_eq_zero
  intro V hv
  obtain ⟨hv,h⟩ := mem_inter.mp hv
  obtain ⟨ho,B,hb,hc,hv'⟩ := mem_filter.mp h
  have he := q.ordinary_unique hj (mem_filter.mp hb).1 hv hv' ho
  exact (hh (he.symm ▸ (show B ∈ q.cyclic ∧ q.complex B from ⟨hb,hc⟩))).elim

theorem rank_off (hj : J ∈ q.blocks.blocks) (hh : ¬(J ∈ q.cyclic ∧ q.complex J)) :
    rankCost q J = 0 := by
  have hs : (q.terminals J).card ≤ 2 := by
    rcases q.blocks.cases _ hj with h|h
    · exact (card_le_card (q.terminal_sub _)).trans_eq h.1
    exact le_of_not_gt fun h' => hh ⟨mem_filter.mpr ⟨hj,h⟩,.inl h'⟩
  simp only [rankCost,Nat.sub_eq_zero_of_le hs,Nat.cast_zero]

theorem complexity (hh : q.complex J) : 2 ≤ (q.terminals J).card := by
  rcases hh with hh|hh
  · omega
  exact hh.1.ge

theorem many_payment (hx : x ∈ subtourLP n) (hp : q.Pays P)
    (hj : J ∈ q.cyclic) (hh : q.complex J) :
    rankCost q J + q.hardLoss J + 2 ≤ ∑ U ∈ J, q.occurrenceCost P U := by
  have hb := (mem_filter.mp hj).1
  have hf := q.blocks.sub _ hb
  have hm : q.hardLoss J ≤ ∑ U ∈ J ∩ q.ordinary, q.occurrenceCost P U := by
    have h : J ∩ q.complexChildren ⊆ J ∩ q.ordinary :=
      inter_subset_inter Subset.rfl (filter_subset _ _)
    refine (sum_le_sum_of_subset_of_nonneg h (f := q.loss)
      fun U hu _ => q.loss_nn hx (hf (mem_inter.mp hu).1)).trans ?_
    refine sum_le_sum fun U hu => ?_
    obtain ⟨hu,ho⟩ := mem_inter.mp hu
    rw [occurrenceCost,ite_eq_right (q.ordinary_avoids hb hu ho)]
    exact hp.covers U (hf hu)
  have ht : ((q.terminals J).card:ℝ) ≤ ∑ U ∈ q.terminals J, q.occurrenceCost P U := by
    rw [← mul_one ((q.terminals J).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun U hu => ?_
    obtain ⟨hu,ho⟩ := mem_sdiff.mp hu
    rw [occurrenceCost]
    split
    · exact le_add_of_nonneg_right (q.leaf_nn hx (hf hu))
    next hn => exact hp.terminal _ hj _ (mem_sdiff.mpr ⟨hu,hn⟩) ho
  have ha := add_le_add hm ht
  rw [terminals,sum_inter_add_sum_sdiff] at ha
  rw [rankCost,Nat.cast_sub (q.complexity hh),Nat.cast_ofNat,terminals]
  linarith only [ha]

theorem block_payment (hx : x ∈ subtourLP n) (hh : q.HasComplex) (hp : q.Pays P)
    (hj : J ∈ q.blocks.blocks) :
    rankCost q J + q.hardLoss J + 2 ≤ ∑ U ∈ J, q.occurrenceCost P U := by
  by_cases ha : J ∈ q.cyclic ∧ q.complex J
  · exact q.many_payment hx hp ha.1 ha.2
  have hn : ¬q.final ⊆ J := by
    intro hs
    obtain ⟨B,hb,hc⟩ := hh
    have he := q.full_block hj hs (mem_filter.mp hb).1
    exact ha (he ▸ (show B ∈ q.cyclic ∧ q.complex B from ⟨hb,hc⟩))
  rw [q.rank_off hj ha,q.hard_off hj ha,zero_add,zero_add,
    ← sum_inter_add_sum_sdiff J q.joints]
  refine (q.small_payment hx hj hn).trans (add_le_add ?_ ?_)
  · exact sum_le_sum fun U hu => le_of_eq (ite_eq_left (mem_inter.mp hu).2).symm
  refine sum_le_sum fun U hu => ?_
  rw [occurrenceCost,ite_eq_right (mem_sdiff.mp hu).2]
  exact hp.covers U (q.blocks.sub _ hj (mem_sdiff.mp hu).1)

theorem rank_all : (∑ J ∈ q.blocks.blocks, rankCost q J) = q.terminalRank := by
  symm
  exact sum_subset (filter_subset _ _) fun J hj hn =>
    q.rank_off hj (fun h => hn h.1)

end Reservations.Bands.Region.Schedule
