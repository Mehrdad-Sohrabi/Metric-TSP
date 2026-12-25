import Reservations.PathBlockInvoice
import Reservations.PathFourMarks

/-!
# Section 6.5, the full local price of inactive blocks

The largest marked star is extended by direct edges. Counting those
edges handles all blocks with at least five terminals. In the exceptional
four-terminal case the remaining child's excess determines which
of the two verified local estimates applies.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V : Piece n}

theorem four_high_increment (ht : J.card = 4) (hu : U ∈ q.marked J)
    (hv : V ∈ J \ q.marked J) (high : Incidence.paperPolicy.aH < cutSum x V - 2) :
    2*(((Column.k0:ℝ)-Column.f)/2) ≤ incrementAt (R:=R) J U := by
  have hne : V ≠ U := fun h => (mem_sdiff.mp hv).2 (h.symm ▸ hu)
  have hm : V ∈ usable R.graph J U := by
    rw [q.four_usable ht hu]
    exact mem_erase.mpr ⟨hne,(mem_sdiff.mp hv).1⟩
  refine le_trans ?_ (single_le_sum (f:=surcharge x) (fun _ _ => surcharge_nn _) hm)
  rw [surcharge,Incidence.Policy.threshold,ite_eq_right high.not_ge]
  have h : (Column.k0:ℝ) ≤ if cutSum x V - 2 ≤ 1 then Incidence.paperPolicy.κ₀
      else Incidence.paperPolicy.fH := by
    split
    · exact le_rfl
    exact Incidence.paperPolicy.ordered'
  change _ ≤ _ - (Column.f:ℝ)
  linarith only [h]

namespace BlockTrees
variable (B : BlockTrees q)

theorem peak_payment (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ q.marked J) (hmax : ∀ V ∈ q.marked J, q.markValue J V ≤ q.markValue J U)
    {k : ℕ} (cost : cappedStar (R:=R) J U + 0.428*k ≤ B.capTotal J)
    {r : ℝ} (hr : r ≤ 0.03) (hi : 2*r ≤ incrementAt (R:=R) J U)
    (hpay : (((q.marked J).card:ℝ)-(Column.theta:ℝ)/Column.R)*Paths.Price.lp ≤
      1-(Column.theta:ℝ)+((Column.R:ℝ)-1)*((J.card:ℝ)-2) + 0.428*(k:ℝ) + r) :
    q.allMarks J ≤ ((Column.R:ℝ)-1)*((J.card:ℝ)-2) + B.capTotal J - 1 := by
  have h₁ := sum_le_sum (s := q.marked J) hmax
  rw [sum_const,nsmul_eq_mul] at h₁
  have h₂ := Paths.Price.Inactive.peak
    (show 1 ≤ (q.marked J).card from card_pos.mpr ⟨U,hu⟩) (q.mark_delta hx hq hj hu).le
    (q.mark_budget U (usable R.graph J U))
  have h₃ := q.star_estimate hx hq hj hu hr hi
  unfold allMarks
  unfold markValue at h₁ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ r_pos.le,h₂,h₃,cost,hpay]

theorem inactive_mark_bound (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ha : ¬q.active J) (hm : (q.marked J).Nonempty) :
    q.allMarks J ≤ ((Column.R:ℝ)-1)*((J.card:ℝ)-2) + B.capTotal J - 1 := by
  obtain ⟨U,hu,hmax⟩ := exists_max_image _ (q.markValue J) hm
  obtain ⟨k,hk,cost⟩ := B.star_extend hx hq hj ha hu
  have ht : 4 ≤ J.card := by
    have hs : usable R.graph J U ⊆ J.erase U :=
      fun _ hv => mem_erase.mpr ⟨(mem_usable.mp hv).2.1.ne.symm,(mem_usable.mp hv).1⟩
    have h := card_le_card hs
    rw [card_erase_of_mem (mem_filter.mp hu).1,(mem_filter.mp hu).2.2.2.1] at h
    omega
  have hs : q.marked J ⊆ J := filter_subset _ _
  have hm' := card_le_card hs
  by_cases exc : J.card = 4 ∧ (q.marked J).card = 3
  · obtain ⟨ht',h'⟩ := exc
    obtain ⟨V,hv⟩ := card_pos.mp (show 0 < (J \ q.marked J).card by
      rw [card_sdiff_of_subset hs]; omega)
    rcases le_or_gt (cutSum x V-2) Incidence.paperPolicy.aH with hl|hl
    · have h₁ := q.four_small_bill hx hq hj ht' h' hv hl
      have h₂ := q.four_basic_star hx hq hj ht' hu
      rw [ht',Nat.cast_ofNat]
      linarith only [h₁,h₂,cost,show (0:ℝ) ≤ k from Nat.cast_nonneg _]
    refine B.peak_payment hx hq hj hu hmax cost (by norm_num [Column.k0,Column.f])
      (four_high_increment ht' hu hv hl) ?_
    rw [ht',h',Nat.cast_ofNat,Nat.cast_ofNat]
    linarith only [Paths.Price.Inactive.high,show (0:ℝ) ≤ k from Nat.cast_nonneg _]
  have h₄ (he : J.card = 4) : (q.marked J).card ≤ 2 := by
    have h := q.four_marks_impossible hx hq hj he
    omega
  have h₅ (he : J.card = 5) : (q.marked J).card ≤ 4 := by
    by_contra! h
    have eq := eq_of_subset_of_card_le hs (by omega)
    have hem : q.uncounted J 0 = ∅ := by
      rw [uncounted,q.mark_layer_zero hx hq hj,q.inactive_terminals ha,eq]
      simp
    have hp := q.terminals_even hj hem
    rw [q.inactive_terminals ha,he,Nat.even_iff] at hp
    omega
  refine B.peak_payment hx hq hj hu hmax cost (r:=0) (by norm_num) ?_ ?_
  · rw [mul_zero]
    exact sum_nonneg fun _ _ => surcharge_nn _
  rw [add_zero]
  exact Paths.Price.Inactive.covering hm' ht hk h₄ h₅

end BlockTrees

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem inactive_all (hs : S.Ordinary) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ∈ q.cyclic) (ha : ¬q.active J) :
    P.openCost A G J ≤ 0 := by
  rcases (q.marked J).eq_empty_or_nonempty with he|hm
  · exact P.inactive_paid A G hs hx hj ha he
  have hd : P.discounted J = ∅ := not_nonempty_iff_eq_empty.mp fun h =>
    ha (P.discount_local hs (mem_filter.mp hj).1 h).2
  have ht := q.blocks.size_two (mem_filter.mp hj).1
  have h := B.inactive_mark_bound hx hq hj ha hm
  simp only [openCost,gross,credits,hd,block_beyond_inactive A G ha,card_empty,Nat.cast_zero,
    BlockTrees.netCompletion,ite_eq_right ha,q.no_skip_inactive B hj ha,ite_eq_left hm,
    BlockTrees.rankCost,q.inactive_terminals ha,Nat.cast_sub ht,Nat.cast_ofNat,mul_zero,add_zero]
  unfold allMarks markValue at h
  linarith only [h,mul_nonneg qe_nonneg (q.hard_nn hx J),q.direct_nonneg hx hq hj]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.inactive_all
