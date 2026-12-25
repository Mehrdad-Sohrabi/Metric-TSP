import Reservations.PathAdvancePayment

/-!
# Extra payment above the base premium on both alternative links

Each uncapped quotation on a terminal link is its tracked cost. Above
ρ, at least the excess over ρ must have come from the second term.
The LP paid that term at the larger rate 1/h.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
open Paths.Polygon.Problem (ρ)
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {e : Label q.final.card}
  {U W V Y : Piece n} {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)

theorem tracking_rebate (hx : x ∈ subtourLP n) (he : e ∈ q.F)
    (plain : e ∉ S.book.chord) :
    Incidence.mass x q.U e *
      (1.57*(S.book.rate B.prescribed paperStop e - ρ)) ≤ P.edgeRebate e := by
  rw [edgeRebate,Book.discount,ite_eq_right plain,mul_zero,add_zero,
    le_sub_iff_add_le,← mul_add,← S.book.sum_mass x he,sum_mul]
  refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (hx.1 b)
  have h := S.book.rate_bound B.prescribed paperStop he hb
  rw [Book.raw,ite_eq_right plain] at h
  have hr := S.book.range _ he _ hb
  have hu : 2.57*S.book.u b ≤ S.book.u b/threshold := by
    rw [le_div_iff₀ threshold_pos,mul_right_comm]
    exact mul_le_of_le_one_left hr.2.2
      (by norm_num [threshold,Column.h,Column.theta,Column.fH])
  linarith only [hr.2.1,hu,h,P.layers.bound he]

theorem second_quotation (hx : x ∈ subtourLP n) (hs : S.Ordinary)
    (s : q.Straight (B.heavy J) (q.portion P.tree J) J)
    (p : q.PendingLeaf (B.heavy J) (q.portion P.tree J) J U W)
    (hv : q.SecondChord J U W V) :
    q.strand V W ∈ q.alternativesAt J W ∧
    q.bond q.F V W * (1.57*(P.linkRate V W - ρ)) ≤ P.edgeRebate (q.strand V W) ∧
    (P.linkRate V W < paperStop →
      ∃ b ∈ betweenEdges V W, P.replacementPrice b = R.price*(1+P.linkRate V W)) := by
  have hj := (mem_filter.mp s.g.rel.1).1
  have hw := mem_sdiff.mp (mem_filter.mp p.terminal).1
  obtain ⟨i,rfl⟩ := q.U_onto (q.blocks.sub _ hj (mem_inter.mp hv.1).1)
  obtain ⟨k,rfl⟩ := q.U_onto (q.blocks.sub _ hj hw.1)
  have he := q.mem_F.mpr (q.neighbors_mem hv.2.2.1).2
  have he' := q.block_mem.mpr ⟨he,(mem_inter.mp hv.1).1,hw.1⟩
  have plain : s(i,k) ∉ S.book.chord :=
    fun hh => hw.2 (hs _ hh k (Sym2.mem_iff.mpr (.inr rfl)))
  have no : s(i,k) ∉ B.prescribed := by
    intro hm
    apply hv.2.1
    exact p.leaf _ (mem_inter.mp hv.1).1 (q.adj_of_mem
      (s.tree.sub.trans (q.block_sub J)) (mem_inter.mpr ⟨P.contains hm,he'⟩)).symm
  have free : s(i,k) ∉ q.prescribedPool := by
    intro h
    apply no
    rcases mem_union.mp h with h|h
    · have ha : s(i,k) ∈ B.heavy J := by
        rw [s.full_basis]
        exact mem_inter.mpr ⟨h,he'⟩
      exact mem_union_left _ (B.fixed_partial hj ha)
    exact mem_union_right _ h
  simp only [linkRate,q.strand_eq]
  refine ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨mem_sdiff.mpr ⟨he,free⟩,he'⟩,_,hv.1,rfl⟩,?_,?_⟩
  · rw [bond,ite_eq_left (q.adj_of_mem Subset.rfl he)]
    exact P.tracking_rebate hx he plain
  intro small
  obtain ⟨b,hb,h⟩ := S.book.rate_attained B.prescribed paperStop no small
  refine ⟨b,hb,?_⟩
  rw [replacementPrice,h,Book.raw,ite_eq_right plain,← add_assoc]
  exact (q.label_price S.chords S.tracking S.nonneg b).symm

theorem pair_rebate (hx : x ∈ subtourLP n) (hs : S.Ordinary)
    (s : q.Straight (B.heavy J) (q.portion P.tree J) J)
    (p : q.PendingLeaf (B.heavy J) (q.portion P.tree J) J U W)
    (ne : V ≠ Y) (hv : q.SecondChord J U W V) (hy : q.SecondChord J U W Y) :
    P.edgeRebate (q.strand V W) + P.edgeRebate (q.strand Y W) ≤ P.alternativeSum J W := by
  have hj := (mem_filter.mp s.g.rel.1).1
  have hw := q.blocks.sub _ hj (mem_sdiff.mp (mem_filter.mp p.terminal).1).1
  have hne : q.strand V W ≠ q.strand Y W := by
    intro eq
    have e := congrArg (Sym2.map q.U) eq
    rw [q.strand_at (q.blocks.sub _ hj (mem_inter.mp hv.1).1) hw,
      q.strand_at (q.blocks.sub _ hj (mem_inter.mp hy.1).1) hw] at e
    rcases Sym2.eq_iff.mp e with he|he
    · exact ne he.1
    exact ne (he.1.trans he.2)
  have sub : {q.strand V W,q.strand Y W} ⊆ q.alternativesAt J W :=
    insert_subset (P.second_quotation hx hs s p hv).1
      (singleton_subset_iff.mpr (P.second_quotation hx hs s p hy).1)
  rw [← sum_pair hne]
  exact sum_le_sum_of_subset_of_nonneg sub fun _ hi _ => P.edgeRebate_nn hx
    (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hi).1).1).1

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.second_quotation
#print axioms Reservations.Bands.Region.Schedule.PriceRun.pair_rebate
