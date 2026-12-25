import Reservations.PathAdvanceTraceConnected

/-!
# Premium rebate from expensive alternative attachments

The two senders are in the same heavy component as the current host.
If both alternative prices are high, their combined premium offsets
the largest possible uncovered charge.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace PriceRun
open Paths.Price (Λ)
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)

theorem trace_expensive_alternative (hx : x ∈ subtourLP n) (hs : S.Ordinary)
    (b : q.BranchForest (B.heavy J) (q.portion P.tree J) J) (zero : q.cycles J = 0)
    (same : (remaining (q.indexed (B.heavy J)) J).Reachable V U)
    (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ J ∩ q.ordinary) (hw : W ∈ q.isolates J)
    (old : W ∈ q.neighbors U) (new : W ∈ q.neighbors V)
    (costly : (Column.v:ℝ)*Λ ≤ P.linkRate V W - P.linkRate U W) :
    q.strand V W ∈ q.alternativesAt J W ∧
      q.bond q.F V W * ((Column.v:ℝ)*Λ) ≤ P.edgeRebate (q.strand V W) := by
  have hj := b.rel.1
  have full : B.heavy J = q.heavyPool J := by
    have h := q.cycles_eq b.rel b.base
    rw [zero,zero_add] at h
    exact eq_of_subset_of_card_le b.base.sub h.ge
  have sub := q.blocks.sub _ (mem_filter.mp hj).1
  obtain ⟨i,rfl⟩ := q.U_onto (sub (mem_inter.mp hv).1)
  obtain ⟨j,rfl⟩ := q.U_onto (sub (mem_inter.mp hu).1)
  obtain ⟨k,rfl⟩ := q.U_onto (sub (mem_sdiff.mp (mem_filter.mp hw).1).1)
  have he := q.mem_F.mpr (q.neighbors_mem new).2
  have ho := q.mem_F.mpr (q.neighbors_mem old).2
  have he' := q.block_mem.mpr ⟨he,(mem_inter.mp hv).1,(mem_sdiff.mp (mem_filter.mp hw).1).1⟩
  have hot := (mem_sdiff.mp (mem_filter.mp hw).1).2
  have plain : s(i,k) ∉ S.book.chord :=
    fun hh => hot (hs _ hh k (Sym2.mem_iff.mpr (.inr rfl)))
  have no : s(i,k) ∉ q.prescribedPool := by
    intro h
    have hm : s(i,k) ∈ B.prescribed := by
      rcases mem_union.mp h with h|h
      · have ha : s(i,k) ∈ B.heavy J := by
          rw [full]
          exact mem_inter.mpr ⟨h,he'⟩
        exact mem_union_left _ (B.fixed_partial (mem_filter.mp hj).1 ha)
      exact mem_union_right _ h
    have nn := (S.book.rate_range B.prescribed paperStop
      (Paths.Polygon.Problem.rho_nn.trans paper_stop_le) ho).1
    have hp : 0 < (Column.v:ℝ)*Λ := mul_pos v_pos (by norm_num [Λ])
    rw [linkRate,linkRate,q.strand_eq,q.strand_eq,
      show S.book.rate B.prescribed paperStop s(i,k) = 0 from ite_eq_left hm] at costly
    linarith only [nn,hp,costly]
  rw [q.strand_eq]
  refine ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨mem_sdiff.mpr ⟨he,no⟩,he'⟩,_,hv,rfl⟩,?_⟩
  have hr := (q.indexed_reach.mpr
    (same.mono (remaining_mono _ sub))).mono
      (edgeGraph_mono (B.fixed_partial (mem_filter.mp hj).1))
  rw [linkRate,linkRate,q.strand_eq,q.strand_eq] at costly
  rw [bond,ite_eq_left (q.adj_of_mem Subset.rfl he)]
  exact (mul_le_mul_of_nonneg_left costly (pairSum_nonneg hx.1 _ _)).trans
    (P.alternative_rebate hx he ho plain hr)

theorem trace_expensive_pair (hx : x ∈ subtourLP n) (hs : S.Ordinary)
    (b : q.BranchForest (B.heavy J) (q.portion P.tree J) J) (zero : q.cycles J = 0)
    (same : (remaining (q.indexed (B.heavy J)) J).Reachable V U)
    (same' : (remaining (q.indexed (B.heavy J)) J).Reachable Y U)
    (hu : U ∈ J ∩ q.ordinary) (hw : W ∈ q.isolates J) (old : W ∈ q.neighbors U)
    (hv : V ∈ J ∩ q.ordinary) (hy : Y ∈ J ∩ q.ordinary) (ne : V ≠ Y)
    (nv : W ∈ q.neighbors V) (ny : W ∈ q.neighbors Y)
    (loads : 0.2659 < q.bond q.F V W + q.bond q.F Y W)
    (cv : (Column.v:ℝ)*Λ ≤ P.linkRate V W - P.linkRate U W)
    (cy : (Column.v:ℝ)*Λ ≤ P.linkRate Y W - P.linkRate U W) :
    (Column.v:ℝ)*0.019071 ≤ P.alternativeSum J W := by
  obtain ⟨ev,rv⟩ := P.trace_expensive_alternative hx hs b zero same hu hv hw old nv cv
  obtain ⟨ey,ry⟩ := P.trace_expensive_alternative hx hs b zero same' hu hy hw old ny cy
  have sub := q.blocks.sub _ (mem_filter.mp b.rel.1).1
  have hw' := sub (mem_sdiff.mp (mem_filter.mp hw).1).1
  have diff : q.strand V W ≠ q.strand Y W := by
    intro eq
    have h := congrArg (Sym2.map q.U) eq
    rw [q.strand_at (sub (mem_inter.mp hv).1) hw',q.strand_at (sub (mem_inter.mp hy).1) hw'] at h
    rcases Sym2.eq_iff.mp h with h|h
    · exact ne h.1
    exact ne (h.1.trans h.2)
  have h : {q.strand V W,q.strand Y W} ⊆ q.alternativesAt J W :=
    insert_subset ev (singleton_subset_iff.mpr ey)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h fun _ he _ =>
    P.edgeRebate_nn hx (mem_sdiff.mp (mem_inter.mp (mem_filter.mp he).1).1).1)
  rw [sum_pair diff]
  refine le_trans ?_ (add_le_add rv ry)
  rw [← add_mul,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ v_pos.le
  unfold Λ
  norm_num
  linarith only [loads]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.trace_expensive_pair
