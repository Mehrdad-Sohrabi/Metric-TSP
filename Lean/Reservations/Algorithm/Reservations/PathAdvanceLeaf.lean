import Reservations.PathAdvanceConnection
import Reservations.PathNextStraight

/-!
# The two alternatives at an expensive pendant

When neither connection is cheap, the original search has paid enough
for the pendant. The charge uses only the two alternative links, and
no link is shared by two different isolated terminals.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {J I : Finset (Piece n)}
  {U V W Y : Piece n} {e : Label q.final.card}

def pieceIndex (U : Piece n) : Fin q.final.card :=
  if h : U ∈ q.final then (q.U_onto h).choose else ⟨0,card_pos.mpr q.final_nonempty⟩

theorem pieceIndex_eq (i) : q.pieceIndex (q.U i) = i := by
  rw [pieceIndex,dite_eq_left (q.U_mem i)]
  exact q.U_inj (q.U_onto (q.U_mem i)).choose_spec

def strand (V W : Piece n) := s(q.pieceIndex V,q.pieceIndex W)

theorem strand_eq (i j) : q.strand (q.U i) (q.U j) = s(i,j) := by
  rw [strand,q.pieceIndex_eq,q.pieceIndex_eq]

theorem strand_at (hv : V ∈ q.final) (hw : W ∈ q.final) :
    Sym2.map q.U (q.strand V W) = s(V,W) := by
  obtain ⟨i,rfl⟩ := q.U_onto hv
  obtain ⟨j,rfl⟩ := q.U_onto hw
  rw [q.strand_eq,Sym2.map_mk]

def alternativesAt (J : Finset (Piece n)) (W : Piece n) :=
  (q.portion (q.F \ q.prescribedPool) J).filter fun e =>
    ∃ V ∈ J ∩ q.ordinary, Sym2.map q.U e = s(V,W)

theorem alternatives_disjoint (hi : I ⊆ q.isolates J) :
    (↑I : Set _).PairwiseDisjoint (q.alternativesAt J) := by
  intro W hw Y hy hne
  refine disjoint_left.mpr fun e he hf => ?_
  obtain ⟨V,_,hv⟩ := (mem_filter.mp he).2
  obtain ⟨U,hu,hu'⟩ := (mem_filter.mp hf).2
  rcases Sym2.eq_iff.mp (hv.symm.trans hu') with h|h
  · exact hne h.2
  exact (mem_sdiff.mp (mem_filter.mp (hi hw)).1).2 (h.2.symm ▸ (mem_inter.mp hu).2)

namespace PriceRun
open Paths.Price (Λ)
variable {q} {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B)

def linkRate (_P : PriceRun S B) (V W) := S.book.rate B.prescribed paperStop (q.strand V W)
def alternativeSum (J W) := ∑ e ∈ q.alternativesAt J W, P.edgeRebate e

theorem alternativeSum_le (hx : x ∈ subtourLP n) (hi : I ⊆ q.isolates J) :
    (∑ W ∈ I, P.alternativeSum J W) ≤ P.rebateAt J := by
  unfold alternativeSum
  rw [← sum_biUnion (q.alternatives_disjoint hi)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ he _ =>
    P.edgeRebate_nn hx (mem_sdiff.mp (mem_inter.mp he).1).1)
  intro e he
  obtain ⟨_,_,he⟩ := mem_biUnion.mp he
  exact (mem_filter.mp he).1

theorem expensive_alternative (hx : x ∈ subtourLP n) (hs : S.Ordinary)
    (b : q.Straight (B.heavy J) (q.portion P.tree J) J)
    (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ J ∩ q.ordinary) (hw : W ∈ q.isolates J)
    (old : W ∈ q.neighbors U) (new : W ∈ q.neighbors V)
    (costly : (Column.v:ℝ)*Λ ≤ P.linkRate V W - P.linkRate U W) :
    q.strand V W ∈ q.alternativesAt J W ∧
      q.bond q.F V W * ((Column.v:ℝ)*Λ) ≤ P.edgeRebate (q.strand V W) := by
  have hj := b.g.rel.1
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
          rw [b.full_basis]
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
  have hne : q.U j ∉ q.isolates J := fun h =>
    (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp hu).2
  have hr := (q.indexed_reach.mpr
    ((b.heavy_connected hv (mem_inter.mp hu).1 hne).mono (remaining_mono _ sub))).mono
      (edgeGraph_mono (B.fixed_partial (mem_filter.mp hj).1))
  rw [linkRate,linkRate,q.strand_eq,q.strand_eq] at costly
  rw [bond,ite_eq_left (q.adj_of_mem Subset.rfl he)]
  exact (mul_le_mul_of_nonneg_left costly (pairSum_nonneg hx.1 _ _)).trans
    (P.alternative_rebate hx he ho plain hr)

theorem expensive_pair (hx : x ∈ subtourLP n) (hs : S.Ordinary)
    (b : q.Straight (B.heavy J) (q.portion P.tree J) J)
    (hu : U ∈ J ∩ q.ordinary) (hw : W ∈ q.isolates J) (old : W ∈ q.neighbors U)
    (hv : V ∈ J ∩ q.ordinary) (hy : Y ∈ J ∩ q.ordinary) (ne : V ≠ Y)
    (nv : W ∈ q.neighbors V) (ny : W ∈ q.neighbors Y)
    (loads : 0.2659 < q.bond q.F V W + q.bond q.F Y W)
    (cv : (Column.v:ℝ)*Λ ≤ P.linkRate V W - P.linkRate U W)
    (cy : (Column.v:ℝ)*Λ ≤ P.linkRate Y W - P.linkRate U W) :
    (Column.v:ℝ)*0.019071 ≤ P.alternativeSum J W := by
  obtain ⟨ev,rv⟩ := P.expensive_alternative hx hs b hu hv hw old nv cv
  obtain ⟨ey,ry⟩ := P.expensive_alternative hx hs b hu hy hw old ny cy
  have sub := q.blocks.sub _ (mem_filter.mp b.g.rel.1).1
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
#print axioms Reservations.Bands.Region.Schedule.PriceRun.expensive_pair
