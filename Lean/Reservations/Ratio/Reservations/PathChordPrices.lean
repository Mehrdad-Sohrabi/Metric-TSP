import Reservations.PathSimpleBlocks
import Reservations.PathPendantRule

/-!
# Section 6.2, selected discounted links at their actual endpoints

Take the ordinary–ordinary chords of the residual graph as the discount
set. In a block with k nontrivial heavy components the selected discount
links number at most k−1. Their union with the heavy basis is a forest
on the block after all isolate vertices are removed.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Reservations.Bands.Residual Route SimpleGraph Paths.Graphic Paths.Search
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}

def ordinaryChords (q : Schedule R R.children) :=
  (q.F \ q.heavyEdges).filter fun e => ∀ i ∈ e, q.U i ∈ q.ordinary

def PriceSeed.Ordinary (S : q.PriceSeed) :=
  ∀ e ∈ S.book.chord, ∀ i ∈ e, q.U i ∈ q.ordinary

theorem ordinary_seed (h : S.chords = q.ordinaryChords) : S.Ordinary := by
  intro e he
  change e ∈ S.chords at he
  rw [h] at he
  exact (mem_filter.mp he).2

namespace PriceRun
variable (P : PriceRun S B)

def discountSet := q.selectedChords S.book B.prescribed P.tree paperStop
def discounted (J) := q.portion P.discountSet J

theorem discount_sub : P.discountSet ⊆ P.tree \ B.prescribed := filter_subset _ _

theorem discount_ordinary (hs : S.Ordinary) {e} (he : e ∈ P.discountSet) :
    ∀ i ∈ e, q.U i ∈ q.ordinary := hs e (mem_filter.mp he).2.1

theorem discount_local (hs : S.Ordinary) (hj : J ∈ q.blocks.blocks)
    (hd : (P.discounted J).Nonempty) : J ∈ q.cyclic ∧ q.active J := by
  obtain ⟨e,he⟩ := hd
  induction e using Sym2.ind with
  | _ i j =>
    have h := mem_inter.mp he
    have hi := (q.block_mem.mp h.2).2.1
    have ho := P.discount_ordinary hs h.1 i (Sym2.mem_iff.mpr (.inl rfl))
    exact ⟨q.ordinary_cyclic hj hi ho,_,mem_inter.mpr ⟨hi,ho⟩⟩

theorem discount_total (hs : S.Ordinary) :
    P.selected = ∑ J ∈ q.cyclic, ((P.discounted J).card:ℝ) := by
  have hd := (P.discount_sub.trans sdiff_subset).trans P.search.sub
  have h : P.selected = ∑ J ∈ q.blocks.blocks, ((P.discounted J).card:ℝ) := by
    change (P.discountSet.card:ℝ) = _
    unfold discounted
    rw [← Nat.cast_sum,← card_biUnion (q.portion_disjoint P.discountSet),q.portion_all hd]
  rw [h]
  refine (sum_subset (show q.cyclic ⊆ q.blocks.blocks from filter_subset _ _) ?_).symm
  intro J hj hn
  have he := not_nonempty_iff_eq_empty.mp (fun hh => hn (P.discount_local hs hj hh).1)
  rw [he,card_empty,Nat.cast_zero]

theorem discount_in (hj : J ∈ q.blocks.blocks) : P.discounted J ⊆ q.portion P.tree J \ B.heavy J := by
  intro e he
  obtain ⟨hd,hb⟩ := mem_inter.mp he
  obtain ⟨ht,hn⟩ := mem_sdiff.mp (P.discount_sub hd)
  refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨ht,hb⟩,fun hm => ?_⟩
  exact hn (mem_union.mpr (.inl (B.fixed_partial hj hm)))

theorem discount_count (hs : S.Ordinary) (hj : J ∈ q.cyclic) (ha : q.active J) :
    (P.discounted J).card + 1 ≤ (q.heavyClasses (B.heavy J) J).card := by
  have hb := (mem_filter.mp hj).1
  have hh := B.basis J hb
  have ht := q.portion_forest ⟨P.search.sub,P.search.forest,P.search.complete⟩ hb
  have hf := B.fixed_on (show B.fixed ⊆ P.tree from subset_union_left.trans P.contains) hb
  have hd := P.discount_in hb
  let F := B.heavy J ∪ P.discounted J
  let N := J \ q.isolates J
  have hF : F ⊆ q.portion P.tree J := union_subset hf (hd.trans sdiff_subset)
  have hN : N ⊆ q.final := sdiff_subset.trans (q.blocks.sub _ hb)
  have he (i j) (h : s(i,j) ∈ F) : q.U i ∈ N ∧ q.U j ∈ N := by
    obtain ⟨_,h₁,h₂⟩ := q.block_mem.mp (ht.sub (hF h))
    rcases mem_union.mp h with hm|hm
    · have h' := q.adj_of_mem (hh.sub.trans (inter_subset_right.trans (q.block_sub J))) hm
      exact ⟨mem_sdiff.mpr ⟨h₁,fun hi => q.isolate_no_heavy hj hh hi h'⟩,
        mem_sdiff.mpr ⟨h₂,fun hi => q.isolate_no_heavy hj hh hi h'.symm⟩⟩
    have ho := P.discount_ordinary hs (mem_inter.mp hm).1
    exact ⟨mem_sdiff.mpr ⟨h₁,fun hi => (mem_sdiff.mp (mem_filter.mp hi).1).2
      (ho _ (Sym2.mem_iff.mpr (.inl rfl)))⟩,mem_sdiff.mpr ⟨h₂,fun hi =>
      (mem_sdiff.mp (mem_filter.mp hi).1).2 (ho _ (Sym2.mem_iff.mpr (.inr rfl)))⟩⟩
  have hr := q.local_graph_count hN (show Forest F F from
    ⟨Subset.rfl,isAcyclic_of_subset hF ht.acyclic,rfl⟩) he
    (hF.trans (ht.sub.trans (q.block_sub J)))
  have hpos : 0 < (clusters (q.indexed F) N).card := by
    obtain ⟨U,hU⟩ := ha
    have hN' : U ∈ N := mem_sdiff.mpr ⟨(mem_inter.mp hU).1,fun hi =>
      (mem_sdiff.mp (mem_filter.mp hi).1).2 (mem_inter.mp hU).2⟩
    exact card_pos.mpr ⟨_,mem_image_of_mem _ hN'⟩
  have hc := q.completion_count hj hh ht hf
  have h₁ := card_sdiff_add_card_eq_card hf
  have h₂ := q.basis_card hb ht
  have h₃ : N.card + (q.isolates J).card = J.card :=
    card_sdiff_add_card_eq_card ((filter_subset _ _).trans sdiff_subset)
  have h₄ : F.card = (B.heavy J).card + (P.discounted J).card :=
    card_union_of_disjoint (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hd h')).2 h)
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
