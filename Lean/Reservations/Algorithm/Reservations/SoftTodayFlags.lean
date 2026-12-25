import Reservations.SoftTodayCounts
import Reservations.PathContactFlags

/-!
# Paying for terminals touched by a completion

At an ordinary vertex the same incident heavy labels cover both internal
misses and marked terminals which cannot use the terminal trial. These
two uses are disjoint since the latter labels have a terminal end.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4300000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J D : Finset (Piece n)}
  {H T : Labels q.final.card} {p i : Piece n}

def ordinaryFlags (q : Schedule R R.children) (H T : Labels q.final.card) (J) :=
  (J ∩ q.ordinary).biUnion (q.flags H T)

theorem contained_at (keep : H ⊆ T)
    (low : q.valence T p ≤ q.valence H p) (pi : (q.indexed T).Adj p i) :
    (q.indexed H).Adj p i := by
  have eq := eq_of_subset_of_card_le (q.linksAt_mono keep p) low
  obtain ⟨a,b,rfl,rfl,h⟩ := pi
  have he := q.linksAt_pair (edgeGraph_adj.mp h).1
  rw [← eq] at he
  exact q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨(mem_filter.mp he).1,h.ne⟩)

theorem ordinary_flag_for (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (keep : H ⊆ T) (hp : p ∈ q.terminals J)
    (loses : ¬ q.clearAt H T J p) (low : q.valence T p ≤ q.valence H p) :
    ∃ e ∈ q.ordinaryFlags H T J \ q.insideLinks J,
      ∃ u ∈ q.ordinary, Sym2.map q.U e = s(u,p) := by
  unfold clearAt at loses
  push Not at loses
  obtain ⟨u,pu,h⟩ := loses
  have ph := contained_at (q:=q) keep low pu
  obtain ⟨v,uv,notCore⟩ := h ph
  have ho := (q.basis_touches hh ph).resolve_left (mem_sdiff.mp hp).2
  have hjo := mem_inter.mpr ⟨(q.indexed_local ht.sub pu).2,ho⟩
  have more : q.valence H u < q.valence T u := by
    by_contra! h
    exact notCore (q.indexed_pool_core hj (q.indexed_mono hh.sub (contained_at (q:=q) keep h uv)))
  obtain ⟨e,he,eq⟩ := OnTree.realizes ph.symm
  have hm : e ∈ q.linksAt H u := mem_filter.mpr ⟨he,by rw [eq];simp⟩
  have hpos : 0 < q.valence H u := card_pos.mpr ⟨_,hm⟩
  refine ⟨e,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,hjo,?_⟩,?_⟩,u,ho,eq⟩
  · rw [flags,ite_eq_left (And.intro (by omega : 2 ≤ q.valence T u) (.inr more))]
    exact hm
  intro hi
  apply (mem_sdiff.mp hp).2
  induction e using Sym2.ind with
  | _ i j =>
    rw [Sym2.map_mk] at eq
    rcases Sym2.eq_iff.mp eq with h|h
    · exact h.2 ▸ (mem_inter.mp (q.inside_end hi).2).2
    exact h.1 ▸ (mem_inter.mp (q.inside_end hi).1).2

theorem count_ordinary_flags (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (keep : H ⊆ T) (sub : D ⊆ q.terminals J)
    (loses : ∀ p ∈ D, ¬q.clearAt H T J p)
    (low : ∀ p ∈ D, q.valence T p ≤ q.valence H p) :
    (q.innerMiss H T J).card + D.card ≤ ∑ i ∈ J ∩ q.ordinary, (q.flags H T i).card := by
  have doc (v) (hv : v ∈ D) :=
    ordinary_flag_for hj hh ht keep (sub hv) (loses _ hv) (low _ hv)
  obtain ⟨i,hi⟩ := q.blocks.nonempty (mem_filter.mp hj).1
  obtain ⟨j,_⟩ := q.U_onto (q.blocks.sub _ (mem_filter.mp hj).1 hi)
  have : Nonempty (Label q.final.card) := ⟨s(j,j)⟩
  choose! pick paid using doc
  have inj : Set.InjOn pick D := by
    intro p hp v hv eq
    obtain ⟨u,hu,g⟩ := (paid _ hp).2
    obtain ⟨y,hy,f⟩ := (paid _ hv).2
    rw [eq] at g
    rcases Sym2.eq_iff.mp (g.symm.trans f) with h|h
    · exact h.2
    exact ((mem_sdiff.mp (sub hp)).2 (h.2.symm ▸ hy)).elim
  have small : D.image pick ⊆ q.ordinaryFlags H T J \ q.insideLinks J := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact (paid _ hp).1
  have hm := card_le_card small
  rw [card_image_of_injOn inj] at hm
  have inner : q.innerMiss H T J ⊆ q.ordinaryFlags H T J ∩ q.insideLinks J := by
    intro e he
    obtain ⟨ha,hf⟩ := mem_sdiff.mp he
    obtain ⟨hb,hi⟩ := mem_inter.mp ha
    exact mem_inter.mpr ⟨(mem_union.mp (dense_cover hj hh ht keep
      (mem_filter.mpr ⟨hb,.inr hf⟩))).resolve_left (fun h => (mem_sdiff.mp h).2 hi),hi⟩
  have he := card_sdiff_add_card_inter (q.ordinaryFlags H T J) (q.insideLinks J)
  refine le_trans ?_ (card_biUnion_le (s:=J ∩ q.ordinary) (t:=q.flags H T))
  change _ ≤ (q.ordinaryFlags H T J).card
  have := card_le_card inner
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.count_ordinary_flags
