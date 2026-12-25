import Reservations.PathFundedPrice

/-!
# Section 6.4, ordering heavy edges and skipped ends

First process all ordinary--ordinary edges. Then process the terminal
ends in increasing order of their capped LP average. Whenever a skipped
edge closes a cycle, every terminal edge on that cycle has no larger
average. This is the exchange comparison used by grouped charges.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing SimpleGraph
open Paths.Polygon.Problem Paths.Search Paths.Graphic
set_option maxHeartbeats 2500000

theorem Paths.Search.SearchTree.exchange_le {m : ℕ} {F T : Labels m} {w : Vec m}
    {e p : Label m} (ht : SearchTree F w T) (hf : F ⊆ TSPGap.edgeFinset m)
    (hp : p ∈ F) (hs : ¬ joined (T.erase e) p) :
    w e ≤ w p := by
  by_contra! he
  have h : p ∈ below F w (w e) := mem_filter.mpr ⟨hp,he⟩
  have hsub : T ∩ below F w (w e) ⊆ T.erase e := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
    exact mem_erase.mpr ⟨fun eq => (ne_of_lt (mem_filter.mp h₂).2) (congrArg w eq),h₁⟩
  have hj := (mem_filter.mp (subset_induced hf (filter_subset _ _) h)).2
  apply hs
  induction p using Sym2.ind with
  | _ i j =>
    change (edgeGraph (T.erase e)).Reachable i j
    have hr : (edgeGraph (T ∩ below F w (w e))).Reachable i j := by
      rw [ht.rank]
      exact hj
    exact hr.mono (edgeGraph_mono hsub)

namespace Bands.Region.Schedule
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) (Q : Book q.F q.U)
  {H T : Labels q.final.card} {J : Finset (Piece n)}

def endPrice (J : Finset (Piece n)) (e : Label q.final.card) :=
  if e ∈ q.insideLinks J then (-1:ℝ) else Q.average x e

theorem first_layer (hx : x ∈ subtourLP n) (hq : q.Full) (J : Finset (Piece n)) :
    below (q.heavyPool J) (q.endPrice Q J) 0 = q.insideLinks J := by
  ext e
  rw [below,mem_filter,endPrice]
  by_cases hi : e ∈ q.insideLinks J
  · rw [ite_eq_left hi]
    exact iff_of_true ⟨(mem_filter.mp hi).1,by norm_num⟩ hi
  rw [ite_eq_right hi]
  refine iff_of_false (fun h => ?_) hi
  have hs := (mem_inter.mp h.1).1
  exact (Q.average_range hx (mem_filter.mp hs).1
    (q.prescribed_bound hx hq _ (mem_union_left _ hs))).1.not_gt h.2

theorem first_search (hx : x ∈ subtourLP n) (hq : q.Full)
    (hH : SearchTree (q.heavyPool J) (q.endPrice Q J) H) : q.First H J := by
  refine ⟨⟨hH.sub,hH.forest,hH.complete⟩,?_⟩
  rw [← q.first_layer Q hx hq J]
  exact hH.rank 0

def BlockTrees.Ordered {q : Schedule R R.children} (B : q.BlockTrees) (Q : Book q.F q.U) :=
  ∀ J ∈ q.blocks.blocks, SearchTree (q.heavyPool J) (q.endPrice Q J) (B.heavy J)

theorem ordered_trees : ∃ B : q.BlockTrees, B.Ordered Q := by
  have h : ∀ J, ∃ H, SearchTree (q.heavyPool J) (q.endPrice Q J) H :=
    fun J => kruskal (inter_subset_right.trans ((q.block_sub J).trans q.F_sub)) _
  choose H hH using h
  obtain ⟨B,hB⟩ := q.extend_bases H (fun J _ => ⟨(hH J).sub,(hH J).forest,(hH J).complete⟩)
  exact ⟨B,fun J _ => by rw [hB]; exact hH J⟩

variable {q} {Q}

theorem BlockTrees.Ordered.priority {B : q.BlockTrees} (h : B.Ordered Q)
    (hx : x ∈ subtourLP n) (hq : q.Full) : B.Priority :=
  fun J hj => q.first_search Q hx hq (h J hj)

theorem omitted_priority {p e : Label q.final.card}
    (hH : SearchTree (q.heavyPool J) (q.endPrice Q J) H)
    (hx : x ∈ subtourLP n) (hq : q.Full) (he : e ∉ q.insideLinks J)
    (hp : p ∈ q.heavyPool J) (hs : ¬ Paths.Search.joined (H.erase e) p) :
    Q.average x e ≤ Q.average x p := by
  have h := hH.exchange_le (inter_subset_right.trans ((q.block_sub J).trans q.F_sub)) hp hs
  rw [endPrice,ite_eq_right he,endPrice] at h
  refine h.trans ?_
  split
  · have hh := (mem_inter.mp hp).1
    exact (show (-1:ℝ) ≤ 0 by norm_num).trans (Q.average_range hx (mem_filter.mp hh).1
      (q.prescribed_bound hx hq _ (mem_union_left _ hh))).1
  exact le_rfl

end Bands.Region.Schedule
end Reservations
