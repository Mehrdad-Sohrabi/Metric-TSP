import CloudFlexBRegion
import CloudFlexBOrdered

/-!
# One priority scan for both regional price searches

The scan locks the internal edges of the covering tree, orders the remaining
heavy edges by average premium, then processes light edges by capped quote.
The proof allows any numbering and any implementation of the priority scan.
-/
noncomputable section
namespace Reservations.Paper.Basis.ScanPrice
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic Paths.Search Paths.Polygon.Problem Bands Region.Schedule SimpleGraph
set_option maxHeartbeats 2200000
set_option maxRecDepth 8800

variable {m : ℕ} {T F G I : Labels m} {z : Vec m}

theorem strict (hi : spans T I) (h : ∀ v, spans T (I ∪ above G z v)) (t : ℝ) :
    spans T (I ∪ below G (-z) t) := by
  by_cases ex : (below G (-z) t).Nonempty
  · obtain ⟨e,he,lo⟩ := exists_min_image (below G (-z) t) z ex
    have eq : below G (-z) t = above G z (z e) := by
      refine Subset.antisymm (fun f hf => mem_filter.mpr ⟨(mem_filter.mp hf).1,lo _ hf⟩) ?_
      exact fun f hf => mem_filter.mpr ⟨(mem_filter.mp hf).1,
        (neg_le_neg (mem_filter.mp hf).2).trans_lt (mem_filter.mp he).2⟩
    rw [eq]
    exact h _
  rw [not_nonempty_iff_eq_empty.mp ex,union_empty]
  exact hi

theorem shrink (h : spans T F) (hs : G ⊆ F) (hk : T ∩ F ⊆ G) :
    spans T G := by
  funext i j
  apply propext
  refine ⟨fun p => p.mono (edgeGraph_mono inter_subset_right),fun p => ?_⟩
  have path : (edgeGraph (T ∩ F)).Reachable i j := by
    rw [h]
    exact p.mono (edgeGraph_mono hs)
  exact path.mono (edgeGraph_mono (subset_inter inter_subset_left hk))

theorem zero_rank {t : ℝ} (h : ∀ e ∈ G, t ≤ z e) : spans T (below G z t) := by
  have eq : below G z t = ∅ := eq_empty_iff_forall_notMem.mpr fun e he =>
    (h e (mem_filter.mp he).1).not_gt (mem_filter.mp he).2
  rw [eq]
  simp [spans]

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {A B : q.BlockTrees} {Q : Book q.F q.U}
    {Y : Labels q.final.card} {J : Finset (Piece n)}

def initial (A : q.BlockTrees) := A.all ∩ internal q

def score (q : Region.Schedule R R.children) (Q : Book q.F q.U) : Vec q.final.card :=
  fun e => if e ∈ q.heavyEdges then
    (if e ∈ internal q then 1 else -Q.average x e)
    else -Q.rate q.largeBridges paperStop e

def Result (Y : Labels q.final.card) (A : q.BlockTrees) (Q : Book q.F q.U) :=
  Priority Y q.F q.heavyEdges (initial A) (score q Q)

theorem initial_sub : initial A ⊆ q.heavyEdges :=
  inter_subset_right.trans (filter_subset _ _)

theorem begins (ha : A.Priority) (hj : J ∈ q.blocks.blocks) :
    initial A ∩ q.blockEdges J = A.locked J := by
  have sub : A.locked J ⊆ A.all :=
    (inter_subset_left.trans (A.fixed_partial hj)).trans A.fixed_sub
  rw [initial,inter_assoc,internal_eq]
  have tree : Forest (A.locked J) (q.insideLinks J) := (ha J hj).1.restrict (ha J hj).2
  exact closed (((filter_subset _ _).trans inter_subset_right).trans ((q.block_sub J).trans q.F_sub))
    tree inter_subset_right (isAcyclic_of_subset inter_subset_left A.forest.acyclic)
    (subset_inter sub inter_subset_right)

theorem portion (h : Result Y A Q) (ha : A.Priority) (hj : J ∈ q.blocks.blocks) :
    Priority (q.portion Y J) (q.blockEdges J) (q.heavyPool J) (A.locked J) (score q Q) := by
  rw [← begins ha hj]
  exact h.restrict q.F_sub (filter_subset _ _) initial_sub (q.block_sub J)
    ((q.portion_forest h.tree hj).reach)

theorem reverse {e : Label q.final.card} (he : e ∈ q.heavyPool J) :
    (-score q Q) e = q.endPrice Q J e := by
  have hi : e ∈ internal q ↔ e ∈ q.insideLinks J := by
    rw [← internal_eq,mem_inter,and_iff_left (mem_inter.mp he).2]
  simp only [Pi.neg_apply,score,ite_eq_left (mem_inter.mp he).1,hi,endPrice]
  split <;> simp

theorem local_search (h : Result Y A Q) (hx : x ∈ subtourLP n)
    (full : q.Full) (ha : A.Priority) (hj : J ∈ q.blocks.blocks) :
    SearchTree (q.heavyPool J) (q.endPrice Q J) (q.portion Y J ∩ q.heavyPool J) := by
  have p := portion h ha hj
  have f := p.tree.restrict p.heavy
  refine ⟨f.sub,f.acyclic,f.reach,?_⟩
  intro t
  by_cases ht : t ≤ -1
  · apply zero_rank
    intro e he
    by_cases u : e ∈ q.insideLinks J
    · rwa [endPrice,ite_eq_left u]
    have non : 0 ≤ q.endPrice Q J e := le_of_not_gt fun lt => u (by
      rw [← q.first_layer Q hx full J]; exact mem_filter.mpr ⟨he,lt⟩)
    exact ht.trans ((by norm_num : (-1:ℝ) ≤ 0).trans non)
  have eq : A.locked J ∪ below (q.heavyPool J) (-score q Q) t =
      below (q.heavyPool J) (q.endPrice Q J) t := by
    have eq' : below (q.heavyPool J) (-score q Q) t = below (q.heavyPool J) (q.endPrice Q J) t :=
      filter_congr fun _ he => by rw [reverse he]
    rw [eq',union_eq_right]
    intro e he
    have hi := (mem_inter.mp he).2
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,by rw [endPrice,ite_eq_left hi]; exact lt_of_not_ge ht⟩
  have k := strict p.initial p.caps t
  rw [eq] at k
  unfold spans at k
  rw [inter_assoc,inter_eq_right.mpr (show below (q.heavyPool J) (q.endPrice Q J) t ⊆
    q.heavyPool J from filter_subset _ _)]
  exact k

theorem first_scan (h : Result Y A Q) (hx : x ∈ subtourLP n)
    (full : q.Full) (ha : A.Priority) :
    ∃ B : q.BlockTrees, B.Ordered Q ∧ (∀ J ∈ q.blocks.blocks, B.locked J = A.locked J) ∧
      B.fixed = Y ∩ q.heavyEdges := by
  have search := fun J (hj : J ∈ q.blocks.blocks) => local_search h hx full ha hj
  obtain ⟨B,hB⟩ := q.extend_bases (fun J => q.portion Y J ∩ q.heavyPool J)
    (fun J hj => ⟨(search J hj).sub,(search J hj).forest,(search J hj).complete⟩)
  refine ⟨B,fun J hj => by rw [hB];exact search J hj,?_,?_⟩
  · intro J hj
    have p := portion h ha hj
    have k := p.tree.restrict p.initial
    have keep : A.locked J ⊆ q.portion Y J := by
      have f : Forest (A.locked J) (A.locked J) :=
        ⟨Subset.rfl,isAcyclic_of_subset inter_subset_left (A.basis J hj).acyclic,rfl⟩
      have eq := closed ((inter_subset_left.trans (A.basis J hj).sub).trans
        (inter_subset_right.trans ((q.block_sub J).trans q.F_sub))) k
        Subset.rfl f.acyclic k.sub
      exact eq.le.trans inter_subset_left
    have ord : B.Ordered Q := fun J hj => by rw [hB];exact search J hj
    have sub : A.locked J ⊆ B.heavy J := by
      rw [hB]
      exact subset_inter keep (inter_subset_left.trans (A.basis J hj).sub)
    exact closed (((filter_subset _ _).trans inter_subset_right).trans ((q.block_sub J).trans q.F_sub))
      ((ha J hj).1.restrict (ha J hj).2) inter_subset_right
      (isAcyclic_of_subset inter_subset_left (B.basis J hj).acyclic)
      (subset_inter sub inter_subset_right)
  rw [BlockTrees.fixed,hB]
  ext e
  constructor
  · intro he
    obtain ⟨J,_,hJ⟩ := mem_biUnion.mp he
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hJ).1).1,(mem_inter.mp (mem_inter.mp hJ).2).1⟩
  intro he
  obtain ⟨hy,hg⟩ := mem_inter.mp he
  rw [← q.pool_union] at hg
  obtain ⟨J,hj,hg⟩ := mem_biUnion.mp hg
  exact mem_biUnion.mpr ⟨J,hj,mem_inter.mpr ⟨mem_inter.mpr ⟨hy,(mem_inter.mp hg).2⟩,hg⟩⟩

end Reservations.Paper.Basis.ScanPrice
#print axioms Reservations.Paper.Basis.ScanPrice.first_scan
