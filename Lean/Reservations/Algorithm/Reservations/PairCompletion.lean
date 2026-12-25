import Reservations.RegionalCompletion

/-! # Insisting on each removed pair in the completed tree -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Bands.Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

def nearEnd (a : q.steps) := (R.childAt_onto
  ((q.selected a a.property).sub (q.selected a a.property).left)).choose
def farEnd (a : q.steps) := (R.childAt_onto
  ((q.selected a a.property).sub (q.selected a a.property).right)).choose

def pairEdge (a : q.steps) := s(q.nearEnd a,q.farEnd a)

theorem near_eq (a : q.steps) : R.childAt (q.nearEnd a) = a.val.U :=
  (R.childAt_onto ((q.selected a a.property).sub (q.selected a a.property).left)).choose_spec

theorem far_eq (a : q.steps) : R.childAt (q.farEnd a) = a.val.V :=
  (R.childAt_onto ((q.selected a a.property).sub (q.selected a a.property).right)).choose_spec

theorem pair_full (a : q.steps) : q.pairEdge a ∈ R.fullEdges := by
  rw [pairEdge,R.mem_fullEdges,q.near_eq,q.far_eq]
  exact (q.selected a a.property).adj

theorem near_out (a : q.steps) : R.childAt (q.nearEnd a) ∉ q.final := by
  rw [q.near_eq]
  exact q.end_not_final a.property (mem_insert_self ..)

theorem fresh_end (a : q.steps) (A : Labels q.final.card) {e}
    (he : e ∈ q.liftEdges A) : q.nearEnd a ∉ e := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp he
  intro hm
  obtain ⟨i,_,hi⟩ := Sym2.mem_map.mp hm
  apply q.near_out a
  rw [← hi,q.reinsert_eq]
  exact q.U_mem i

theorem own_pair {a b : q.steps} (hm : q.nearEnd a ∈ q.pairEdge b) : a = b := by
  by_contra h
  have hd := q.disjoint a.property b.property (fun h' => h (Subtype.ext h'))
  apply disjoint_left.mp hd (show a.val.U ∈ a.val.ends from mem_insert_self ..)
  rw [← q.near_eq a]
  rcases Sym2.mem_iff.mp hm with h|h
  · rw [h,q.near_eq]
    exact mem_insert_self ..
  rw [h,q.far_eq]
  exact mem_insert_of_mem (mem_singleton_self _)

theorem pair_injective : Function.Injective q.pairEdge := by
  intro a b he
  apply q.own_pair
  rw [← he]
  exact Sym2.mem_mk_left ..

theorem pair_acyclic (B : q.BlockTrees) (D : Finset q.steps) :
    (edgeGraph (q.liftEdges B.all ∪ D.image q.pairEdge)).IsAcyclic := by
  induction D using Finset.induction_on with
  | empty =>
    rw [image_empty,union_empty]
    exact q.lift_acyclic B.forest.acyclic
  | @insert a D hn ih =>
    have ne : q.nearEnd a ≠ q.farEnd a := (R.fullEdges_adj.mpr (R.mem_fullEdges.mp (q.pair_full a))).ne
    have hh : ¬(edgeGraph (q.liftEdges B.all ∪ D.image q.pairEdge)).Reachable
        (q.nearEnd a) (q.farEnd a) := by
      rintro ⟨p⟩
      obtain ⟨b,hb,_⟩ := p.exists_eq_cons_of_ne ne
      rcases mem_union.mp (edgeGraph_adj.mp hb).1 with h|h
      · exact q.fresh_end a _ h (Sym2.mem_mk_left ..)
      obtain ⟨t,ht,he⟩ := mem_image.mp h
      exact hn ((q.own_pair (show q.nearEnd a ∈ q.pairEdge t by rw [he]; exact Sym2.mem_mk_left ..)).symm ▸ ht)
    refine IsAcyclic.anti ?_ (ih.sup_edge_of_not_reachable hh)
    rw [image_insert,union_insert]
    intro i j h
    obtain ⟨he,hne⟩ := edgeGraph_adj.mp h
    rw [sup_adj,edge_adj]
    rcases mem_insert.mp he with he|he
    · exact Or.inr ⟨Sym2.eq_iff.mp he,hne⟩
    exact Or.inl (edgeGraph_adj.mpr ⟨he,hne⟩)

theorem pair_complete (B : q.BlockTrees) :
    ∃ E : Completion B, ∀ a, q.pairEdge a ∈ E.added := by
  have h : q.liftEdges B.all ∪ q.steps.attach.image q.pairEdge ⊆ R.fullEdges :=
    union_subset (q.lift_sub B.sub) (image_subset_iff.mpr fun a _ => q.pair_full a)
  obtain ⟨A,hA,hs⟩ := Paths.Graphic.extend R.fullEdges_sub h (q.pair_acyclic B _)
  refine ⟨⟨A,hA,subset_union_left.trans hs⟩, fun a => mem_sdiff.mpr ⟨hs ?_,?_⟩⟩
  · exact mem_union_right _ (mem_image_of_mem _ (mem_attach _ _))
  exact fun he => q.fresh_end a _ he (Sym2.mem_mk_left ..)

end Reservations.Bands.Region.Schedule

