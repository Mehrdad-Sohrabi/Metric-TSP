import Reservations.PathAdvanceTraceNext

/-!
# Every charged isolate has a unique ordinary attachment vertex

Advance along the path to the isolate as far as possible while
remaining on an open trace ending at a non-main ordinary vertex.
If an intervening claimant blocks progress, the chord must enter
its own pendant set. Otherwise the next edge leaves the heavy
forest or reaches a leaf terminal.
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

namespace BranchBatch
variable (M : q.BranchBatch H T J)

theorem follows_pendant (wi : W ∈ q.isolates J) (hu : U ∈ M.traceSingles)
    (blocks : ∀ V, StrictlyBetween (q.indexed T) J U W V → V ∈ M.claimants →
      W ∈ q.pendantSet H T J V) :
    ∃ V, W ∈ q.pendantSet H T J V ∧ M.OpenTrace U V ∧ ¬q.barrier H T J V := by
  have uc := M.trace_sub hu
  have uj := (mem_sdiff.mp (M.claimant_away uc)).1
  have wj := (mem_sdiff.mp (mem_filter.mp wi).1).1
  let I := J.filter fun V => M.OpenTrace U V ∧ V ∈ q.ordinary ∧
    ¬q.MainContact H T J V ∧ (V = U ∨ StrictlyBetween (q.indexed T) J U W V)
  have home : U ∈ I := mem_filter.mpr ⟨uj,M.open_origin uc,(M.clean_claim uc).1,
    (M.clean_claim uc).2,.inl rfl⟩
  obtain ⟨V,hv,least⟩ := exists_min_image I
    (fun V => (cluster (q.indexed T) (J.erase V) W).card) ⟨U,home⟩
  obtain ⟨vj,s,vo,vm,route⟩ := mem_filter.mp hv
  refine ⟨V,?_,s,fun bad => bad.elim vm (fun h => (mem_sdiff.mp h.1).2 vo)⟩
  by_contra avoid
  have vc (ne : V ≠ U) : V ∉ M.claimants := by
    intro claim
    exact avoid (blocks V (route.resolve_left ne) claim)
  have wv : W ∈ J.erase V := mem_erase.mpr
    ⟨fun h => (mem_sdiff.mp (mem_filter.mp wi).1).2 (h ▸ vo),wj⟩
  obtain ⟨X,hx,vx,wx⟩ := neighbor_of_reachable (q.indexed T) J wv
    (M.path.tree_connected W wj V vj)
  have heavy : (q.indexed H).Adj V X := by
    by_contra no
    exact avoid (M.path.extra_branch (mem_inter.mpr ⟨vj,vo⟩) vm vx no wx.symm)
  have neq : W ≠ X := fun e => q.isolate_no_heavy M.path.rel.1 M.path.base (e ▸ wi) heavy.symm
  have x := StrictlyBetween.first (q.indexed_forest M.path.tree.acyclic) vx (mem_erase.mp hx).2
    (mem_erase.mpr ⟨neq,wj⟩) wx.symm
  have x' : StrictlyBetween (q.indexed T) J U W X := by
    rcases route with rfl | v
    · exact x
    exact (v.flip.before M.path.tree_connected wj x.flip).flip
  have uv : (remaining (q.indexed T) (J.erase X)).Reachable U V := by
    rcases route with rfl | v
    · exact .refl _
    exact (v.flip.fork uj hx wx M.path.tree_connected).symm
  have op := M.open_next s vo vm vc heavy
  have clear := M.visible_next hu op x'.2.1.symm vo vm heavy.symm uv
  have main : ¬q.MainContact H T J X := fun h => clear (.inl h)
  by_cases xo : X ∈ q.ordinary
  · have hit : X ∈ I := mem_filter.mpr ⟨x.1,op,xo,main,.inr x'⟩
    exact (least X hit).not_gt (x.flip.closer M.path.tree_connected wj)
  have tx : X ∈ q.terminals J := mem_sdiff.mpr ⟨x.1,xo⟩
  have low : q.valence H X ≤ 1 := Nat.le_of_not_gt fun h => clear (.inr ⟨tx,h⟩)
  rw [q.neighbor_valence (M.path.base.sub.trans inter_subset_right)] at low
  have leaf : q.LeafAt H J X V :=
    ⟨tx,(eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨vj,heavy.symm⟩)) (by rw [card_singleton]; exact low)).symm⟩
  obtain ⟨C,hc,h⟩ := (q.branch_sub M.path.rel.1 M.path.base M.path.keeps leaf main
    (mem_cluster.mpr ⟨wv,wx.symm⟩)).resolve_left neq
  exact avoid (mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨hc.1,vo,X,hc,.inr leaf⟩,h⟩)


theorem reaches_pendant (wi : W ∈ q.isolates J) (hu : U ∈ M.traceSingles)
    (uw : R.graph.Adj U W) :
    ∃ V, W ∈ q.pendantSet H T J V ∧ M.OpenTrace U V ∧ ¬q.barrier H T J V := by
  have uc := M.trace_sub hu
  have ue := M.claimant_away uc
  have uj := (mem_sdiff.mp ue).1
  have wj := (mem_sdiff.mp (mem_filter.mp wi).1).1
  refine M.follows_pendant wi hu ?_
  intro V between claim
  obtain ⟨_,e,he,ok⟩ := mem_filter.mp claim
  by_contra avoid
  exact between.2.2.2 ((M.assigned he).outside_chord ok uj wj between.2.1.symm
    between.2.2.1.symm (fun h => (mem_sdiff.mp ue).2 (q.pendantSet_sub h)) avoid uw)

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.reaches_pendant
