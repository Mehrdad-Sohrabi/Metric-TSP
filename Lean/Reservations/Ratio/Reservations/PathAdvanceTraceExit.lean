import Reservations.PathAdvanceTraceUnique

/-!
# The first obstruction occurs at a genuine referral

The neighbor just before the first obstruction is ordinary and has
no main contact. Its edge to the stop is retained. A terminal stop
without a main contact has a second retained edge beyond it.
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

def traceStops := M.claimants.filter fun U =>
  ∃ Z ∈ J \ q.isolates J, R.graph.Adj U Z ∧
    ∃ V, StrictlyBetween (q.indexed T) J U Z V ∧ (V ∉ q.ordinary ∨ q.MainContact H T J V)

theorem clean_claim (hu : U ∈ M.claimants) :
    U ∈ q.ordinary ∧ ¬q.MainContact H T J U := by
  obtain ⟨_,e,he,ok⟩ := mem_filter.mp hu
  exact ⟨(mem_inter.mp (M.assigned he).owner).2,ok.1⟩

theorem no_interior (hu : U ∈ J \ q.isolates J) (hz : Z ∈ J \ q.isolates J)
    (uz : R.graph.Adj U Z) (v : StrictlyBetween (q.indexed T) J U Z V) :
    V ∉ M.claimants := by
  intro hv
  obtain ⟨_,e,he,ok⟩ := mem_filter.mp hv
  exact v.2.2.2 ((M.assigned he).outside_chord ok (mem_sdiff.mp hu).1 (mem_sdiff.mp hz).1
    v.2.1.symm v.2.2.1.symm (fun h => (mem_sdiff.mp hu).2 (q.pendantSet_sub h))
    (fun h => (mem_sdiff.mp hz).2 (q.pendantSet_sub h)) uz)

theorem first_obstruction (hu : U ∈ M.traceStops) :
    ∃ Z ∈ J \ q.isolates J, ∃ V, StrictlyBetween (q.indexed T) J U Z V ∧
      (V ∉ q.ordinary ∨ q.MainContact H T J V) ∧
      ∀ W, StrictlyBetween (q.indexed T) J U V W →
        W ∈ q.ordinary ∧ ¬q.MainContact H T J W ∧ W ∉ M.claimants := by
  obtain ⟨uc,Z,hz,uz,V,v,bad⟩ := mem_filter.mp hu
  let F := J.filter fun A => StrictlyBetween (q.indexed T) J U Z A ∧
    (A ∉ q.ordinary ∨ q.MainContact H T J A)
  have h : V ∈ F := mem_filter.mpr ⟨v.1,v,bad⟩
  obtain ⟨A,ha,least⟩ := exists_min_image F
    (fun A => (cluster (q.indexed T) (J.erase A) U).card) ⟨V,h⟩
  obtain ⟨_,a,bad'⟩ := mem_filter.mp ha
  refine ⟨Z,hz,A,a,bad',?_⟩
  intro W w
  have off := M.claimant_away uc
  have uj := (mem_sdiff.mp off).1
  have w' := a.before M.path.tree_connected uj w
  have avoid : W ∉ F := fun hw => (least W hw).not_gt (w.closer M.path.tree_connected uj)
  refine ⟨?_,fun main => avoid (mem_filter.mpr ⟨w.1,w',.inr main⟩),M.no_interior off hz uz w'⟩
  by_contra no
  exact avoid (mem_filter.mpr ⟨w.1,w',.inl no⟩)

include M in
theorem qualifies (hz : Z ∈ J \ q.isolates J)
    (v : StrictlyBetween (q.indexed T) J U Z V)
    (bad : V ∉ q.ordinary ∨ q.MainContact H T J V)
    (bv : (q.indexed H).Adj W V)
    (uw : (remaining (q.indexed T) (J.erase V)).Reachable U W) :
    q.MainContact H T J V ∨ (V ∈ q.terminals J ∧ 2 ≤ q.valence H V) := by
  by_cases main : q.MainContact H T J V
  · exact .inl main
  have vj : V ∈ J \ q.isolates J := mem_sdiff.mpr ⟨v.1,fun hi =>
    q.isolate_no_heavy M.path.rel.1 M.path.base hi bv.symm⟩
  have zj := (mem_sdiff.mp hz).1
  have zv := mem_erase.mpr ⟨v.2.2.1.symm,zj⟩
  obtain ⟨D,hd,vd,zd⟩ := neighbor_of_reachable (q.indexed T) J zv
    (M.path.tree_connected Z zj V v.1)
  have heavy := M.path.nonisolate_link vj main vd (mem_sdiff.mp hz).2 zd
  have ne : W ≠ D := by
    intro eq
    subst D
    exact v.2.2.2 (uw.trans zd.symm)
  refine .inr ⟨mem_sdiff.mpr ⟨v.1,bad.resolve_right main⟩,?_⟩
  rw [q.neighbor_valence (M.path.base.sub.trans inter_subset_right)]
  have wj := (mem_usable.mp (q.basis_core M.path.rel.1 M.path.base bv.symm)).1
  exact one_lt_card.mpr ⟨W,mem_filter.mpr ⟨wj,bv.symm⟩,D,
    mem_filter.mpr ⟨(mem_erase.mp hd).2,heavy⟩,ne⟩

def Exit (U : Piece n) (e : Label q.final.card) : Prop :=
  ∃ V W, M.OpenTrace U V ∧ U ≠ V ∧
    (V ∉ q.ordinary ∨ q.MainContact H T J V) ∧ W ∈ q.ordinary ∧ ¬q.MainContact H T J W ∧
    (remaining (q.indexed T) (J.erase V)).Reachable U W ∧ Sym2.map q.U e = s(V,W)

theorem trace_exit (hu : U ∈ M.traceStops) :
    ∃ e ∈ q.referrals H T J, M.Exit U e := by
  have uc := (mem_filter.mp hu).1
  have uj := (mem_sdiff.mp (M.claimant_away uc)).1
  obtain ⟨Z,hz,V,v,bad,clean⟩ := M.first_obstruction hu
  obtain ⟨W,hw,vw,r⟩ := neighbor_of_reachable (q.indexed T) J (mem_erase.mpr ⟨v.2.1.symm,uj⟩)
    (M.path.tree_connected U uj V v.1)
  have wj := (mem_erase.mp hw).2
  have wc : W ∈ q.ordinary ∧ ¬q.MainContact H T J W := by
    by_cases uw : U = W
    · exact uw ▸ M.clean_claim uc
    have w := (StrictlyBetween.first (q.indexed_forest M.path.tree.acyclic) vw wj
      (mem_erase.mpr ⟨uw,uj⟩) r.symm).flip
    exact ⟨(clean W w).1,(clean W w).2.1⟩
  have wn : W ∈ J \ q.isolates J := mem_sdiff.mpr ⟨wj,fun hi =>
    (mem_sdiff.mp (mem_filter.mp hi).1).2 wc.1⟩
  have heavy := M.path.nonisolate_link wn wc.2 vw.symm (mem_sdiff.mp hz).2
    (v.fork (mem_sdiff.mp hz).1 hw r M.path.tree_connected).symm
  have qualifies := M.qualifies hz v bad heavy r
  have vi : V ∈ J \ q.isolates J := mem_sdiff.mpr ⟨v.1,fun hi =>
    q.isolate_no_heavy M.path.rel.1 M.path.base hi heavy.symm⟩
  have trace : M.OpenTrace U V := ⟨uc,vi,clean⟩
  obtain ⟨i,j,iv,jw,adj⟩ := heavy.symm
  have label : Sym2.map q.U s(i,j) = s(V,W) := by simp [iv,jw]
  refine ⟨s(i,j),mem_biUnion.mpr ⟨V,v.1,?_⟩,V,W,trace,v.2.1.symm,bad,wc.1,wc.2,r,label⟩
  rw [referralsAt,ite_eq_left qualifies]
  exact mem_filter.mpr ⟨(edgeGraph_adj.mp adj).1,by rw [label];simp⟩

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.trace_exit
