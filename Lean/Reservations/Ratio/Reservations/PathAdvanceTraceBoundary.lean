import Reservations.PathAdvanceTraceStops

/-!
# Endpoint stops and the free interior of a trace

The first charged contact can also be the last neighbor itself.
Including this case is important because a failed assignment from an
interior vertex to a terminal tip must then be eligible.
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

def barrier (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (V : Piece n) :=
  q.MainContact H T J V ∨ V ∈ q.terminals J ∧ 2 ≤ q.valence H V

namespace BranchBatch
variable (M : q.BranchBatch H T J)

def boundaryStops := M.traceStops ∪ (M.claimants.filter fun U =>
  ∃ Z ∈ J \ q.isolates J, R.graph.Adj U Z ∧ q.barrier H T J Z)

theorem boundary_exit (hu : U ∈ M.boundaryStops) :
    ∃ e ∈ q.referrals H T J, M.Exit U e := by
  by_cases stopped : U ∈ M.traceStops
  · exact M.trace_exit stopped
  obtain ⟨uc,Z,hz,uz,bad⟩ := mem_filter.mp ((mem_union.mp hu).resolve_left stopped)
  have uj := (mem_sdiff.mp (M.claimant_away uc)).1
  have zj := (mem_sdiff.mp hz).1
  have s : M.OpenTrace U Z := by
    refine ⟨uc,hz,fun V v => ⟨?_,?_,M.no_interior (M.claimant_away uc) hz uz v⟩⟩
    · by_contra no
      exact stopped (mem_filter.mpr ⟨uc,Z,hz,uz,V,v,.inl no⟩)
    exact fun h => stopped (mem_filter.mpr ⟨uc,Z,hz,uz,V,v,.inr h⟩)
  obtain ⟨W,hw,zw,r⟩ := neighbor_of_reachable (q.indexed T) J (mem_erase.mpr ⟨uz.ne,uj⟩)
    (M.path.tree_connected U uj Z zj)
  have wj := (mem_erase.mp hw).2
  have wc : W ∈ q.ordinary ∧ ¬q.MainContact H T J W := by
    by_cases uw : U = W
    · exact uw ▸ M.clean_claim uc
    have w := (StrictlyBetween.first (q.indexed_forest M.path.tree.acyclic) zw wj
      (mem_erase.mpr ⟨uw,uj⟩) r.symm).flip
    exact ⟨(s.2.2 W w).1,(s.2.2 W w).2.1⟩
  have wn : W ∈ J \ q.isolates J := mem_sdiff.mpr ⟨wj,fun hi =>
    (mem_sdiff.mp (mem_filter.mp hi).1).2 wc.1⟩
  have heavy := M.path.nonisolate_link wn wc.2 zw.symm (mem_sdiff.mp hz).2 (.refl Z)
  have bad' : Z ∉ q.ordinary ∨ q.MainContact H T J Z :=
    bad.elim Or.inr fun h => Or.inl (mem_sdiff.mp h.1).2
  obtain ⟨i,j,iv,jw,adj⟩ := heavy.symm
  have label : Sym2.map q.U s(i,j) = s(Z,W) := by simp [iv,jw]
  refine ⟨s(i,j),mem_biUnion.mpr ⟨Z,zj,?_⟩,Z,W,s,uz.ne,bad',wc.1,wc.2,r,label⟩
  unfold Schedule.barrier at bad
  rw [referralsAt,ite_eq_left bad]
  exact mem_filter.mpr ⟨(edgeGraph_adj.mp adj).1,by rw [label];simp⟩

theorem boundary_count : M.boundaryStops.card ≤ (q.referrals H T J).card := by
  obtain ⟨P,hp⟩ := M.path.rel.2.1
  obtain ⟨i,_⟩ := q.U_onto (q.ordinary_final (mem_inter.mp hp).2)
  let _ : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  choose! key good loc using fun U hu => M.boundary_exit (U:=U) hu
  refine card_le_card_of_injOn key good ?_
  intro U hu V hv eq
  exact M.exit_unique (loc U hu) (eq ▸ loc V hv)

theorem boundary_clear (uc : U ∈ M.claimants) (free : U ∉ M.boundaryStops)
    (hz : Z ∈ J \ q.isolates J) (uz : R.graph.Adj U Z) : ¬q.barrier H T J Z :=
  fun h => free (mem_union_right _ (mem_filter.mpr ⟨uc,Z,hz,uz,h⟩))

theorem tip_leaf (uc : U ∈ M.claimants) (free : U ∉ M.boundaryStops)
    (hz : Z ∈ J \ q.isolates J) (uz : R.graph.Adj U Z) (adj : (q.indexed H).Adj V Z)
    (no : Z ∉ q.ordinary) :
    q.LeafAt H J Z V ∧ ¬q.MainContact H T J Z := by
  have bar := M.boundary_clear uc free hz uz
  have tz : Z ∈ q.terminals J := mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,no⟩
  have low : q.valence H Z ≤ 1 := Nat.le_of_not_gt fun h => bar (.inr ⟨tz,h⟩)
  rw [q.neighbor_valence (M.path.base.sub.trans inter_subset_right)] at low
  refine ⟨⟨tz,?_⟩,fun h => bar (.inl h)⟩
  have vj := (mem_usable.mp (q.basis_core M.path.rel.1 M.path.base adj.symm)).1
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (mem_filter.mpr ⟨vj,adj.symm⟩)) (by rw [card_singleton];exact low)).symm

theorem free_interval (he : e ∈ M.fiber U) (ok : q.branchEligible H T J U (M.tip e))
    (free : U ∉ M.boundaryStops) :
    ∃ Z I, q.TwinSegment J U (M.tip e) Z I ∧ M.tip e ∉ I ∧ I ⊆ M.free ∧
      ¬q.barrier H T J Z := by
  have uc : U ∈ M.claimants := mem_filter.mpr
    ⟨mem_filter.mpr ⟨(M.assigned he).owner,e,he⟩,e,he,ok⟩
  obtain ⟨Z,I,s,xn,inside⟩ := M.trace_segment he ok (fun h => free (mem_union_left _ h))
  have hz := mem_sdiff.mpr ⟨s.tip,s.apart⟩
  have uz := (q.neighbors_mem s.supported).2
  refine ⟨Z,I,s,xn,?_,M.boundary_clear uc free hz uz⟩
  intro V hv
  refine mem_sdiff.mpr ⟨s.inside hv,?_⟩
  intro owner
  obtain ⟨f,hf⟩ := (mem_filter.mp owner).2
  have a := M.assigned hf
  apply (inside V hv).1
  refine mem_filter.mpr ⟨owner,f,hf,(inside V hv).2,?_⟩
  have near := q.usable_neighbors (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1) _ a.usable_link
  rcases mem_insert.mp (s.closed V hv near) with eq|h
  · exact .inl (eq.symm ▸ (M.clean_claim uc).1)
  rcases mem_insert.mp h with eq|h
  · by_cases o : M.tip f ∈ q.ordinary
    · exact .inl o
    exact .inr (M.tip_leaf uc free (Z:=M.tip f) (eq.symm ▸ hz) (eq.symm ▸ uz) a.adj o)
  exact .inl (mem_inter.mp (s.inside h)).2

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.boundary_count
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.free_interval
