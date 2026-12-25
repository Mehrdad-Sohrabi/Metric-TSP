import Reservations.PathNextActual
import Reservations.PathInnerBridges
import Reservations.PathMainStops

/-!
# Retention of both incident links at every ordinary candidate

If an incident heavy link were omitted, the retained forest path
to its opposite end would have to start with the candidate. For
an inner failure this contradicts the bridge property. For an outer
candidate it contradicts the terminal leaf property.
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

theorem bypass_inner
    (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    (hu : U ∈ J ∩ q.ordinary) (hx : X ∈ q.ordinary)
    (he : e ∈ H \ q.trialEdges T J) (eq : Sym2.map q.U e = s(U,X))
    (ha : (q.indexed H).Adj U X)
    (hv : V ∈ usable R.graph J U) (vx : V ≠ X)
    (hr : (remaining (q.indexed H) (J.erase U)).Reachable X V) : False := by
  obtain ⟨uj,uo⟩ := mem_inter.mp hu
  have core := q.ordinary_link hj uj uo hv
  have hj' := q.blocks.sub _ (mem_filter.mp hj).1
  obtain ⟨i,j,rfl,rfl,hadj⟩ := ha
  have ee : e = s(i,j) := Sym2.map.injective q.U_inj eq
  subst e
  have inner : s(i,j) ∈ q.innerMiss H T J := by
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp he).1,
      mem_filter.mpr ⟨hh.sub (mem_sdiff.mp he).1,?_⟩⟩,(mem_sdiff.mp he).2⟩
    intro k hk
    rcases Sym2.mem_iff.mp hk with rfl|rfl
    · exact uo
    exact hx
  have bridge := (mem_filter.mp (inner_bridges hj hh ht keep inner)).2
  let D := (q.heavyPool J).erase s(i,j)
  have rv : (remaining (q.indexed D) J).Reachable (q.U j) V := by
    refine hr.mono ?_
    rintro A B ⟨⟨u,v,rfl,rfl,hab⟩,ua,vb⟩
    have hne : s(u,v) ≠ s(i,j) := by
      intro w
      rcases Sym2.eq_iff.mp w with h|h
      · exact (mem_erase.mp ua).1 (congrArg q.U h.1)
      exact (mem_erase.mp vb).1 (congrArg q.U h.2)
    exact ⟨q.indexed_adj.mpr (edgeGraph_adj.mpr
      ⟨mem_erase.mpr ⟨hne,hh.sub (edgeGraph_adj.mp hab).1⟩,hab.ne⟩),
      (mem_erase.mp ua).2,(mem_erase.mp vb).2⟩
  have uv : (q.indexed D).Adj (q.U i) V := by
    obtain ⟨k,hk⟩ := q.U_onto (hj' (mem_usable.mp hv).1)
    subst V
    have hne : s(i,k) ≠ s(i,j) := by
      intro h
      rcases Sym2.eq_iff.mp h with h|h
      · exact vx (congrArg q.U h.2)
      exact hadj.ne h.1
    have ha := q.indexed_adj.mp core
    exact q.indexed_adj.mpr (edgeGraph_adj.mpr
      ⟨mem_erase.mpr ⟨hne,(edgeGraph_adj.mp ha).1⟩,ha.ne⟩)
  have path : (edgeGraph D).Reachable i j := by
    apply q.indexed_reach.mpr
    refine (SimpleGraph.Adj.reachable ?_).trans (rv.symm.mono (remaining_mono _ hj'))
    exact ⟨uv,hj' uj,hj' (mem_usable.mp hv).1⟩
  apply isBridge_iff.mp bridge
  refine path.mono ?_
  intro a b h
  obtain ⟨hd,ne⟩ := edgeGraph_adj.mp h
  exact deleteEdges_adj.mpr ⟨edgeGraph_adj.mpr ⟨(mem_erase.mp hd).2,ne⟩,
    fun h => (mem_erase.mp hd).1 (Set.mem_singleton_iff.mp h)⟩

theorem candidate_full (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    (hu : U ∈ J ∩ q.ordinary) (he : e ∈ H \ q.trialEdges T J)
    (eq : Sym2.map q.U e = s(U,X)) (ha : (q.indexed H).Adj U X)
    (tip : X ∈ q.ordinary ∨ q.LeafAt H J X U) :
    Residual.FullAt R.graph (q.indexed H) J U := by
  obtain ⟨uj,uo⟩ := mem_inter.mp hu
  have deg := q.ordinary_degree (mem_filter.mp hj).1 uj uo
  refine ⟨uj,deg,fun V hv => ⟨q.basis_core hj hh,?_⟩⟩
  intro uv
  by_contra nv
  have vx : V ≠ X := fun eq => nv (eq.symm ▸ ha)
  have pair : usable R.graph J U = {V,X} := by
    refine (eq_of_subset_of_card_le (insert_subset uv
      (singleton_subset_iff.mpr (q.basis_core hj hh ha))) ?_).symm
    rw [deg,card_pair vx]
  have hv' := mem_erase.mpr ⟨(mem_usable.mp uv).2.1.ne.symm,hv⟩
  have route := (q.basis_join hh hj uj uo uv).symm
  obtain ⟨W,_,hw,hr⟩ := neighbor_of_reachable (q.indexed H) J hv' route
  have inc := q.basis_core hj hh hw
  rw [pair,mem_insert,mem_singleton] at inc
  have wx := inc.resolve_left (fun h => nv (h ▸ hw))
  subst W
  rcases tip with ordinary|leaf
  · exact bypass_inner hj hh ht keep hu ordinary he eq ha uv vx hr.symm
  obtain ⟨D,hd,ad,_⟩ := neighbor_of_reachable (q.indexed H) (J.erase U)
    (mem_erase.mpr ⟨vx,hv'⟩) hr
  have mem : D ∈ J.filter ((q.indexed H).Adj X) :=
    mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp hd).2).2,ad⟩
  rw [leaf.2] at mem
  exact (mem_erase.mp (mem_erase.mp hd).2).1 (mem_singleton.mp mem)

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.candidate_full
