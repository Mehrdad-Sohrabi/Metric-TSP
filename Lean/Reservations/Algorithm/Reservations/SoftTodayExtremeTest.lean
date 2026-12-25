import Reservations.SoftTodayExtremes

/-!
# The ordinary end link at an extreme marked terminal succeeds
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3600000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H : Labels q.final.card} {p t : Piece n}

def endTrial (q : Schedule R R.children) (H : Labels q.final.card) (J : Finset (Piece n))
    (p : Piece n) (e : Label q.final.card) : Prop :=
  e ∈ H ∧ ∃ u, p ∈ q.options H J u ∧ Sym2.map q.U e = s(u,p)

theorem extreme_terminal (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest H (q.blockEdges J)) (hn : 2 ≤ (q.terminals J).card)
    (root : t ∈ q.terminals J) :
    ∃ p ∈ q.terminals J, p ≠ t ∧ (p ∈ q.marked J → ∃ e, q.endTrial H J p e) := by
  have hb := (mem_filter.mp hj).1
  have hc := q.block_spanning hb ht
  have sub := q.indexed_le (ht.sub.trans (q.block_sub J))
  have ac := q.indexed_forest ht.acyclic
  have tj := (mem_sdiff.mp root).1
  obtain ⟨p,hp,ne,others⟩ := extreme_exists hc (T:=q.terminals J) sdiff_subset hn root
  refine ⟨p,hp,ne,?_⟩
  intro mark
  obtain ⟨pj,npo⟩ := mem_sdiff.mp hp
  obtain ⟨u,hu,pu,tu⟩ := neighbor_of_reachable (q.indexed H) J
    (mem_erase.mpr ⟨ne.symm,tj⟩) (hc _ tj _ pj)
  have uo := (q.basis_touches hh pu).resolve_left npo
  have uj := (mem_erase.mp hu).2
  have ut : u ≠ t := fun eq => (mem_sdiff.mp root).2 (eq ▸ uo)
  have tr : t ∈ J.erase p := mem_erase.mpr ⟨ne.symm,tj⟩
  obtain ⟨z,hz,uz,_⟩ := neighbor_of_reachable (q.indexed H) (J.erase p)
    (mem_erase.mpr ⟨ut.symm,tr⟩) tu
  have zp := (mem_erase.mp (mem_erase.mp hz).2).1
  have de := q.ordinary_degree hb uj uo
  have eq : usable R.graph J u = {p,z} := by
    symm
    refine eq_of_subset_of_card_le ?_ (by rw [de,card_pair zp.symm])
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact q.indexed_pool_core hj (q.indexed_mono hh.sub pu.symm)
    rw [mem_singleton.mp h]
    exact q.indexed_pool_core hj (q.indexed_mono hh.sub uz)
  have a : Interior R.graph (q.indexed H) J u p z := by
    refine ⟨uj,eq,zp.symm,?_,forest_split ac pu.symm uz zp.symm⟩
    intro v _ adj
    have hv := q.indexed_pool_core hj (q.indexed_mono hh.sub adj)
    rwa [eq,mem_insert,mem_singleton] at hv
  have test := a.marked_leaf_test (mem_filter.mp hj).2 hc sub (mem_filter.mp mark).2.2.2.1
    (by
      intro v hv pv vp
      have vj := (mem_erase.mp hv).2
      apply q.ordinary_degree hb vj
      by_contra h
      have path := tu.symm.trans (others v (mem_sdiff.mpr ⟨vj,h⟩) vp)
      exact alone_side ac pu.symm path pv hv vp)
  obtain ⟨e,he,eq⟩ := OnTree.realizes pu.symm
  exact ⟨e,he,u,q.options_mem.mpr ⟨pj,uo,z,a,test⟩,eq⟩

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.extreme_terminal
