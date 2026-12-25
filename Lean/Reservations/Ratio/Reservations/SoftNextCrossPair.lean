import Reservations.SoftNextIncidenceExact

/-! # The completion contains a link between the two nontrivial classes -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}
variable {X : Piece n}
namespace FiveBlock
variable (g : q.FiveBlock H T J X)
include g

theorem unique_contact (hp : p ∈ q.terminalContacts H T J)
    (hr : r ∈ q.terminalContacts H T J) : p = r :=
  card_le_one.mp (by have := g.contacts;omega : (q.terminalContacts H T J).card ≤ 1) _ hp _ hr

theorem cross_ends (hk : K ∈ q.heavyClasses H J) (hm : M ∈ q.heavyClasses H J)
    (ne : K ≠ M) (hu : u ∈ K) (hv : v ∈ M) (edge : (q.indexed T).Adj u v)
    (term : u ∈ q.terminals J) :
    v ∈ q.ordinary ∧ (q.marked J).card = 4 ∧ ∀ y, (q.indexed T).Adj X y → y ∈ q.ordinary := by
  have k := g.local_pair hk
  have m := g.local_pair hm
  have no : ¬(q.indexed H).Adj u v := fun e =>
    disjoint_left.mp (distinct_classes k.comp m.comp ne)
      (component_adj k.comp hu (component_sub m.comp hv) e) hv
  have nx : u ≠ X := fun e => g.xout hk (e ▸ hu)
  have ny : v ≠ X := fun e => g.xout hm (e ▸ hv)
  have mem := g.fresh term nx edge no
  have := card_pos.mpr (show (q.terminalContacts H T J).Nonempty from ⟨_,mem⟩)
  refine ⟨by_contra (fun nn => edge.ne (g.unique_contact mem (g.fresh
    (mem_sdiff.mpr ⟨component_sub m.comp hv,nn⟩) ny edge.symm (fun e => no e.symm)))),
    by have := g.contacts; omega,?_⟩
  intro y e
  have no' : ¬(q.indexed H).Adj y X := fun e =>
    q.isolated_out g.rel.1 g.hh.1.sub
      (q.vertices_of_adj (g.hh.1.sub.trans inter_subset_right) e).2 g.isolated
  by_contra hn
  have et := g.fresh (mem_sdiff.mpr ⟨(q.indexed_local g.t.sub e).2,hn⟩) e.ne.symm e.symm no'
  have eq := g.unique_contact mem et
  subst y
  exact ny (g.unique_fresh term nx edge no e.symm no')

theorem at_center : ∃ u, (q.indexed T).Adj X u := by
  have h := g.xdegree
  rw [q.neighbor_valence g.t.sub] at h
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (J.filter ((q.indexed T).Adj X)).card by omega)
  exact ⟨y,(mem_filter.mp hy).2⟩

theorem cross_link (hk : K ∈ q.heavyClasses H J) (hm : M ∈ q.heavyClasses H J)
    (ne : K ≠ M) (eq : q.heavyClasses H J = {K,M}) :
    ∃ u ∈ K, ∃ v ∈ M, (q.indexed T).Adj u v := by
  have k := g.local_pair hk
  have m := g.local_pair hm
  obtain ⟨y,xy⟩ := g.at_center
  have yj := (q.indexed_local g.t.sub xy).2
  have con : connectedOn (q.indexed T) (J.erase X) := by
    refine suppress le_rfl (q.block_spanning (mem_filter.mp g.rel.1).1 g.t)
      (mem_erase.mpr ⟨xy.ne.symm,yj⟩) ?_
    intro z hz ez
    have h := g.xdegree
    rw [q.neighbor_valence g.t.sub] at h
    have yz := card_le_one.mp h.le _ (mem_filter.mpr ⟨yj,xy⟩) _
      (mem_filter.mpr ⟨(mem_erase.mp hz).2,ez⟩)
    rw [yz]
  have sub : K ⊂ J.erase X := by
    refine ⟨fun _ hu => mem_erase.mpr ⟨fun e => g.xout hk (e ▸ hu),component_sub k.comp hu⟩,?_⟩
    obtain ⟨u,hu⟩ := component_nonempty m.comp
    exact fun h => disjoint_left.mp (distinct_classes k.comp m.comp ne) (h (mem_erase.mpr
      ⟨fun e => g.xout hm (e ▸ hu),component_sub m.comp hu⟩)) hu
  obtain ⟨u,hu,v,hv,e,no⟩ := cross_of_connected con sub (component_nonempty k.comp)
  exact ⟨u,hu,v,(g.partition eq (mem_erase.mp hv).2 (mem_erase.mp hv).1).resolve_left no,e⟩

end FiveBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.FiveBlock.cross_link
