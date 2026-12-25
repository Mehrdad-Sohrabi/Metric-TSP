import Reservations.SoftNextClosed

/-!
# A marked isolated terminal in a fully marked four-terminal block

The three other terminals all see the isolate. A chord to an ordinary
vertex would leave two sides, each with at least two of those terminals.
Consequently every string has a bypass through the isolate that excludes
any extra ordinary contact.
-/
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
variable {X : Piece n} {A : Finset (Piece n)}

structure CentralBlock (q : Schedule R R.children) (J : Finset (Piece n)) (X : Piece n) : Prop where
  rel : q.relevant J
  iso : X ∈ q.isolates J
  full : ∀ p ∈ q.terminals J, p ≠ X → p ∈ usable R.graph J X
  no : ∀ u ∈ J, u ∈ q.ordinary → ¬R.graph.Adj u X

theorem central_of_four (hj : q.relevant J) (four : (q.terminals J).card = 4)
    (marks : q.terminals J ⊆ q.marked J) (hi : X ∈ q.isolates J) :
    q.CentralBlock J X := by
  obtain ⟨xt,xo⟩ := mem_filter.mp hi
  refine ⟨hj,hi,?_,?_⟩
  · have sub : usable R.graph J X ⊆ (q.terminals J).erase X := by
      intro v hv
      obtain ⟨vj,adj,_⟩ := mem_usable.mp hv
      exact mem_erase.mpr ⟨adj.ne.symm,mem_sdiff.mpr ⟨vj,disjoint_left.mp xo hv⟩⟩
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_erase_of_mem xt,four,(mem_filter.mp (marks xt)).2.2.2.1])
    intro p hp ne
    rw [eq]
    exact mem_erase.mpr ⟨ne,hp⟩
  intro v vj vo edge
  obtain ⟨a,b,_,dis,A,B⟩ := q.chord_sides hj.1 marks hi vj vo edge
  let L := (J.erase v).erase X
  let C := fun x => cluster (core R.graph J) L x ∩ q.terminals J
  have dc : Disjoint (C a) (C b) := dis.mono inter_subset_left inter_subset_left
  have sub (x) : C x ⊆ (q.terminals J).erase X := fun _ h =>
    mem_erase.mpr ⟨(mem_erase.mp (mem_cluster.mp (mem_inter.mp h).1).1).1,(mem_inter.mp h).2⟩
  have he := card_le_card (union_subset (sub a) (sub b))
  rw [card_union_of_disjoint dc,card_erase_of_mem xt,four] at he
  change 2 ≤ (C a).card at A
  change 2 ≤ (C b).card at B
  omega

namespace CentralBlock
variable (g : q.CentralBlock J X)
include g

theorem center : X ∈ q.terminals J := (mem_filter.mp g.iso).1

theorem off (hu : u ∈ q.ordinary) : u ≠ X := fun e => (mem_sdiff.mp g.center).2 (e ▸ hu)

theorem arm_end (a : q.Arm J A p r) : p ≠ X := by
  obtain ⟨u,hu,edge⟩ := a.start
  exact fun e => g.no _ (a.sub hu) (a.ordinary hu) (e ▸ edge.1)

theorem contained (a : q.Arm J A p r) (hu : u ∈ A) (hv : v ∈ J)
    (edge : R.graph.Adj u v) : v ∈ A ∪ {p,r} := by
  apply a.confined_of_reach hu hv edge
  intro h
  simp only [mem_union,mem_insert,mem_singleton,not_or] at h
  have mem : X ∈ (J.erase u).erase v := mem_erase.mpr
    ⟨fun e => g.no _ (a.sub hu) (a.ordinary hu) (e.symm ▸ edge),
      mem_erase.mpr ⟨(g.off (a.ordinary hu)).symm,(mem_sdiff.mp g.center).1⟩⟩
  have left : p ∈ (J.erase u).erase v := mem_erase.mpr
    ⟨Ne.symm h.2.1,mem_erase.mpr ⟨fun e => a.outside a.left (e.symm ▸ hu),
      (mem_sdiff.mp a.left).1⟩⟩
  have right : r ∈ (J.erase u).erase v := mem_erase.mpr
    ⟨Ne.symm h.2.2,mem_erase.mpr ⟨fun e => a.outside a.right (e.symm ▸ hu),
      (mem_sdiff.mp a.right).1⟩⟩
  exact Reachable.trans (Adj.reachable
    ⟨(mem_usable.mp (g.full p a.left (g.arm_end a))).2.1.symm,left,mem⟩) (Adj.reachable
    ⟨(mem_usable.mp (g.full r a.right (g.arm_end a.flip))).2.1,mem,right⟩)

end CentralBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.central_of_four
#print axioms Reservations.Bands.Region.Schedule.CentralBlock.contained
