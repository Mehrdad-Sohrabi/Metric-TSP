import Reservations.SoftNextSingleNeighbour

/-! # The remaining crossing would force four marks and two common direct neighbors -/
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

theorem many_marks : (q.marked J).card = 4 ∧
    ∃ u ∈ J, u ∈ q.ordinary ∧ R.graph.Adj u X := by
  obtain ⟨K,hk⟩ := card_pos.mp (show 0 < (q.heavyClasses H J).card by rw [g.two];decide)
  obtain ⟨M,ne,hm,eq⟩ := g.other_class hk
  obtain ⟨v,hv,w,hw,edge⟩ := g.cross_link hk hm ne eq
  have vj := component_sub (g.local_pair hk).comp hv
  have wj := component_sub (g.local_pair hm).comp hw
  have out : (q.marked J).card = 4 ∧ ∀ y, (q.indexed T).Adj X y → y ∈ q.ordinary := by
    by_cases vo : v ∈ q.ordinary
    · by_cases wo : w ∈ q.ordinary
      · exact (g.center_off hk hv vo wj wo
          (fun x => disjoint_left.mp (distinct_classes (g.local_pair hk).comp
            (g.local_pair hm).comp ne) x hw)
          (q.indexed_le (g.t.sub.trans (q.block_sub J)) edge)).elim
      exact (g.cross_ends hm hk ne.symm hw hv edge.symm (mem_sdiff.mpr ⟨wj,wo⟩)).2
    exact (g.cross_ends hk hm ne hv hw edge (mem_sdiff.mpr ⟨vj,vo⟩)).2
  obtain ⟨u,hu⟩ := g.at_center
  exact ⟨out.1,u,(q.indexed_local g.t.sub hu).2,out.2 u hu,
    q.indexed_le (g.t.sub.trans (q.block_sub J)) hu.symm⟩

theorem common_neighbours (hk : K ∈ q.heavyClasses H J) (hm : M ∈ q.heavyClasses H J)
    (ne : K ≠ M) (hp : p ∈ K ∩ q.terminals J) (single : q.directList J p = {X})
    (np : p ∉ q.marked J) (hr : r ∈ K ∩ q.terminals J) (rp : r ≠ p)
    (ha : a ∈ M ∩ q.terminals J) :
    R.graph.Adj a X ∧ R.graph.Adj a r := by
  have k := g.local_pair hk
  have m := g.local_pair hm
  have ds := disjoint_left.mp (distinct_classes k.comp m.comp ne)
  obtain ⟨ak,at'⟩ := mem_inter.mp ha
  have np' : a ≠ p := fun e => ds (mem_inter.mp hp).1 (e ▸ ak)
  have nx : a ≠ X := fun e => g.xout hm (e ▸ ak)
  have ma : a ∈ q.marked J := by
    by_contra n
    have := g.many_marks.1
    have := g.five
    have := card_sdiff_add_card_eq_card (q.mark_terminal_base J)
    exact np' (card_le_one.mp (by omega : (q.terminals J \ q.marked J).card ≤ 1)
      _ (mem_sdiff.mpr ⟨at',n⟩) _ (mem_sdiff.mpr ⟨(mem_inter.mp hp).2,np⟩))
  have cap := g.direct_count at' nx
  rw [(mem_filter.mp ma).2.2.2.1] at cap
  have sub : q.directList J a ⊆ (q.terminals J \ M).erase p := by
    intro v hv
    refine mem_erase.mpr ⟨fun e => ?_,m.direct_out ha hv⟩
    subst v
    have h : a ∈ q.directList J p :=
      mem_inter.mpr ⟨usable_symm (mem_sdiff.mp at').1 (mem_inter.mp hv).1,at'⟩
    rw [single,mem_singleton] at h
    exact nx h
  have eq := eq_of_subset_of_card_le sub (by
    have h := card_sdiff_add_card_inter (q.terminals J) M
    rw [inter_comm,m.two,g.five] at h
    rw [card_erase_of_mem (show p ∈ q.terminals J \ M from
      mem_sdiff.mpr ⟨(mem_inter.mp hp).2,ds (mem_inter.mp hp).1⟩)]
    omega)
  have edge {y} (hy : y ∈ q.terminals J) (no : y ∉ M) (np : y ≠ p) : R.graph.Adj a y := by
    have h : y ∈ q.directList J a := by rw [eq];exact mem_erase.mpr ⟨np,mem_sdiff.mpr ⟨hy,no⟩⟩
    exact (mem_usable.mp (mem_inter.mp h).1).2.1
  exact ⟨edge g.xt (g.xout hm) (fun e => g.xout hk (e.symm ▸ (mem_inter.mp hp).1)),
    edge (mem_inter.mp hr).2 (ds (mem_inter.mp hr).1) rp⟩

end FiveBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.FiveBlock.common_neighbours
