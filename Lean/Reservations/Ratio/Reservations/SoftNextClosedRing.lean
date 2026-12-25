import Reservations.SoftNextCrossPair

/-! # The large side at an ordinary crossing consists exactly of the isolate and the two marks -/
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

theorem ring_count (hp : p ∈ q.terminals J) :
    2 ≤ (q.directRing J p).card ∧ (p ∈ q.marked J → 3 ≤ (q.directRing J p).card) := by
  have hn : p ∉ q.directList J p :=
    fun h => (mem_usable.mp (mem_inter.mp h).1).2.1.ne rfl
  have h := (mem_filter.mp g.rel.1).2.two (mem_sdiff.mp hp).1
  change 2 ≤ (insert p (q.directList J p)).card ∧
    (p ∈ q.marked J → 3 ≤ (insert p (q.directList J p)).card)
  rw [card_insert_of_notMem hn]
  by_cases e : p = X
  · subst p
    rw [g.xdirect]
    exact ⟨by omega,fun _ => by omega⟩
  rw [g.direct_count hp e]
  exact ⟨h,fun hm => (mem_filter.mp hm).2.2.2.1.ge⟩

theorem ordinary_cross (hk : K ∈ q.heavyClasses H J) (hu : u ∈ K) (ho : u ∈ q.ordinary)
    (hw : w ∈ J) (wo : w ∈ q.ordinary) (wk : w ∉ K) (edge : R.graph.Adj u w) :
    (q.marked J).card = 2 ∧ usable R.graph J X ⊆ q.marked J := by
  let A := q.belowEnds J u w X
  have sub : A ⊆ q.terminals J := inter_subset_left
  have xa : X ∈ A := mem_inter.mpr ⟨g.xt,cluster_self _ (ends_inside ho wo g.xt)⟩
  obtain ⟨p,hp,r,hr,_,no⟩ := (g.local_pair hk).chord_ends hu ho hw wk edge
  have outside : (q.terminals J \ A).Nonempty := by
    by_contra none
    have get {x} (hx : x ∈ K ∩ q.terminals J) : x ∈ A := by_contra fun n =>
      none ⟨x,mem_sdiff.mpr ⟨(mem_inter.mp hx).2,n⟩⟩
    exact no ((mem_cluster.mp (mem_inter.mp (get hp)).2).2.symm.trans
      (mem_cluster.mp (mem_inter.mp (get hr)).2).2)
  have side : q.directRing J X ⊆ A := below_closed ho wo J X _ xa
  have size : (q.directRing J X).card = (usable R.graph J X).card + 1 := by
    change (insert X (q.directList J X)).card = _
    rw [g.xdirect,card_insert_of_notMem]
    exact fun h => (mem_usable.mp h).2.1.ne rfl
  have low := card_le_card side
  have big := (mem_filter.mp g.rel.1).2.two g.xj
  have count := card_sdiff_add_card_eq_card sub
  have five := g.five
  obtain ⟨y,hy⟩ := outside
  have other (v) (hv : v ∈ q.terminals J \ A) :
      (q.directRing J v).card ≤ (q.terminals J \ A).card :=
    card_le_card (above_closed ho wo J X v hv)
  have := other _ hy
  have := (g.ring_count (mem_sdiff.mp hy).1).1
  have notX : X ∉ q.marked J := fun h => by have := (mem_filter.mp h).2.2.2.1;omega
  have inside : q.marked J ⊆ A.erase X := by
    intro v hv
    have tv := q.mark_terminal_base _ hv
    refine mem_erase.mpr ⟨fun e => notX (e ▸ hv),?_⟩
    by_contra n
    have := other _ (mem_sdiff.mpr ⟨tv,n⟩)
    have := (g.ring_count tv).2 hv
    omega
  have bound := card_le_card inside
  rw [card_erase_of_mem xa] at bound
  have := g.marks
  have eq := eq_of_subset_of_card_le inside (by rw [card_erase_of_mem xa];omega)
  refine ⟨by omega,?_⟩
  intro v hv
  rw [eq]
  refine mem_erase.mpr ⟨(mem_usable.mp hv).2.1.ne.symm,side (mem_insert_of_mem ?_)⟩
  exact (show v ∈ q.directList J X by rw [g.xdirect];exact hv)

end FiveBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.FiveBlock.ordinary_cross
