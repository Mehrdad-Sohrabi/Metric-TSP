import Reservations.SoftNextFour

/-!
# Ordinary cross-edges force terminal separation

In the residual six- and eight-terminal cases all marked terminals have
two direct neighbors. Any two terminals separated by deleting two ordinary
vertices have disjoint closed direct neighborhoods. Thus no set of five or
fewer terminals closed under direct neighbors can contain both.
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

structure FlatBlock (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) : Prop extends q.PairBlock H J where
  t : Forest T (q.blockEdges J)
  keep : H ⊆ T
  marked : q.terminals J ⊆ q.marked J
  hz : q.cycles J = 0
  small : (q.terminals J).card ≤ 8

def belowEnds (q : Schedule R R.children) (J : Finset (Piece n)) (u w p : Piece n) :=
  q.terminals J ∩ cluster R.graph ((J.erase u).erase w) p

def ringClosed (q : Schedule R R.children) (J A : Finset (Piece n)) :=
  ∀ p ∈ A, q.directRing J p ⊆ A

theorem ends_inside (hu : u ∈ q.ordinary) (hw : w ∈ q.ordinary) :
    q.terminals J ⊆ (J.erase u).erase w := by
  intro x hx
  obtain ⟨hj,ho⟩ := mem_sdiff.mp hx
  exact mem_erase.mpr ⟨fun e => ho (e.symm ▸ hw),mem_erase.mpr ⟨fun e => ho (e.symm ▸ hu),hj⟩⟩

theorem below_closed (hu : u ∈ q.ordinary) (hw : w ∈ q.ordinary) (J : Finset (Piece n)) (p : Piece n) :
    q.ringClosed J (q.belowEnds J u w p) := by
  intro x hx y hy
  obtain ⟨ht,hc⟩ := mem_inter.mp hx
  have yt := directRing_sub ht hy
  have inY := ends_inside hu hw yt
  exact mem_inter.mpr ⟨yt,mem_cluster.mpr ⟨inY,(mem_cluster.mp hc).2.trans
    (directRing_reach (ends_inside hu hw ht) hy inY)⟩⟩

theorem above_closed (hu : u ∈ q.ordinary) (hw : w ∈ q.ordinary) (J : Finset (Piece n)) (p : Piece n) :
    q.ringClosed J (q.terminals J \ q.belowEnds J u w p) := by
  intro x hx y hy
  obtain ⟨ht,hc⟩ := mem_sdiff.mp hx
  have yt := directRing_sub ht hy
  have inX := ends_inside hu hw ht
  refine mem_sdiff.mpr ⟨yt,fun he => hc ?_⟩
  exact mem_inter.mpr ⟨ht,mem_cluster.mpr ⟨inX,(mem_cluster.mp (mem_inter.mp he).2).2.trans
    (directRing_reach inX hy (ends_inside hu hw yt)).symm⟩⟩

namespace FlatBlock
variable (g : q.FlatBlock H T J)
include g
variable {A : Finset (Piece n)}

theorem size_three (hp : p ∈ q.terminals J) : 3 ≤ (q.directRing J p).card :=
  (g.toPairBlock.ring_size g.t g.keep g.hz hp).2 (g.marked hp)

theorem small_cannot_split (hA : A ⊆ q.terminals J) (closed : q.ringClosed J A)
    (small : A.card ≤ 5) (hp : p ∈ A) (hr : r ∈ A) (hu : u ∈ q.ordinary)
    (hw : w ∈ q.ordinary) :
    (remaining R.graph ((J.erase u).erase w)).Reachable p r := by
  by_contra hn
  have sub := hA.trans (ends_inside hu hw)
  have he := directRing_limit (q:=q) (J:=J) (sub hp) (sub hr) sub hn
  rw [inter_eq_left.mpr (closed _ hp),inter_eq_left.mpr (closed _ hr)] at he
  have := g.size_three (hA hp)
  have := g.size_three (hA hr)
  omega

theorem class_meets (closed : q.ringClosed J (q.terminals J \ A))
    (small : (q.terminals J \ A).card ≤ 5) (hc : K ∈ q.heavyClasses H J)
    (hu : u ∈ K) (ho : u ∈ q.ordinary) (hw : w ∈ J) (wo : w ∈ q.ordinary) (wk : w ∉ K)
    (edge : R.graph.Adj u w) : (K ∩ A).Nonempty := by
  obtain ⟨x,hx,y,hy,_,no⟩ := (g.local_pair hc).chord_ends hu ho hw wk edge
  by_contra h
  apply no
  exact g.small_cannot_split sdiff_subset closed small
    (mem_sdiff.mpr ⟨(mem_inter.mp hx).2,fun e => h ⟨_,mem_inter.mpr ⟨(mem_inter.mp hx).1,e⟩⟩⟩)
    (mem_sdiff.mpr ⟨(mem_inter.mp hy).2,fun e => h ⟨_,mem_inter.mpr ⟨(mem_inter.mp hy).1,e⟩⟩⟩) ho wo

end FlatBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.FlatBlock.class_meets
