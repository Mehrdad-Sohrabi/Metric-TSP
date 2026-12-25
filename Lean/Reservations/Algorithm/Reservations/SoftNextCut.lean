import Reservations.SoftNextFlat

/-!
# A third heavy component beside a separating chord

Take one side of the separation containing a third pair. The opposite side
has at least three terminals. Consequently that third pair cannot itself
be severed by an ordinary chord to another class. Also the chosen side
contains at least four terminals, one from each severed pair and two more.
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
variable {W : Finset (Piece n)}

theorem distinct_classes {G : SimpleGraph (Piece n)}
    (k : K ∈ clusters G J) (m : M ∈ clusters G J) (ne : K ≠ M) :
    Disjoint K M := disjoint_left.mpr fun _ a b =>
  ne ((component_eq k a).trans (component_eq m b).symm)

namespace FlatBlock
variable (g : q.FlatBlock H T J)
include g

theorem chosen_bounds (hc : K ∈ q.heavyClasses H J) (hu : u ∈ K) (ho : u ∈ q.ordinary)
    (hw : w ∈ J) (wo : w ∈ q.ordinary) (wk : w ∉ K) (edge : R.graph.Adj u w)
    (hp : p ∈ q.terminals J) :
    let A := q.belowEnds J u w p
    3 ≤ A.card ∧ A.card ≤ 5 ∧ 3 ≤ (q.terminals J \ A).card ∧ (q.terminals J \ A).card ≤ 5 := by
  let A := q.belowEnds J u w p
  have pa : p ∈ A := mem_inter.mpr ⟨hp,cluster_self _ (ends_inside ho wo hp)⟩
  have low : 3 ≤ A.card := (g.size_three hp).trans (card_le_card (below_closed ho wo J p p pa))
  obtain ⟨x,hx,y,hy,_,sep⟩ := (g.local_pair hc).chord_ends hu ho hw wk edge
  have outside : (q.terminals J \ A).Nonempty := by
    by_contra h
    have add {x} (hx : x ∈ K ∩ q.terminals J) : x ∈ A := by_contra fun n =>
      h ⟨_,mem_sdiff.mpr ⟨(mem_inter.mp hx).2,n⟩⟩
    exact sep ((mem_cluster.mp (mem_inter.mp (add hx)).2).2.symm.trans
      (mem_cluster.mp (mem_inter.mp (add hy)).2).2)
  obtain ⟨r,hr⟩ := outside
  have up : 3 ≤ (q.terminals J \ A).card := (g.size_three (mem_sdiff.mp hr).1).trans
    (card_le_card (above_closed ho wo J p r hr))
  have := card_sdiff_add_card_eq_card (show A ⊆ q.terminals J from inter_subset_left)
  have := g.small
  change 3 ≤ A.card ∧ A.card ≤ 5 ∧ 3 ≤ (q.terminals J \ A).card ∧ (q.terminals J \ A).card ≤ 5
  exact ⟨low,by omega,up,by omega⟩

theorem third_side (hc : K ∈ q.heavyClasses H J) (hm : M ∈ q.heavyClasses H J)
    (hW : W ∈ q.heavyClasses H J) (km : K ≠ M) (kw : K ≠ W) (mw : M ≠ W)
    (hu : u ∈ K) (ho : u ∈ q.ordinary) (hw : w ∈ M) (wo : w ∈ q.ordinary)
    (edge : R.graph.Adj u w) :
    7 ≤ (q.terminals J).card ∧
    ∀ a ∈ W, a ∈ q.ordinary → ∀ b ∈ J, b ∈ q.ordinary → R.graph.Adj a b → b ∈ W := by
  have k := g.local_pair hc
  have m := g.local_pair hm
  have d := g.local_pair hW
  have Dkm := disjoint_left.mp (distinct_classes k.comp m.comp km)
  have Dkw := disjoint_left.mp (distinct_classes k.comp d.comp kw)
  have Dmw := disjoint_left.mp (distinct_classes m.comp d.comp mw)
  obtain ⟨p,hp⟩ := card_pos.mp (by rw [d.two];decide : 0 < (W ∩ q.terminals J).card)
  let A := q.belowEnds J u w p
  have sub : A ⊆ q.terminals J := inter_subset_left
  have keep : W ∩ q.terminals J ⊆ A := by
    have incl : W ⊆ (J.erase u).erase w := fun _ h => mem_erase.mpr
      ⟨fun e => Dmw hw (e ▸ h),mem_erase.mpr ⟨fun e => Dkw hu (e ▸ h),component_sub d.comp h⟩⟩
    intro r hr
    exact mem_inter.mpr ⟨(mem_inter.mp hr).2,mem_cluster.mpr ⟨incl (mem_inter.mp hr).1,
      (component_connected d.comp _ (mem_inter.mp hp).1 _ (mem_inter.mp hr).1).mono
        ((remaining_le (q.indexed_le ((g.hh.1.sub.trans inter_subset_right).trans
          (q.block_sub J))) W).trans (remaining_mono _ incl))⟩⟩
  obtain ⟨_,h1,h2,h3⟩ := g.chosen_bounds hc hu ho (component_sub m.comp hw) wo
    (fun e => Dkm e hw) edge (mem_inter.mp hp).2
  change A.card ≤ 5 at h1
  change 3 ≤ (q.terminals J \ A).card at h2
  change (q.terminals J \ A).card ≤ 5 at h3
  constructor
  · obtain ⟨x,hx⟩ := g.class_meets (above_closed ho wo J p) h3 hc hu ho
      (component_sub m.comp hw) wo (fun e => Dkm e hw) edge
    obtain ⟨y,hy⟩ := g.class_meets (above_closed ho wo J p) h3 hm hw wo
      (component_sub k.comp hu) ho (Dkm hu) edge.symm
    have xy : x ≠ y := fun e => Dkm (mem_inter.mp hx).1 (e.symm ▸ (mem_inter.mp hy).1)
    have dis : Disjoint ({x,y} : Finset _) (W ∩ q.terminals J) := by
      refine disjoint_left.mpr fun z hz h => ?_
      rcases mem_insert.mp hz with rfl|e
      · exact Dkw (mem_inter.mp hx).1 (mem_inter.mp h).1
      rw [mem_singleton.mp e] at h
      exact Dmw (mem_inter.mp hy).1 (mem_inter.mp h).1
    have le := card_le_card (union_subset (insert_subset (mem_inter.mp hx).2
      (singleton_subset_iff.mpr (mem_inter.mp hy).2)) keep)
    rw [card_union_of_disjoint dis,card_pair xy,d.two] at le
    change 2 + 2 ≤ A.card at le
    have := card_sdiff_add_card_eq_card sub
    omega
  intro a ha ao b bj bo ab
  by_contra hn
  obtain ⟨x,hx,y,hy,_,sep⟩ := d.chord_ends ha ao bj hn ab
  exact sep (g.small_cannot_split sub (below_closed ho wo J p) h1 (keep hx) (keep hy) ao bo)

end FlatBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.FlatBlock.third_side
