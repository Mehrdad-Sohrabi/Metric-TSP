import Reservations.SoftNextSeparation

/-! # The closed neighborhood of a terminal after suppressing ordinary strings -/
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

def directRing (q : Schedule R R.children) (J : Finset (Piece n)) (p : Piece n) :=
  insert p (usable R.graph J p ∩ q.terminals J)

theorem directRing_sub (hp : p ∈ q.terminals J) :
    q.directRing J p ⊆ q.terminals J :=
  insert_subset hp inter_subset_right

theorem directRing_reach (hp : p ∈ K) (ha : a ∈ q.directRing J p) (hak : a ∈ K) :
    (remaining R.graph K).Reachable p a := by
  rcases mem_insert.mp ha with e|h
  · subst a;exact Reachable.refl _
  exact Adj.reachable ⟨(mem_usable.mp (mem_inter.mp h).1).2.1,hp,hak⟩

theorem directRing_limit (hp : p ∈ M) (hr : r ∈ M) (hK : K ⊆ M)
    (h : ¬(remaining R.graph M).Reachable p r) :
    (q.directRing J p ∩ K).card + (q.directRing J r ∩ K).card ≤ K.card := by
  have dis : Disjoint (q.directRing J p ∩ K) (q.directRing J r ∩ K) := by
    refine disjoint_left.mpr fun a a₁ a₂ => h ?_
    exact (directRing_reach hp (mem_inter.mp a₁).1 (hK (mem_inter.mp a₁).2)).trans
      (directRing_reach hr (mem_inter.mp a₂).1 (hK (mem_inter.mp a₂).2)).symm
  rw [←card_union_of_disjoint dis]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

namespace PairBlock
variable (g : q.PairBlock H J)
include g

theorem ring_size (t : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    (hz : q.cycles J = 0) (hp : p ∈ q.terminals J) :
    2 ≤ (q.directRing J p).card ∧ (p ∈ q.marked J → 3 ≤ (q.directRing J p).card) := by
  have eq : H = q.heavyPool J := eq_of_subset_of_card_le g.hh.1.sub (by
    have := q.cycles_eq g.rel g.hh.1
    omega)
  have hw := g.terminal_degrees t keep hz _ hp
  rw [q.neighbor_valence (g.hh.1.sub.trans inter_subset_right)] at hw
  have sub : usable R.graph J p \ q.terminals J ⊆ J.filter ((q.indexed H).Adj p) := by
    intro v hv
    obtain ⟨hv,hm⟩ := mem_sdiff.mp hv
    have hJ := (mem_usable.mp hv).1
    have ho : v ∈ q.ordinary := by_contra fun hn => hm (mem_sdiff.mpr ⟨hJ,hn⟩)
    rw [eq]
    exact mem_filter.mpr ⟨hJ,(q.ordinary_link g.rel.1 hJ ho (usable_symm (mem_sdiff.mp hp).1 hv)).symm⟩
  have hl := card_le_card sub
  have he := card_sdiff_add_card_inter (usable R.graph J p) (q.terminals J)
  have dn := (mem_filter.mp g.rel.1).2.two (mem_sdiff.mp hp).1
  have hn : p ∉ usable R.graph J p ∩ q.terminals J := fun h =>
    (mem_usable.mp (mem_inter.mp h).1).2.1.ne rfl
  rw [directRing,card_insert_of_notMem hn]
  exact ⟨by omega,fun hm => by have := (mem_filter.mp hm).2.2.2.1; omega⟩

theorem simple_four (t : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    (hz : q.cycles J = 0) (four : (q.terminals J).card = 4)
    (hm : 3 ≤ (q.marked J).card) (hc : K ∈ q.heavyClasses H J) (hu : u ∈ K)
    (ho : u ∈ q.ordinary) (hw : w ∈ J) (wk : w ∉ K) (edge : R.graph.Adj u w) :
    w ∈ q.terminals J ∧ (q.marked J).card = 3 := by
  obtain ⟨p,hp,r,hr,ne,sep⟩ := (g.local_pair hc).chord_ends hu ho hw wk edge
  have mem {v} (hv : v ∈ K ∩ q.terminals J) : v ∈ (J.erase u).erase w :=
    mem_erase.mpr ⟨fun eq => wk (eq ▸ (mem_inter.mp hv).1),mem_erase.mpr
      ⟨fun eq => (mem_sdiff.mp (mem_inter.mp hv).2).2 (eq.symm ▸ ho),
        (mem_sdiff.mp (mem_inter.mp hv).2).1⟩⟩
  have pp := (mem_inter.mp hp).2
  have rr := (mem_inter.mp hr).2
  have lp := g.ring_size t keep hz pp
  have lr := g.ring_size t keep hz rr
  have sub : (q.terminals J).erase w ⊆ (J.erase u).erase w :=
    erase_subset_erase _ (fun v h => mem_erase.mpr
      ⟨fun eq => (mem_sdiff.mp h).2 (eq.symm ▸ ho),(mem_sdiff.mp h).1⟩)
  have he := directRing_limit (q:=q) (J:=J) (mem hp) (mem hr) sub sep
  have bound (v) (hv : v ∈ q.terminals J) :
      (q.directRing J v ∩ (q.terminals J).erase w).card + 1 ≥ (q.directRing J v).card := by
    have eq : q.directRing J v ∩ (q.terminals J).erase w = (q.directRing J v).erase w := by
      ext y
      simp only [mem_inter,mem_erase]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,directRing_sub hv h.2⟩⟩
    rw [eq]
    by_cases c : w ∈ q.directRing J v
    · exact (card_erase_add_one c).ge
    rw [erase_eq_of_notMem c]
    omega
  have small := card_sdiff_add_card_eq_card (q.mark_terminal_base J)
  have yes : w ∈ q.terminals J := by
    by_contra hn
    rw [erase_eq_of_notMem hn,inter_eq_left.mpr (directRing_sub pp),
      inter_eq_left.mpr (directRing_sub rr)] at he
    have x : p ∈ q.terminals J \ q.marked J := mem_sdiff.mpr ⟨pp,fun h => by
      have := lp.2 h;omega⟩
    have y : r ∈ q.terminals J \ q.marked J := mem_sdiff.mpr ⟨rr,fun h => by
      have := lr.2 h;omega⟩
    exact ne (card_le_one.mp (by omega : (q.terminals J \ q.marked J).card ≤ 1) _ x _ y)
  refine ⟨yes,?_⟩
  by_contra hn
  have eq : q.marked J = q.terminals J :=
    eq_of_subset_of_card_le (q.mark_terminal_base J) (by omega)
  have := lp.2 (eq.symm ▸ pp)
  have := lr.2 (eq.symm ▸ rr)
  have := bound _ pp
  have := bound _ rr
  have := card_erase_add_one yes
  omega

end PairBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PairBlock.simple_four
