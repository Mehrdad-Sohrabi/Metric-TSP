import Reservations.SoftNextSixFrame

/-! # Deleting a three-terminal-class vertex with two direct neighbors leaves that class connected -/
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
namespace SixBlock
variable (g : q.SixBlock H J K M X)
include g

theorem middle_connected (hw : w ∈ M ∩ q.terminals J) (hp : p ∈ K ∩ q.terminals J)
    (xp : w ∈ usable R.graph J X) (pw : w ∈ usable R.graph J p) :
    connectedOn (q.indexed H) (M.erase w) := by
  have wt := (mem_inter.mp hw).2
  have wj := (mem_sdiff.mp wt).1
  have wx := usable_symm g.xj xp
  have wp := usable_symm (mem_sdiff.mp (mem_inter.mp hp).2).1 pw
  have ne : p ≠ X := fun e => g.xk (e ▸ (mem_inter.mp hp).1)
  have sub : J.filter ((q.indexed H).Adj w) ⊆ ((usable R.graph J w).erase X).erase p := by
    intro y hy
    have adj := (mem_filter.mp hy).2
    have ho := (q.basis_touches g.k.base adj).resolve_left (mem_sdiff.mp wt).2
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp (mem_inter.mp hp).2).2 (e ▸ ho),
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp g.xt).2 (e ▸ ho),q.basis_core g.k.rel.1 g.k.base adj⟩⟩
  have le := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne,wp⟩),card_erase_of_mem wx,
    (mem_filter.mp (g.mark wt)).2.2.2.1] at le
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((M ∩ q.terminals J).erase w).card by
    rw [card_erase_of_mem hw,g.three];decide)
  have ym := (mem_inter.mp (mem_erase.mp hy).2).1
  obtain ⟨z,hz,wz,_⟩ := neighbor_of_reachable (q.indexed H) M
    (mem_erase.mpr ⟨(mem_erase.mp hy).1,ym⟩)
    (component_connected g.mc _ ym _ (mem_inter.mp hw).1)
  refine suppress le_rfl (component_connected g.mc) hz ?_
  intro a ha wa
  have eq := card_le_one.mp le _ (mem_filter.mpr ⟨component_sub g.mc (mem_erase.mp ha).2,wa⟩)
    _ (mem_filter.mpr ⟨component_sub g.mc (mem_erase.mp hz).2,wz⟩)
  rw [eq]

theorem survive (hu : u ∈ K) (w : Piece n) (hp : p ∈ (J.erase u).erase w)
    (hr : r ∈ (J.erase u).erase w)
    (lp : 2 ≤ ((M ∩ q.terminals J) ∩ usable R.graph J p).card)
    (lr : 2 ≤ ((M ∩ q.terminals J) ∩ usable R.graph J r).card)
    (conn : connectedOn (q.indexed H) (M.erase w)) :
    (remaining R.graph ((J.erase u).erase w)).Reachable p r := by
  have pick (v) (h : 2 ≤ ((M ∩ q.terminals J) ∩ usable R.graph J v).card) :
      ∃ y ∈ M.erase w, R.graph.Adj v y := by
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp h
    have get {y} (hy : y ∈ (M ∩ q.terminals J) ∩ usable R.graph J v) (nw : y ≠ w) :
        y ∈ M.erase w ∧ R.graph.Adj v y := ⟨mem_erase.mpr
      ⟨nw,(mem_inter.mp (mem_inter.mp hy).1).1⟩,(mem_usable.mp (mem_inter.mp hy).2).2.1⟩
    by_cases eq : a = w
    · exact ⟨b,get hb (fun e => ne (eq.trans e.symm))⟩
    exact ⟨a,get ha eq⟩
  obtain ⟨a,ha,pa⟩ := pick p lp
  obtain ⟨b,hb,rb⟩ := pick r lr
  let L := (J.erase u).erase w
  have sub : M.erase w ⊆ L := erase_subset_erase _ (fun _ h =>
    mem_erase.mpr ⟨fun e => disjoint_left.mp g.dis hu (e ▸ h),component_sub g.mc h⟩)
  have e : (remaining R.graph L).Adj p a := ⟨pa,hp,sub ha⟩
  have f : (remaining R.graph L).Adj r b := ⟨rb,hr,sub hb⟩
  exact e.reachable.trans (((conn _ ha _ hb).mono
    ((remaining_le (q.indexed_le (g.k.base.sub.trans
      (inter_subset_right.trans (q.block_sub J)))) _).trans (remaining_mono _ sub))).trans
      f.reachable.symm)

end SixBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.SixBlock.middle_connected
