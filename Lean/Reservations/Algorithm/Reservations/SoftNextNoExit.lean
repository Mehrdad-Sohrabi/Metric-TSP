import Reservations.SoftNextMiddle

/-! # The pair has no ordinary exit -/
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

theorem no_exit (hu : u ∈ K) (ho : u ∈ q.ordinary) (hw : w ∈ J) (edge : R.graph.Adj u w) :
    w ∈ K := by
  by_contra wk
  obtain ⟨p,hp,r,hr,pr,no⟩ := g.k.chord_ends hu ho hw wk edge
  let L := (J.erase u).erase w
  have into {y} (hy : y ∈ K ∩ q.terminals J) : y ∈ L :=
    mem_erase.mpr ⟨fun e => wk (e ▸ (mem_inter.mp hy).1),mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp (mem_inter.mp hy).2).2 (e.symm ▸ ho),
       (mem_sdiff.mp (mem_inter.mp hy).2).1⟩⟩
  have out {y} (hy : y ∈ K ∩ q.terminals J) (v) (hv : v ∈ q.directList J y) (nx : v ≠ X) :
      v ∈ M ∩ q.terminals J := by
    obtain ⟨vt,vk⟩ := mem_sdiff.mp (g.k.direct_out hy hv)
    exact mem_inter.mpr ⟨g.partition (mem_sdiff.mp vt).1 nx vk,vt⟩
  by_cases wx : w = X
  · subst w
    have sub : M ⊆ L := fun _ hy => mem_erase.mpr ⟨fun e => g.xm (e ▸ hy),
      mem_erase.mpr ⟨fun e => disjoint_left.mp g.dis hu (e ▸ hy),component_sub g.mc hy⟩⟩
    have pick {y} (hy : y ∈ K ∩ q.terminals J) : ∃ v ∈ M, (remaining R.graph L).Adj y v := by
      obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (q.directList J y).card by
        rw [g.chord_degrees hu ho hw wk edge hy];decide)
      obtain ⟨v,hv,nx⟩ : ∃ v ∈ q.directList J y, v ≠ X := by
        by_cases eq : a=X
        · exact ⟨b,hb,fun e => ne (eq.trans e.symm)⟩
        exact ⟨a,ha,eq⟩
      have vm := (mem_inter.mp (out hy _ hv nx)).1
      exact ⟨v,vm,(mem_usable.mp (mem_inter.mp hv).1).2.1,into hy,sub vm⟩
    obtain ⟨a,ha,pa⟩ := pick hp
    obtain ⟨b,hb,rb⟩ := pick hr
    exact no (pa.reachable.trans (((component_connected g.mc _ ha _ hb).mono
      ((remaining_le (q.indexed_le (g.k.base.sub.trans
        (inter_subset_right.trans (q.block_sub J)))) _).trans (remaining_mono _ sub))).trans
      rb.reachable.symm))
  have xl : X ∈ L := mem_erase.mpr ⟨Ne.symm wx,mem_erase.mpr ⟨fun e => g.xk (e.symm ▸ hu),g.xj⟩⟩
  obtain ⟨a,ha,sep⟩ : ∃ a ∈ K ∩ q.terminals J, ¬ (remaining R.graph L).Reachable a X := by
    by_cases h : (remaining R.graph L).Reachable p X
    · exact ⟨r,hr,fun e => no (h.trans e.symm)⟩
    exact ⟨p,hp,h⟩
  have ax : X ∉ usable R.graph J a := fun e =>
    sep (Adj.reachable ⟨(mem_usable.mp e).2.1,into ha,xl⟩)
  let Z := M ∩ q.terminals J
  let A := Z ∩ usable R.graph J a
  let D := Z ∩ usable R.graph J X
  have ac : 2 ≤ A.card := by
    rw [←g.chord_degrees hu ho hw wk edge ha]
    exact card_le_card (fun _ h => mem_inter.mpr
      ⟨out ha _ h (fun e => ax (e ▸ (mem_inter.mp h).1)),(mem_inter.mp h).1⟩)
  have dc : 2 ≤ D.card := by
    have sub : usable R.graph J X \ D ⊆ (K ∩ q.terminals J).erase a := by
      intro v hv
      obtain ⟨ev,nd⟩ := mem_sdiff.mp hv
      obtain ⟨vj,adj,_⟩ := mem_usable.mp ev
      have vt : v ∈ q.terminals J :=
        mem_sdiff.mpr ⟨vj,disjoint_left.mp (mem_filter.mp g.ix).2 ev⟩
      exact mem_erase.mpr ⟨fun e => ax (usable_symm g.xj (e ▸ ev)),
        mem_inter.mpr ⟨by_contra fun nv => nd (mem_inter.mpr
          ⟨mem_inter.mpr ⟨g.partition vj adj.ne.symm nv,vt⟩,ev⟩),vt⟩⟩
    have le := card_le_card sub
    rw [card_erase_of_mem ha,g.k.two] at le
    have sum := card_sdiff_add_card_eq_card (show D ⊆ usable R.graph J X from inter_subset_right)
    rw [(mem_filter.mp (g.mark g.xt)).2.2.2.1] at sum
    omega
  have size : Z.card = 3 := g.three
  have meet : (A ∩ D).Nonempty := by
    have := card_le_card (show A ∪ D ⊆ Z from union_subset inter_subset_left inter_subset_left)
    have := card_union_add_card_inter A D
    exact card_pos.mp (by omega)
  obtain ⟨v,hv⟩ := meet
  obtain ⟨va,vx⟩ := mem_inter.mp hv
  obtain ⟨vm,av⟩ := mem_inter.mp va
  have xv := (mem_inter.mp vx).2
  by_cases e : v = w
  · subst v
    exact sep (g.survive hu w (into ha) xl ac dc (g.middle_connected vm ha xv av))
  have vl : v ∈ L := mem_erase.mpr ⟨e,mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp (mem_inter.mp vm).2).2 (e.symm ▸ ho),(mem_usable.mp av).1⟩⟩
  have e1 : (remaining R.graph L).Adj a v := ⟨(mem_usable.mp av).2.1,into ha,vl⟩
  have e2 : (remaining R.graph L).Adj v X := ⟨(mem_usable.mp xv).2.1.symm,vl,xl⟩
  exact sep (e1.reachable.trans e2.reachable)

end SixBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.SixBlock.no_exit
