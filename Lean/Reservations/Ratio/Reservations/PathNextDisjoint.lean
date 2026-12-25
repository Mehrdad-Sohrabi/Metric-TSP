import Reservations.PathNextStake

/-!
# §6.7. Disjoint ownership on a single string

Two distinct owners have disjoint pendant terminal sets. Every
isolate neighbour of a double owner belongs to its own set.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace Straight
variable (b : q.Straight H T J)
include b

theorem ordinals (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ J ∩ q.ordinary) (hne : U ≠ V) :
    ∃ C ∈ J ∩ q.ordinary, (q.indexed H).Adj U C ∧
      (remaining (q.indexed T) (J.erase U)).Reachable V C := by
  have h := component_connected b.ordinary_string V hv U hu
  obtain ⟨C,hc,hadj,hr⟩ := neighbor_of_reachable (core R.graph J) (J ∩ q.ordinary)
    (mem_erase.mpr ⟨hne.symm,hv⟩) h
  have hc' := (mem_erase.mp hc).2
  refine ⟨C,hc',((b.full hu).2.2 C (mem_inter.mp hc').1).mpr
    (mem_usable.mpr ⟨(mem_inter.mp hc').1,hadj⟩),hr.mono ?_⟩
  intro X Y he
  have hx := (mem_erase.mp he.2.1).2
  have hy := (mem_erase.mp he.2.2).2
  exact ⟨q.indexed_mono b.keeps (((b.full hx).2.2 Y (mem_inter.mp hy).1).mpr
      (mem_usable.mpr ⟨(mem_inter.mp hy).1,he.1⟩)),
    erase_subset_erase _ inter_subset_left he.2.1,erase_subset_erase _ inter_subset_left he.2.2⟩

theorem separated_stake (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ J ∩ q.ordinary)
    (hne : U ≠ V) (hw : W ∈ q.stake H T J U) :
    ¬ (remaining (q.indexed T) (J.erase U)).Reachable V W := by
  obtain ⟨C,hc,hadj,hr⟩ := b.ordinals hu hv hne
  exact fun e => (mem_filter.mp hw).2 C hc hadj (hr.symm.trans e)

theorem stake_disjoint (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ J ∩ q.ordinary)
    (hne : U ≠ V) : Disjoint (q.stake H T J U) (q.stake H T J V) := by
  refine disjoint_left.mpr fun W hw hw' => ?_
  have hwJ := mem_sdiff.mp (mem_filter.mp (mem_filter.mp hw).1).1
  have huJ := (mem_inter.mp hu).1
  have hwU := mem_erase.mpr ⟨(show W ≠ U from fun h =>
    hwJ.2 (h.symm ▸ (mem_inter.mp hu).2)),hwJ.1⟩
  have hc := q.block_spanning (mem_filter.mp b.g.rel.1).1 b.tree
  obtain ⟨Y,hy,ha,hr⟩ := neighbor_of_reachable (q.indexed T) J hwU (hc W hwJ.1 U huJ)
  let K := cluster (q.indexed T) (J.erase U) W
  have sub : K ⊆ J.erase V :=
    fun _ h => mem_erase.mpr ⟨fun eq => b.separated_stake hu hv hne hw
      (eq ▸ (mem_cluster.mp h).2.symm),(mem_erase.mp (mem_cluster.mp h).1).2⟩
  have hY : Y ∈ K := mem_cluster.mpr ⟨hy,hr⟩
  have edge : (remaining (q.indexed T) (J.erase V)).Adj U Y :=
    ⟨ha,mem_erase.mpr ⟨hne,huJ⟩,sub hY⟩
  exact b.separated_stake hv hu hne.symm hw' (edge.reachable.trans
    ((cluster_connected (q.indexed T) hwU Y hY W (cluster_self _ hwU)).mono (remaining_mono _ sub)))

end Straight

namespace AssignedMiss
variable {f : Label q.final.card} (a : q.AssignedMiss H T J e U X)
  (b : q.AssignedMiss H T J f U Y)
include a b

theorem both (hef : e ≠ f) (hw : W ∈ q.isolates J) (hn : W ∈ q.neighbors U) :
    W ∈ q.stake H T J U := by
  refine mem_filter.mpr ⟨hw,?_⟩
  intro V hv ha hr
  have hu := q.basis_core a.b.g.rel.1 a.b.base ha
  have he := mem_sdiff.mp (mem_filter.mp hw).1
  have hW := mem_erase.mpr ⟨(show W ≠ U from fun h =>
    he.2 (h.symm ▸ (mem_inter.mp a.owner).2)),he.1⟩
  have hn' : W ≠ V := fun h => he.2 (h.symm ▸ (mem_inter.mp hv).2)
  rw [a.toArrowMiss.full_pair b.toArrowMiss hef,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact a.clear (mem_inter.mp hv).2 _ hn hn' (mem_cluster.mpr ⟨hW,hr⟩)
  exact b.clear (mem_inter.mp hv).2 _ hn hn' (mem_cluster.mpr ⟨hW,hr⟩)

end AssignedMiss
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Straight.stake_disjoint
#print axioms Reservations.Bands.Region.Schedule.AssignedMiss.both
