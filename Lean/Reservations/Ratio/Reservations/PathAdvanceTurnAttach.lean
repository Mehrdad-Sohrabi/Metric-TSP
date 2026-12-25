import Reservations.PathAdvanceTurnSides

/-!
# Adding the remaining isolates after the two pole neighborhoods

For each unmarked isolate take a center attaining the maximum bond.
The outstanding marked isolates are attached across the boundary of
their set in the connected usable graph. Each added edge meets a new
vertex, so the same forest pays the two families of charges.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

def BlockTrees.turnCap (B : q.BlockTrees) (J : Finset (Piece n)) (H : Labels q.final.card) :=
  ∑ e ∈ H \ B.heavy J, q.cap e

structure TurnForest (B : q.BlockTrees) (J I : Finset (Piece n)) (H : Labels q.final.card) : Prop where
  block : J ∈ q.blocks.blocks
  base : B.heavy J ⊆ H
  sub : H ⊆ q.blockEdges J
  tree : (edgeGraph H).IsAcyclic
  pool : I ⊆ q.isolates J
  fresh : ∀ V ∈ I, ∀ Z, ¬(q.indexed H).Adj V Z

variable {B : q.BlockTrees}

namespace TurnForest
variable (F : TurnForest B J I H)
include F

theorem drop (V) : TurnForest B J (I.erase V) H :=
  ⟨F.block,F.base,F.sub,F.tree,(erase_subset _ _).trans F.pool,
    fun _ h => F.fresh _ (mem_erase.mp h).2⟩

theorem extend (hu : U ∈ J) (un : U ∉ I) (hv : V ∈ I) (edge : R.graph.Adj U V) :
    ∃ D, TurnForest B J (I.erase V) D ∧
      B.turnCap J H + min 1 (pairSum x U V) ≤ B.turnCap J D := by
  have hj := F.block
  have vj := (mem_sdiff.mp (mem_filter.mp (F.pool hv)).1).1
  have uv := q.strand_at (q.blocks.sub _ hj hu) (q.blocks.sub _ hj vj)
  obtain ⟨miss,sub',acyc⟩ := add_fresh_end hj F.sub F.tree hu vj edge (.inr (F.fresh V hv))
  refine ⟨insert (q.strand U V) H,⟨hj,F.base.trans (subset_insert _ _),
    insert_subset sub' F.sub,acyc,(erase_subset _ _).trans F.pool,?_⟩,?_⟩
  · intro W hw
    obtain ⟨ne,hw⟩ := mem_erase.mp hw
    exact fresh_after_insert hj hu vj (F.fresh W hw) (fun e => un (e ▸ hw)) ne
  have nn : q.strand U V ∉ B.heavy J := fun h => miss (F.base h)
  have eq : insert (q.strand U V) H \ B.heavy J =
      insert (q.strand U V) (H \ B.heavy J) := by
    ext e
    simp only [mem_sdiff,mem_insert]
    grind
  unfold BlockTrees.turnCap
  rw [eq,sum_insert (show q.strand U V ∉ H \ B.heavy J from
    fun h => miss (mem_sdiff.mp h).1),Schedule.cap,q.oriented_mass uv,add_comm]

theorem finish (hx : x ∈ subtourLP n) : B.turnCap J H ≤ B.completionCap J := by
  obtain ⟨Y,hy,hk⟩ := Paths.Graphic.extend ((q.block_sub J).trans q.F_sub) F.sub F.tree
  exact (sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff hk Subset.rfl)
    (fun _ _ _ => q.cap_nn hx _)).trans ((B.best _ F.block).best Y hy (F.base.trans hk))

end TurnForest

namespace MissBatch.Intervals
variable {M : q.MissBatch (B.heavy J) T J} (A : M.Intervals)

theorem unmarked_extension (hx : x ∈ subtourLP n) (F : TurnForest B J I H)
    (hw : W ∈ I) (wm : W ∉ q.marked J) :
    ∃ D, TurnForest B J (I.erase W) D ∧ B.turnCap J H + A.turnNet W ≤ B.turnCap J D := by
  obtain ⟨U,hu⟩ := M.path.g.rel.2.1
  have ne : (J \ q.isolates J).Nonempty := ⟨U,mem_sdiff.mpr ⟨(mem_inter.mp hu).1,
    fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp hu).2⟩⟩
  obtain ⟨V,hv,top⟩ := exists_max_image (J \ q.isolates J) (fun V => q.bond q.F V W) ne
  have fee := A.due_peak (F.pool hw) (q.bond_nn hx q.F V W) top
  rw [turnNet,turnMark,ite_eq_right wm,add_zero]
  rw [bond] at fee
  split at fee
  next edge =>
    obtain ⟨D,f,step⟩ := F.extend (mem_sdiff.mp hv).1
      (fun h => (mem_sdiff.mp hv).2 (F.pool h)) hw (q.indexed_le Subset.rfl edge)
    exact ⟨D,f,(add_le_add le_rfl fee).trans step⟩
  exact ⟨H,F.drop W,add_le_of_nonpos_right (fee.trans (min_le_right _ _))⟩

theorem isolate_extension (hx : x ∈ subtourLP n) (hq : q.Full)
    (F : TurnForest B J I H) (nonempty : I.Nonempty) :
    ∃ W ∈ I, ∃ D, TurnForest B J (I.erase W) D ∧
      B.turnCap J H + A.turnNet W ≤ B.turnCap J D := by
  by_cases all : I ⊆ q.marked J
  · have hj := M.path.g.rel.1
    obtain ⟨X,hx'⟩ := M.path.g.rel.2.1
    have sub : I ⊂ J :=
      ⟨F.pool.trans ((filter_subset _ _).trans (q.terminal_sub J)),fun h =>
        (mem_sdiff.mp (mem_filter.mp (F.pool (h (mem_inter.mp hx').1))).1).2
          (mem_inter.mp hx').2⟩
    obtain ⟨W,hw,V,hv,edge,no⟩ := cross_of_connected
      (mem_filter.mp hj).2.core_biconnected.connected sub nonempty
    have pay := A.marked_paid hx hq (all hw) (F.pool hw) (mem_usable.mpr ⟨hv,edge⟩)
    rw [pairSum_comm] at pay
    obtain ⟨D,f,step⟩ := F.extend hv no hw edge.1.symm
    exact ⟨W,hw,D,f,(add_le_add le_rfl pay).trans step⟩
  obtain ⟨W,hw,wm⟩ := not_subset.mp all
  exact ⟨W,hw,A.unmarked_extension hx F hw wm⟩

theorem attach_remaining (hx : x ∈ subtourLP n) (hq : q.Full) (F : TurnForest B J I H) :
    B.turnCap J H + (∑ W ∈ I, A.turnNet W) ≤ B.completionCap J := by
  induction I using Finset.strongInductionOn generalizing H with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|yes
    · rw [sum_empty,add_zero]
      exact F.finish hx
    obtain ⟨W,hw,D,f,step⟩ := A.isolate_extension hx hq F yes
    rw [← add_sum_erase _ _ hw,← add_assoc]
    exact (add_le_add step le_rfl).trans (ih _ (erase_ssubset hw) f)

end MissBatch.Intervals
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.attach_remaining
