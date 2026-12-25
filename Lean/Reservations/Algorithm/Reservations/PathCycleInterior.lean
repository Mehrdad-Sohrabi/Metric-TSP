import Reservations.PathCycleEnds
import Reservations.PathSearch

/-! # Full incident mass at internal vertices of a cycle -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

open Paths.Search

def cycleLinks := q.cyclic.biUnion (fun J => (q.circuit J).pool)
def liftLinks := induced q.F q.cycleLinks

theorem cycleLinks_sub : q.cycleLinks ⊆ q.F := by
  intro e he
  obtain ⟨J,_,h⟩ := mem_biUnion.mp he
  exact (q.circuit J).in_region h

theorem liftLinks_sub : q.liftLinks ⊆ q.F := filter_subset _ _

namespace CycleSet
variable {q} (C : q.CycleSet J)

def surplus := ∑ U ∈ C.interior, (cutSum x U - 2)

theorem surplus_nn (hx : x ∈ subtourLP n) : 0 ≤ C.surplus := by
  exact sum_nonneg fun U hu =>
    R.child_excess hx (q.final_sub (q.ordinary_final (mem_inter.mp hu).2))

theorem portion_sub (hs : C.pool ⊆ H) (hf : H ⊆ q.F) :
    C.pool ⊆ q.portion (induced q.F H) J :=
  subset_inter (hs.trans (subset_induced q.F_sub hf)) C.in_block

theorem interior_adj (hj : J ∈ q.cyclic) (hs : C.pool ⊆ H)
    (hu : U ∈ C.interior) (hv : V ∈ q.final) (ha : (q.indexed q.F).Adj U V) :
    (q.indexed (q.portion (induced q.F H) J)).Adj U V := by
  have hJ := q.blocks.sub _ (mem_filter.mp hj).1
  obtain ⟨hw,ho⟩ := mem_inter.mp hu
  have huJ := (mem_filter.mp hw).1
  have hN : V ∈ q.neighbors U := mem_filter.mpr ⟨hv,q.indexed_le Subset.rfl ha⟩
  have hvJ := q.witness_neighbors (mem_filter.mp hj).1 huJ ho hN
  have h := q.path_inside hj C.sub C.solid hw ho hN
  obtain ⟨i,j,rfl,rfl,ha⟩ := ha
  have hh : (edgeGraph H).Reachable i j := by
    apply q.indexed_reach.mpr
    refine h.mono ?_
    intro _ _ he
    exact ⟨q.indexed_mono hs he.1,hJ he.2.1,hJ he.2.2⟩
  have hf := (edgeGraph_adj.mp ha).1
  exact q.adj_of_mem (inter_subset_right.trans (q.block_sub _))
    (mem_inter.mpr ⟨mem_filter.mpr ⟨hf,hh⟩,q.block_mem.mpr ⟨hf,huJ,hvJ⟩⟩)

theorem interior_bonds (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) (hs : C.pool ⊆ H) :
    2*(C.interior.card:ℝ)+C.surplus ≤
    (∑ U ∈ J ∩ q.ordinary, q.reception (q.portion (induced q.F H) J) U) + q.hardLoss J := by
  have hb : C.interior ⊆ J ∩ q.complexChildren := by
    intro U hu
    obtain ⟨hw,ho⟩ := mem_inter.mp hu
    obtain ⟨hu,V,i,j,_,_,h⟩ := mem_filter.mp hw
    have hh := C.nonempty ⟨_,(edgeGraph_adj.mp h).1⟩
    exact mem_inter.mpr ⟨hu,mem_filter.mpr ⟨ho,J,hj,hh.2.2,hu⟩⟩
  refine le_trans ?_ (add_le_add (sum_le_sum_of_subset_of_nonneg C.in_subset (fun U _ _ =>
      q.reception_nn hx ..)) (sum_le_sum_of_subset_of_nonneg hb
    (fun U hu _ => q.loss_nn hx (q.ordinary_final (mem_filter.mp (mem_inter.mp hu).2).1))))
  rw [surplus,mul_comm,← nsmul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U hu => ?_
  have hf := q.ordinary_final (mem_inter.mp hu).2
  have h := q.reception_subset hx _ _ U (fun _ hv ha => C.interior_adj hj hs hu hv ha)
  rw [(q.reception_full U).resolve_right (not_not.mpr hf)] at h
  linarith only [h]

end CycleSet

end Reservations.Bands.Region.Schedule
