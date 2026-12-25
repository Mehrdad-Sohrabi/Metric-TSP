import Reservations.PathDensePressure
import Reservations.PathInnerBridges

/-!
# §6.7. Only actual cycle interiors are charged

The lower bound for captured mass needs the losses of the ordinary
vertices in the selected circuit. A failed ordinary-ordinary test
belongs to a bridge and so neither of its ends contributes to this
smaller loss sum.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global Paths.Search
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T : Labels q.final.card} {U V : Piece n}

namespace CycleSet
variable (C : q.CycleSet J)

def insideLoss := ∑ U ∈ C.interior, q.loss U

theorem inside_bonds (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    2*(C.interior.card:ℝ)+C.surplus ≤
    (∑ U ∈ J ∩ q.ordinary, q.reception (q.portion (induced q.F C.pool) J) U) +
      C.insideLoss := by
  refine le_trans ?_ (add_le_add (sum_le_sum_of_subset_of_nonneg C.in_subset (fun U _ _ =>
    q.reception_nn hx ..)) le_rfl)
  rw [insideLoss,surplus,mul_comm,← nsmul_eq_mul,← sum_const,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U hu => ?_
  have hf := q.ordinary_final (mem_inter.mp hu).2
  have h := q.reception_subset hx _ _ U (fun _ hv ha => C.interior_adj hj
    (show C.pool ⊆ C.pool from Subset.rfl) hu hv ha)
  rw [(q.reception_full U).resolve_right (not_not.mpr hf)] at h
  linarith only [h]

theorem no_inner_adj (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T)
    (hu : U ∈ C.interior) (hv : V ∈ usable R.graph J U) :
    ¬(q.indexed (q.innerMiss H T J)).Adj U V := by
  have hc : (q.indexed C.pool).Adj U V :=
    (mem_filter.mp ((C.full hu).symm ▸ hv : V ∈ J.filter ((q.indexed C.pool).Adj U))).2
  rintro ⟨i,j,rfl,rfl,ha⟩
  have h₁ := (mem_filter.mp (inner_bridges hj hh t hk (edgeGraph_adj.mp ha).1)).2
  have h₂ := (edgeGraph_adj.mp (q.indexed_adj.mp hc)).1
  exact C.solid _ h₂ (h₁.anti (edgeGraph_mono C.sub))

theorem interior_fee_sum :
    (∑ U ∈ C.interior, ((C.contactEnds U).card:ℝ)*q.loss U) = C.interiorFee := by
  refine sum_subset C.in_subset fun U hu hn => ?_
  have hz : C.contactEnds U = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun V hv => hn ?_
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hu).1,V,
      (mem_filter.mp hv).2.symm⟩,(mem_inter.mp hu).2⟩
  rw [hz,card_empty,Nat.cast_zero,zero_mul]

end CycleSet

theorem exposure_inside (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (q.circuit J).pressure - ((q.circuit J).insideLoss + (q.circuit J).interiorFee) ≤
      q.exposedPressure J := by
  let C := q.circuit J
  have hs : C.pool ⊆ C.pool := Subset.rfl
  have ht := C.portion_sub hs C.in_region
  have h₀ := C.end_charges hx hq hj
  have hi := C.inside_bonds hx hj
  have hb : (∑ V ∈ q.terminals J, q.reception C.pool V) ≤
      ∑ V ∈ q.terminals J, q.reception (q.portion (Paths.Search.induced q.F C.pool) J) V :=
    sum_le_sum fun V _ => q.reception_subset hx _ _ V fun _ _ he => q.indexed_mono ht he
  rw [exposedPressure,localCapture,← q.reception_block
    (H := q.portion (Paths.Search.induced q.F C.pool) J)
    (q.blocks.sub _ (mem_filter.mp hj).1) inter_subset_right,
    ← sum_inter_add_sum_sdiff _ q.ordinary,← terminals,CycleSet.pressure]
  unfold C at *
  linarith only [h₀,hi,hb]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.exposure_inside
#print axioms Reservations.Bands.Region.Schedule.CycleSet.no_inner_adj
