import Reservations.PathPressureCredit
import Reservations.PathDenseCount

/-!
# The terminal incidence part of the exposed pressure
A vertex with one terminal neighbour contributes just one end allowance.
This distinction matters when many strings are omitted in one block.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U : Piece n}
  {H T : Labels q.final.card} {S : q.PriceSeed} {B : q.BlockTrees}

namespace CycleSet
variable (C : q.CycleSet J)
def contactEnds (U : Piece n) :=
  (q.terminals J).filter (fun V => (q.indexed C.pool).Adj V U)

def interiorFee := ∑ U ∈ J ∩ q.ordinary, ((C.contactEnds U).card:ℝ)*q.loss U

theorem contactEnds_sub (hj : J ∈ q.cyclic) (U) :
    C.contactEnds U ⊆ usable R.graph J U :=
  fun _ hv => q.indexed_pool_core hj (q.indexed_mono C.sub (mem_filter.mp hv).2.symm)

theorem ends_toll (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary) :
    (∑ V ∈ q.terminals J, C.toll V U) ≤ ((C.contactEnds U).card:ℝ)*q.loss U + q.extra U := by
  have hs := C.contactEnds_sub hj U
  have h : (∑ V ∈ C.contactEnds U, surcharge x V) ≤ q.extra U :=
    (sum_le_sum_of_subset_of_nonneg hs (fun V _ _ => surcharge_nn _)).trans
      (q.extra_le hj (mem_inter.mp hu).1 (mem_inter.mp hu).2)
  simp only [toll,← sum_filter,sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl h

theorem end_charges (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (1-Incidence.paperPolicy.f)*C.hits ≤ (∑ V ∈ q.terminals J, q.reception C.pool V) +
      C.interiorFee + q.overcharge J := by
  rw [hits,Nat.cast_sum,mul_sum,add_assoc,interiorFee,overcharge,← sum_add_distrib]
  refine (sum_le_sum fun _ hv => C.end_face hx hq hj hv).trans ?_
  rw [sum_add_distrib,sum_comm (s := q.terminals J) (t := J ∩ q.ordinary)]
  exact add_le_add le_rfl (sum_le_sum fun _ hu => C.ends_toll hj hu)

end CycleSet

theorem exposure_exact (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (q.circuit J).pressure - (q.hardLoss J + (q.circuit J).interiorFee) ≤
      q.exposedPressure J := by
  let C := q.circuit J
  have hs : C.pool ⊆ C.pool := Subset.rfl
  have ht := C.portion_sub hs C.in_region
  have h₀ := C.end_charges hx hq hj
  have hi := C.interior_bonds hx hj hs
  have hb : (∑ V ∈ q.terminals J, q.reception C.pool V) ≤
      ∑ V ∈ q.terminals J, q.reception (q.portion (Paths.Search.induced q.F C.pool) J) V :=
    sum_le_sum fun V _ => q.reception_subset hx _ _ V fun _ _ he => q.indexed_mono ht he
  rw [exposedPressure,localCapture,← q.reception_block
    (H := q.portion (Paths.Search.induced q.F C.pool) J)
    (q.blocks.sub _ (mem_filter.mp hj).1) inter_subset_right,
    ← sum_inter_add_sum_sdiff _ q.ordinary,← terminals,CycleSet.pressure]
  unfold C at *
  linarith only [h₀,hi,hb]

namespace HeavyDirections
variable (A : q.HeavyDirections J H T)

def reserved (U : Piece n) :=
  (A.held U).filter fun V => V ∉ q.ordinary ∨ V ∈ A.untested U

theorem reserve_total (hs : A.Saturated) :
    (∑ U ∈ J ∩ q.ordinary, ((A.reserved U).card:ℝ)) ≤ (q.denseEdges H T J).card := by
  have h := A.sum_held (fun U V => if V ∉ q.ordinary ∨ V ∈ A.untested U then (1:ℝ) else 0)
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  unfold reserved
  rw [h]
  refine Nat.cast_le.mpr (card_le_card (fun e he => ?_))
  obtain ⟨he,h⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨he,?_⟩
  rcases h with ho|hm
  · refine .inl (fun hi => ho ?_)
    have ha : A.peer e ∈ Sym2.map q.U e := by rw [A.actual _ he]; simp
    have hi' := (mem_filter.mp hi).2
    induction e using Sym2.ind with
    | _ i j =>
      change A.peer s(i,j) ∈ s(q.U i,q.U j) at ha
      rcases Sym2.mem_iff.mp ha with h'|h'
      · rw [h']
        exact hi' i (Sym2.mem_mk_left i j)
      rw [h']
      exact hi' j (Sym2.mem_mk_right i j)
  exact .inr (fun ht => (mem_sdiff.mp hm).2 (hs e he ht))

theorem reserve_misses (U) : A.untested U ⊆ A.reserved U :=
  fun _ hv => mem_filter.mpr ⟨(mem_sdiff.mp hv).1,.inr hv⟩

theorem reserve_pair (C : q.CycleSet J) (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary)
    (hk : 2 ≤ (C.contactEnds U).card) : A.reserved U = A.held U := by
  have hc := q.ordinary_degree (mem_filter.mp hj).1 (mem_inter.mp hu).1 (mem_inter.mp hu).2
  have he := eq_of_subset_of_card_le (C.contactEnds_sub hj U) (hc.le.trans hk)
  refine Subset.antisymm (filter_subset _ _) fun V hv => ?_
  have hh : V ∈ C.contactEnds U := he.symm ▸ A.held_sub U hv
  exact mem_filter.mpr ⟨hv,.inl (mem_sdiff.mp (mem_filter.mp hh).1).2⟩

end HeavyDirections
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.reserve_total
