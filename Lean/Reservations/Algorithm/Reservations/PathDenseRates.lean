import Reservations.PathDensePressure

/-!
# Paying the weighted end cost from occupied incidences
At a vertex with two terminal neighbours both retained edges are already
reserved. At any other vertex the one terminal allowance suffices in
addition to the charge for its interior mass.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3100000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U : Piece n}
  {H T : Labels q.final.card} {S : q.PriceSeed} {B : q.BlockTrees}

theorem dense_rates : 0 ≤ wi ∧ qE ≤ wi ∧ 2*wi-qE ≤ 1 ∧
    (2*wi-qE)*(Column.theta:ℝ) ≤ 0.167 ∧
    0.5865 ≤ 2*wi ∧ 2*wi*(Column.f:ℝ) ≤ 0.0975 ∧
    (wi-Paths.Price.w₀)*(Column.cT:ℝ) ≤ 0.030 := by
  norm_num [wi,Paths.Price.wi,Paths.Price.w₀,Column.k,Column.f,Column.cT,Column.sig,Column.ded,
    qE,Paths.Price.qE,Paths.Price.τ,Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,
    Column.h,Column.fH,Column.theta,Column.R]

namespace HeavyDirections
variable (A : q.HeavyDirections J H T) (C : q.CycleSet J)

theorem reserve_coeff (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary) :
    wi*(1+((C.contactEnds U).card:ℝ)) - qE - 1 +
      (A.testSlot U + ((A.untested U).card:ℝ)-1) ≤
      (2*wi-qE)*((A.reserved U).card:ℝ) := by
  obtain ⟨hw,hq,hl,_⟩ := dense_rates
  have nn : 0 ≤ 2*wi-qE := by linarith only [hw,hq]
  have hs : A.testSlot U + ((A.untested U).card:ℝ) ≤ 2 := by
    have hh := A.slots hj hu
    split at hh <;> linarith only [hh]
  have hu' := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hs)
  by_cases he : 2 ≤ (C.contactEnds U).card
  · have hc : ((C.contactEnds U).card:ℝ) ≤ 2 := by
      have h := card_le_card (C.contactEnds_sub hj U)
      rw [q.ordinary_degree (mem_filter.mp hj).1 (mem_inter.mp hu).1 (mem_inter.mp hu).2] at h
      exact_mod_cast h
    have ht : A.testSlot U ≤ (A.tests U).card := by
      unfold testSlot
      split
      next h => exact_mod_cast card_pos.mpr h
      exact Nat.cast_nonneg _
    have ha : ((A.tests U).card:ℝ) + (A.untested U).card = (A.held U).card := by
      exact_mod_cast card_inter_add_card_sdiff (A.held U) (A.chosen U)
    rw [A.reserve_pair C hj hu he,← ha]
    linarith only [mul_le_mul_of_nonneg_left ht nn,hu',hq,mul_le_mul_of_nonneg_left hc hw]
  have hc : ((C.contactEnds U).card:ℝ) ≤ 1 := by
    exact_mod_cast (by omega : (C.contactEnds U).card ≤ 1)
  have ht : A.testSlot U ≤ 1 := by rw [testSlot];split <;> norm_num
  have ha : ((A.untested U).card:ℝ) ≤ (A.reserved U).card :=
    Nat.cast_le.mpr (card_le_card (A.reserve_misses U))
  linarith only [mul_le_mul_of_nonneg_left ht nn,mul_le_mul_of_nonneg_left ha nn,hu',
    mul_le_mul_of_nonneg_left hc hw]

theorem reserve_fee (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) :
    wi*(q.loss U + ((C.contactEnds U).card:ℝ)*q.loss U) ≤
      qE*q.loss U + (q.loss U - A.spent U) + 0.167*((A.reserved U).card:ℝ) := by
  have hn := q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  have hl : q.loss U ≤ (Column.theta:ℝ) := (mem_filter.mp (mem_inter.mp hu).2).2.1
  have hc := mul_le_mul_of_nonneg_right (A.reserve_coeff C hj hu) hn
  obtain ⟨hw,hq,_,hr,_⟩ := dense_rates
  have nn : 0 ≤ 2*wi-qE := by linarith only [hw,hq]
  have h := (mul_le_mul_of_nonneg_left hl nn).trans hr
  unfold spent
  linarith only [hc,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (A.reserved U).card)]

theorem reserve_bill (hx : x ∈ subtourLP n) (hj : q.relevant J) (hs : A.Saturated) :
    wi*(q.hardLoss J + C.interiorFee) ≤ qE*q.hardLoss J +
      (q.hardLoss J - A.used) + 0.167*((q.denseEdges H T J).card:ℝ) := by
  have h := sum_le_sum (s:= J ∩ q.ordinary) fun U hu => A.reserve_fee C hx hj.1 hu
  rw [q.hard_eq hj,blockLosses,CycleSet.interiorFee,used]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  linarith only [h,A.reserve_total hs]

end HeavyDirections

theorem end_count (hj : J ∈ q.cyclic) :
    ((q.activeEnds J).card:ℝ) ≤ ((q.terminals J).card:ℝ) - (q.isolates J).card := by
  have h : q.activeEnds J ⊆ q.terminals J \ q.isolates J := by
    intro U hu
    obtain ⟨hv,ht⟩ := mem_inter.mp hu
    exact mem_sdiff.mpr ⟨ht,q.isolated_out hj (q.circuit J).sub hv⟩
  have hh := card_le_card h
  have hi := card_sdiff_add_card_eq_card (show q.isolates J ⊆ q.terminals J from filter_subset _ _)
  rw [le_sub_iff_add_le]
  exact_mod_cast (by omega : (q.activeEnds J).card + (q.isolates J).card ≤ (q.terminals J).card)

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.reserve_bill
