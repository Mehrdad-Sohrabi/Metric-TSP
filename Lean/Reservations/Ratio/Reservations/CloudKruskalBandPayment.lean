import Reservations.CloudKruskalShedRank
import Reservations.CloudKruskalBenchmark

/-! Aggregate the exact label and quotient counts at each band.
All labels omitted below the attachment stages are priced individually. -/
noncomputable section
namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic Assembly.Discount.Cutoff Assembly.Discount.Cutoff.Quotient
open Incidence Incidence.Plan
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i j : Fin L.m} {e : Label n}
  {A B : Finset (Fin L.m)} {ext : Fin L.m → Label n}
  {u v : Fin n}
open Spokes

variable (W : Realized L T) (hT : Bands.Greedy L.priorityKey T) (hc : IsMetric c)
  (valid : L.CablesValid A ext) {Q : Labels n} {h : ℝ}

include hT hc valid in
theorem band_payment (hh : h ∈ Set.Ioc 0 0.07204)
    (priced : ∀ e ∈ Q, ∀ j, d.band e = d.s j → ceiling d j h ≤ Windows.clipped d e)
    (count : ∀ j, ((A.filter fun i => (L.site i).level = j).card:ℝ) ≤
      Paths.Graphic.rank (T ∩ L.lowPrefix (d.s (j+1))) (L.cables A ext j) +
        ((Q.filter fun e => d.band e = d.s j).card:ℝ)) :
    (∑ i ∈ A, L.adjustedUnit i * (1 + h)) ≤
      (∑ e ∈ Q, Windows.clipped d e) +
        ∑ i, 1.07204 * L.adjustedUnit i * ((W.shed A ext i).card:ℝ) := by
  let f := fun i => (L.site i).level
  let J := univ.image f
  let E := fun j => Q.filter (fun e => d.band e = d.s j)
  let g := fun i => L.adjustedUnit i * (1 + h)
  let b := fun i => 1.07204 * L.adjustedUnit i * ((W.shed A ext i).card:ℝ)
  have per (j : ℤ) : (∑ i ∈ A.filter (fun i => f i = j), g i) ≤
      (∑ e ∈ E j, Windows.clipped d e) + ∑ i ∈ univ.filter (fun i => f i = j), b i := by
    let B := univ.filter (fun i => f i = j)
    have bound := count j
    rw [← W.shed_total hT valid j] at bound
    have u (i : Fin L.m) (hi : f i = j) : L.adjustedUnit i = Windows.floorPrice d j :=
      by rw [←hi]; rfl
    have left : (∑ i ∈ A.filter (fun i => f i = j), g i) =
        ((A.filter (fun i => f i = j)).card:ℝ) * ceiling d j h := by
      rw [←nsmul_eq_mul,←sum_const]
      refine sum_congr rfl fun i hi => ?_
      rw [show g i = L.adjustedUnit i * (1 + h) from rfl,u i (mem_filter.mp hi).2]
      rfl
    have labels : ((E j).card:ℝ) * ceiling d j h ≤ ∑ e ∈ E j, Windows.clipped d e := by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum fun e he => priced e (mem_filter.mp he).1 j (mem_filter.mp he).2
    have fee : (∑ i ∈ B, ((W.shed A ext i).card:ℝ)) * ceiling d j h ≤ ∑ i ∈ B, b i := by
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      unfold b
      rw [u i (mem_filter.mp hi).2,ceiling,mul_comm 1.07204,mul_comm _ ((W.shed A ext i).card:ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hh.2])
        (Windows.floor_pos _ _).le) (Nat.cast_nonneg _)
    rw [left]
    have nn : 0 ≤ ceiling d j h := (Windows.floor_pos _ _).le.trans (floor_ceiling _ _ hh.1.le)
    exact (mul_le_mul_of_nonneg_right bound nn).trans (by rw [add_mul,add_comm];exact add_le_add labels fee)
  have inj : (J : Set ℤ).PairwiseDisjoint E := by
    intro j _ k _ ne
    exact disjoint_left.mpr fun e a b => ne (d.strict_price.injective
      ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))
  have incl : J.biUnion E ⊆ Q := by
    intro e he
    obtain ⟨j,_,h⟩ := mem_biUnion.mp he
    exact (mem_filter.mp h).1
  have cap := sum_le_sum_of_subset_of_nonneg (f:=Windows.clipped d) incl
    (fun e _ _ => (hc.nonneg e).trans (d.adjusted_ge _))
  have all := sum_le_sum (s:=J) fun j _ => per j
  rw [sum_add_distrib,←sum_biUnion inj,
    sum_fiberwise_of_maps_to (g:=f) (fun _ _ => mem_image_of_mem f (mem_univ _)) g,
    sum_fiberwise_of_maps_to (g:=f) (fun _ _ => mem_image_of_mem f (mem_univ _)) b] at all
  exact all.trans (add_le_add cap le_rfl)

end Reservations.Bands.Schedules.Realized
#print axioms Reservations.Bands.Schedules.Realized.band_payment
