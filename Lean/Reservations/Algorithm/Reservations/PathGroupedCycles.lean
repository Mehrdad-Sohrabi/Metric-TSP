import Reservations.PathEndOrder
import Reservations.PathSkippedExact

/-!
# Section 6.4, grouping terminal links on fundamental cycles

A grouping only records which skipped edge is associated with a
terminal link, that removing this link separates the skipped ends,
and the limit of two links per group. Both the rank allowance and
the premium comparison follow, without any numerical inputs about
individual group prices or deficits.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.HeavyDirections
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing SimpleGraph
open Paths.Polygon.Problem Paths.Search Paths.Graphic
set_option maxHeartbeats 2300000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {H T : Labels q.final.card} {J : Finset (Piece n)}
  (A : q.HeavyDirections J H T) (group : Piece n → Finset (Piece n))

def groupLinks := H.filter fun e => A.peer e ∈ A.grouped group (A.owner e)

theorem count_groups :
    (∑ U ∈ J ∩ q.ordinary, ((A.grouped group U).card:ℝ)) = (A.groupLinks group).card := by
  have h := A.sum_held (fun U V => if V ∈ A.grouped group U then (1:ℝ) else 0)
  have hs (U) : A.grouped group U ⊆ A.held U := inter_subset_left.trans sdiff_subset
  simp only [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hs _),sum_const,nsmul_eq_mul,
    mul_one] at h
  exact h

structure Pairing where
  pay : Label q.final.card → Label q.final.card
  many : (A.groupLinks group).Nonempty → 2 ≤ (q.terminals J).card
  terminal : ∀ e ∈ A.groupLinks group, e ∉ q.insideLinks J
  omitted : ∀ e ∈ A.groupLinks group, pay e ∈ q.heavyPool J \ H
  separates : ∀ e ∈ A.groupLinks group, ¬ Paths.Search.joined (H.erase e) (pay e)
  capacity : ∀ p ∈ q.heavyPool J \ H, ((A.groupLinks group).filter fun e => pay e = p).card ≤ 2

namespace Pairing
variable {A group} (P : A.Pairing group) {Q : Book q.F q.U}

include P in
theorem count (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) :
    (∑ U ∈ J ∩ q.ordinary, ((A.grouped group U).card:ℝ)) ≤ 2*q.skipSlots H J := by
  rw [A.count_groups]
  by_cases hs : (A.groupLinks group).Nonempty
  · rw [skipSlots,ite_eq_left (P.many hs),q.skipped_eq_omitted hj hh]
    have h := sum_le_sum (s := q.heavyPool J \ H) P.capacity
    have he := sum_fiberwise_of_maps_to P.omitted (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one] at he h
    rw [he,mul_comm] at h
    exact_mod_cast h
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  exact mul_nonneg (by norm_num) (ite_nonneg (Nat.cast_nonneg _) le_rfl)

def applyTo (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (main : Piece n → Finset (Piece n)) (bypass : Finset (Piece n)) : q.OrientedBlock J H T :=
  ⟨A,group,main,bypass,P.count hj hh⟩

def funding (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hh : SearchTree (q.heavyPool J) (q.endPrice Q J) H)
    (main : Piece n → Finset (Piece n)) (bypass : Finset (Piece n)) :
    (P.applyTo hj (q.first_search Q hx hq hh).1 main bypass).Payers Q where
  pay := P.pay
  omitted := P.omitted
  capacity := P.capacity
  heavier := fun e he => omitted_priority hh hx hq (P.terminal e he)
    (mem_sdiff.mp (P.omitted e he)).1 (P.separates e he)

end Pairing
end Reservations.Bands.Region.Schedule.HeavyDirections
