import Reservations.SoftTodaySelect

/-!
# Direct witness selection bound

The pair probability on each soft edge is capped by the corresponding
discount. An owner may lose its old price bonus only when a minimizing
neighbor was excluded. This extra fee is charged once even for a vertex
incident with many chords, since only one can be owned there.
-/
noncomputable section
namespace Reservations.Paths.Coupling
open Finset Classical Polygon.Problem
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

namespace Ticket
variable (r : Ticket)

def penalty (z π : ℝ) := μ*z +
  if π ≤ ρ-r.b then bonus r.w r.b else 0

theorem penalty_nn {z : ℝ} (hn : 0 ≤ z) (π) : 0 ≤ r.penalty z π := by
  have h : 0 ≤ μ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.mu)
  refine add_nonneg (mul_nonneg h hn) ?_
  split
  · exact r.bonus_nn
  exact le_rfl

theorem fee_le {π y : ℝ} (hp : 0 ≤ π ∧ π ≤ ρ) (hy : 0 ≤ y ∧ y ≤ ρ) (z) :
    unitH π y * r.penalty z π ≤ μ*z*unitH π y + r.tax := by
  rw [mul_comm,penalty,add_mul]
  refine add_le_add (le_refl _) ?_
  split
  · exact r.missing hp hy (by assumption)
  rw [zero_mul]
  exact r.tax_nn

end Ticket

variable {V : Type} [DecidableEq V] {W : Finset V} {G H : V → V → Prop}

structure Table (W : Finset V) (G H : V → V → Prop) where
  bill : V → Ticket
  own : V → V → Prop
  z : V → V → ℝ
  π : V → V → ℝ
  y : V → V → ℝ
  soft : ∀ i ∈ W, ∀ j ∈ W, own i j → G i j ∧ ¬ H i j
  once : ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ W, own i j → own i k → j = k
  mass : ∀ i ∈ W, ∀ j ∈ W, own i j → 0 ≤ z i j
  price : ∀ i ∈ W, ∀ j ∈ W, G i j → 0 ≤ π i j ∧ π i j ≤ ρ
  connection : ∀ i ∈ W, ∀ j ∈ W, G i j → 0 ≤ y i j ∧ y i j ≤ ρ
  psym : ∀ i ∈ W, ∀ j ∈ W, G i j → π i j = π j i
  ysym : ∀ i ∈ W, ∀ j ∈ W, G i j → y i j = y j i

namespace Table
variable (q : Table W G H)

def cap (i j : V) := if H i j then 0 else unitH (q.π i j) (q.y i j)

def fee (i j : V) := if q.own i j then (q.bill i).penalty (q.z i j) (q.π i j) else 0

def rebate (i j : V) := if q.own i j then μ*q.z i j*unitH (q.π i j) (q.y i j) else 0

theorem cap_symm (hs : ∀ {i j}, H i j → H j i)
    {i j} (hi : i ∈ W) (hj : j ∈ W) (he : G i j) : q.cap i j = q.cap j i := by
  have h : H i j ↔ H j i := ⟨fun h => hs h,fun h => hs h⟩
  simp only [cap,h,q.psym _ hi _ hj he,q.ysym _ hi _ hj he]

theorem cap_nn {i j} (hi : i ∈ W) (hj : j ∈ W) (he : G i j) : 0 ≤ q.cap i j := by
  unfold cap
  split
  · exact le_rfl
  exact add_nonneg (mul_nonneg beta_nn (q.price _ hi _ hj he).1)
    (mul_nonneg delta_nn (abs_nonneg _))

theorem fee_nn (i) (hi : i ∈ W) (j) (hj : j ∈ W) : 0 ≤ q.fee i j := by
  unfold fee
  split
  · exact Ticket.penalty_nn _ (q.mass _ hi _ hj (by assumption)) _
  exact le_rfl

theorem charged (i) (hi : i ∈ W) :
    (∑ j ∈ W, q.cap i j * q.fee i j) ≤ (∑ j ∈ W, q.rebate i j) + (q.bill i).tax := by
  by_cases hit : ∃ j ∈ W, q.own i j
  · obtain ⟨j,hj,o⟩ := hit
    have zero (k) (hk : k ∈ W) (ne : k ≠ j) : ¬q.own i k :=
      fun h => ne (q.once _ hi _ hk _ hj h o)
    have he := q.soft _ hi _ hj o
    rw [sum_eq_single_of_mem j hj (fun k hk ne => by rw [fee,ite_eq_right (zero _ hk ne),mul_zero]),
      sum_eq_single_of_mem j hj (fun k hk ne => by rw [rebate,ite_eq_right (zero _ hk ne)])]
    rw [cap,fee,rebate,ite_eq_right he.2,ite_eq_left o,ite_eq_left o]
    exact (q.bill i).fee_le (q.price _ hi _ hj he.1) (q.connection _ hi _ hj he.1) _
  push Not at hit
  have z (j) (hj : j ∈ W) : q.cap i j * q.fee i j = q.rebate i j := by
    rw [fee,rebate,ite_eq_right (hit _ hj),ite_eq_right (hit _ hj),mul_zero]
  rw [sum_congr rfl z]
  exact le_add_of_nonneg_right (q.bill i).tax_nn

theorem select (p : Rates W G) (real : Realized W G p.x p.distance)
    (xp : ∀ i, p.x i = (q.bill i).prob) (hp : ∀ i j, p.H i j = q.cap i j)
    (le : ∀ {i j}, H i j → G i j) :
    ∃ F ⊆ W, (∀ i ∈ F, ∀ j ∈ F, ¬ H i j) ∧
      ζ*(∑ i ∈ W, (q.bill i).w) ≤ (∑ i ∈ W, (q.bill i).credit) +
        (∑ i ∈ W, ∑ j ∈ W, q.rebate i j) +
        ((∑ i ∈ F, (q.bill i).score) - ∑ i ∈ F, ∑ j ∈ F, q.fee i j) := by
  obtain ⟨F,sub,sp,hs⟩ := p.select real (fun i => (q.bill i).score) q.fee q.fee_nn
    (fun i hi j hj off => ite_eq_right (fun o => off (q.soft _ hi _ hj o).1)) H
    (fun i _ j _ h => ⟨le h,(hp i j).trans (ite_eq_left h)⟩)
  refine ⟨F,sub,sp,?_⟩
  have ha (i) (hi : i ∈ W) :
      ζ*(q.bill i).w ≤ (q.bill i).credit + (∑ j ∈ W, q.rebate i j) +
         (p.x i * (q.bill i).score - ∑ j ∈ W, p.H i j * q.fee i j) := by
    simp_rw [xp,hp]
    linarith only [(q.bill i).paid,q.charged i hi]
  have hsum := sum_le_sum ha
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_sub_distrib] at hsum
  exact hsum.trans (add_le_add le_rfl hs)

end Table
end Reservations.Paths.Coupling
#print axioms Reservations.Paths.Coupling.Table.select
