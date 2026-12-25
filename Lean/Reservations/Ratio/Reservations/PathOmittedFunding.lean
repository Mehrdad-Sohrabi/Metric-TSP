import Reservations.PathOrientedPremium

/-!
# Section 6.4, paying the grouped edges from the omitted ends

Each group has an omitted edge and at most two members. Its average
dominates the members' averages. The heavy-edge lower bound h pays
both f terms. The same omitted edge is used at most twice in total.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.OrientedBlock
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Residual
open Paths.Polygon.Problem Paths.Search
set_option maxHeartbeats 2600000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {H T : Labels q.final.card} {J : Finset (Piece n)}
  (B : q.OrientedBlock J H T) (G : Edges n)
  (Q : Book q.F q.U) (l : Label q.final.card → Label n) {e : Label q.final.card}

structure Payers (B : q.OrientedBlock J H T) (Q : Book q.F q.U) where
  pay : Label q.final.card → Label q.final.card
  omitted : ∀ e ∈ B.groupEdges, pay e ∈ q.heavyPool J \ H
  heavier : ∀ e ∈ B.groupEdges, Q.average x e ≤ Q.average x (pay e)
  capacity : ∀ p ∈ q.heavyPool J \ H, (B.groupEdges.filter fun e => pay e = p).card ≤ 2

variable {B Q}

def no_groups (h : B.groupEdges = ∅) : Payers B Q where
  pay := id
  omitted := by simp [h]
  heavier := by simp
  capacity := by simp [h]

namespace Payers
variable (P : Payers B Q)

theorem at_omitted (hx : x ∈ subtourLP n) (hq : q.Full) (hp : e ∈ q.heavyPool J \ H) :
    (Column.f:ℝ)*(∑ a ∈ B.groupEdges.filter (fun a => P.pay a = e), Q.average x a) ≤
      Q.available x e := by
  have hs := (mem_inter.mp (mem_sdiff.mp hp).1).1
  have he := (mem_filter.mp hs).1
  have hz := q.prescribed_bound hx hq e (mem_union_left _ hs)
  have hf : 0 ≤ (Column.f:ℝ) := Incidence.paperPolicy.nonneg
  have ha := (Q.average_range hx he hz).1
  have h : (∑ a ∈ B.groupEdges.filter (fun a => P.pay a = e), Q.average x a) ≤
      2*Q.average x e := by
    refine (sum_le_sum (g := fun _ => Q.average x e) (fun a hh => ?_)).trans ?_
    · obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
      exact (P.heavier a h₁).trans_eq (congrArg (Q.average x) h₂)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast P.capacity e hp) ha
  linarith only [mul_le_mul_of_nonneg_left h hf,Q.two_f_available hx he hz]

include P in
theorem pays (hx : x ∈ subtourLP n) (hq : q.Full) :
    (Column.f:ℝ)*(∑ e ∈ B.groupEdges, Q.average x e) ≤
      ∑ e ∈ q.heavyPool J \ H, Q.available x e := by
  rw [← sum_fiberwise_of_maps_to P.omitted (Q.average x),mul_sum]
  exact sum_le_sum fun _ he => P.at_omitted hx hq he

include P in
theorem premium (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hH : H ⊆ q.heavyPool J) :
    (∑ e ∈ H, Q.correction x e (l e)) + B.preSaving G Q l ≤
      ρ * ((B.bill G).net + q.blockLosses J + q.hardLoss J + q.overcharge J) +
      ∑ e ∈ q.heavyPool J \ H, Q.available x e := by
  have h := sum_le_sum (s := H) fun _ he => B.link_price G Q l hx hq hH he
  have hs : B.groupEdges ⊆ H := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hs] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (B.discounted_block G hx hq hj) rho_nn)
    (P.pays hx hq))

end Payers
end Reservations.Bands.Region.Schedule.OrientedBlock
