import Reservations.HeadJointLocal
import Reservations.PathFields
import Reservations.GridBudget

/-!
# Lemma `head:joint` on a child of a concrete grid region

This uses the same path allowance and reserve as the path-accounting
modules. The price of the first and second losses is analyzed separately.
-/

noncomputable section
namespace Reservations.HeadPole
open Finset TSPGap RecursiveTSP
open Bands.Region.Schedule
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} (P : d.Region)

theorem parent_excess_nn (hx : x ∈ subtourLP n) : 0 ≤ Grid.excess x P.P := by
  unfold Grid.excess
  split
  · exact le_rfl
  · rename_i hp
    exact sub_nonneg.mpr (hx.2.2 _ P.upper.nonempty hp)

theorem child_excess_eq {U : Finset (Fin n)} (hu : U ∈ P.children) :
    Grid.excess x U = cutSum x U - 2 := by
  have h : U ≠ univ := by
    intro h
    have e := Subset.antisymm (P.mem_children.mp hu).2
      (show P.P ⊆ U by rw [h]; exact subset_univ _)
    exact P.not_lower le_rfl (e ▸ (P.mem_children.mp hu).1)
  exact ite_eq_right h

theorem outer_le (hx : x ∈ subtourLP n) {U : Finset (Fin n)} (hu : U ∈ P.children) :
    P.outer U ≤ 2 + Grid.excess x U := by
  rw [child_excess_eq P hu,P.split hu]
  have h : 0 ≤ ∑ B ∈ P.children, P.link U B :=
    sum_nonneg fun B _ => P.link_nn hx U B
  linarith [P.up_nn hx hu]

/-- The local head, continuation and extra toll terms in Lemma `head:joint`,
including the claimed surplus, with no part of the path allowance. -/
def nonpath (U : Finset (Fin n)) : ℝ :=
  let e := Grid.excess x P.P
  let r := Grid.excess x U
  let b := P.outer U
  headCoeff * supplement e r b (articulation P U) * Child.distribution e +
    contCoeff*b*Child.distribution (min e r) + (Column.cStar:ℝ) * deductions r b + saved r b

/-- **Concrete child form of the local joint bound.** -/
theorem child_joint (hx : x ∈ subtourLP n) {U : Finset (Fin n)} (hu : U ∈ P.children) :
    (Column.R:ℝ) * (allowance P U - reserveFee P U) + nonpath P U ≤
      Child.joint (Grid.excess x U) := by
  have hr : 0 ≤ Grid.excess x U := by rw [child_excess_eq P hu]; exact P.child_excess hx hu
  have h := joint_estimate (articulation P U) (parent_excess_nn P hx) hr (P.outer_nn hx U)
    (outer_le P hx hu)
  have ht : allow (Grid.excess x U) (P.outer U) (articulation P U) = allowance P U := by
    rw [child_excess_eq P hu]
    rfl
  have hp : penalty (Grid.excess x U) (P.outer U) = reserveFee P U := by
    rw [child_excess_eq P hu]
    rfl
  unfold cost at h
  rw [ht,hp] at h
  unfold nonpath
  dsimp only
  linarith only [h]

/-- The contribution at one parent price for any chosen set of remaining children. -/
theorem region_joint (hx : x ∈ subtourLP n) {S : Finset (Finset (Fin n))} (hs : S ⊆ P.children) :
    P.price * ((Column.R:ℝ) * (∑ U ∈ S, (allowance P U - reserveFee P U)) + ∑ U ∈ S, nonpath P U)
    ≤ P.price * ∑ U ∈ S, Child.joint (Grid.excess x U) := by
  refine mul_le_mul_of_nonneg_left ?_ (d.positive P.level).le
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hu => child_joint P hx (hs hu)

end Reservations.HeadPole
