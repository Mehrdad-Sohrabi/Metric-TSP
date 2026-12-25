import Reservations.RestoreVolume

/-!
# The restoration part of the sweep price

The price of the corrected sweep splits into the signed loss, the
restoration purchases, the supplementary purchases and the advance
vector. The restoration purchases are grouped by original tail cell.
Given a price per unit for each tail cell, `restored_volume` bounds
their total, as in the proof of Lemma `head:cover`.
-/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V} {x c : Edge n → ℝ} {s : I → ℝ}
   [Fintype I] [DecidableEq I] [∀ q, DecidableEq (V q)] [Fintype C]
   {A : PrimaryFlow F x c s} (D : Diagram F H)
   {S : ∀ q, Finset (Test (V q))} {z : ℝ} {y : Rows S ⊕ Dir I → ℝ}

namespace Program
variable (Q : A.Program H S z y) [Fintype P]

/-- The original tail cells of all directions. -/
def tails : Finset (Finset (Cities n)) := univ.image D.tail

/-- The bound of `restored_volume` on one tail cell. -/
def volumeCap (x : Edge n → ℝ) (r : Fin n) (z : ℝ) (U : Finset (Cities n)) : ℝ :=
  min ((cutSum (splitPoint x r) U - 2) / 2)
    (max 0 (cutSum (splitPoint x r) U - 2 - Retention.eta z) / (2 - Retention.eta z))

variable [LinearOrder Q.events]

/-- Cost of the purchases that restore lost portions. -/
def restoreCost : ℝ :=
  ∑ t, if (Q.scan.atom t).isLeft then Diagram.costs F c (A.label (Q.scan.atom t)) * Q.scan.buy t
    else 0

/-- Cost of the purchases of supplementary columns. -/
def supplyCost : ℝ :=
  ∑ t, if (Q.scan.atom t).isLeft then 0
    else Diagram.costs F c (A.label (Q.scan.atom t)) * Q.scan.buy t

theorem split_cost :
    (∑ t, Diagram.costs F c (A.label (Q.scan.atom t)) * Q.scan.buy t) =
      Q.restoreCost + Q.supplyCost := by
  unfold restoreCost supplyCost
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

/-- The restoration purchases cost at most the unit price of each tail cell times its
volume bound, provided every positive label portion costs at most the unit price of its
tail cell. -/
theorem restore_cost (vir : D.Virtual) (lam : D.Nested)
    (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y) (ord : Q.Ordered D)
    (unit : Finset (Cities n) → ℝ) (nn : ∀ U, 0 ≤ unit U)
    (price : ∀ l, 0 < A.weight l → Diagram.costs F c (A.column l) ≤ unit (D.tail l.1)) :
    Q.restoreCost ≤ ∑ U ∈ tails D, unit U * volumeCap x F.root z U := by
  have step : Q.restoreCost ≤
      ∑ t, ∑ U ∈ tails D, if group D U (Q.scan.atom t) then unit U * Q.scan.buy t else 0 := by
    refine sum_le_sum fun t _ => ?_
    obtain ⟨⟨r,b⟩,hy,one,off⟩ := t
    cases b with
    | inr j =>
      simp [Program.scan,group]
    | inl l =>
      have pos : 0 < A.weight l := (mem_filter.mp (show l ∈ A.losses H r.snd.val from off)).2.1
      have mem : D.tail l.1 ∈ tails D := mem_image.mpr ⟨l.1,mem_univ _,rfl⟩
      rw [sum_eq_single_of_mem _ mem (fun U _ ne => by
        simp only [Program.scan,group]
        exact ite_eq_right (fun h => ne h.symm))]
      simp only [Program.scan,Sum.isLeft_inl,↓reduceIte,group]
      exact mul_le_mul_of_nonneg_right (price l pos) (Q.scan.nonneg _)
  refine step.trans ?_
  rw [sum_comm]
  refine sum_le_sum fun U hU => ?_
  obtain ⟨d,_,rfl⟩ := mem_image.mp hU
  have vol := Q.restored_volume D vir lam ok hx hz la ord d
  have eq : (∑ t, if group D (D.tail d) (Q.scan.atom t) then unit (D.tail d) * Q.scan.buy t
      else 0) = unit (D.tail d) * Q.scan.total Q.scan.buy (group D (D.tail d)) := by
    unfold Heads.Scan.total
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [eq]
  exact mul_le_mul_of_nonneg_left vol (nn _)

end Program

variable {D}
variable [Fintype P] (A) (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))

/-- The price of the sweep with the restoration part bounded tail cell by tail cell.
What remains are the supplementary purchases and the advance vector. -/
theorem sweep_bound (vir : D.Virtual) (lam : D.Nested)
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y)
    (v : C → ℝ) (nn : 0 ≤ v) (m : I → ℝ)
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (price : ∀ l, 0 < A.weight l → Diagram.costs F c (A.column l) ≤ unit (D.tail l.1)) :
    let Q := A.choose D ok z y v nn
    letI := Q.order D
    (A.sweep D ok y hx hz v nn).balance m ≤
      (Column.J:ℝ)*A.loss m + (∑ U ∈ Program.tails D, unit U * Program.volumeCap x F.root z U) +
        Q.supplyCost + Diagram.costs F c ⬝ᵥ v := by
  intro Q
  let _ := Q.order D
  rw [sweep_price,residualPrice]
  change (Column.J:ℝ)*A.loss m + (∑ t, Diagram.costs F c (A.label (Q.scan.atom t))*Q.scan.buy t) +
    Diagram.costs F c ⬝ᵥ v ≤ _
  rw [Q.split_cost]
  have h := Q.restore_cost D vir lam ok hx hz la (Q.by_order D) unit unn price
  linarith only [h]

end Reservations.Purchase.Offer.PrimaryFlow
