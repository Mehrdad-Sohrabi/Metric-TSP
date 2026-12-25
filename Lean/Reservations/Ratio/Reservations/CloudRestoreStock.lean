import Reservations.CloudRestoreVolume

/-! No restoration buys more than the original pool of an orientation.
Geometric cuts, connected blocks, or total stock can be used for a tail. -/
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


def inStock (A : PrimaryFlow F x c s) (U : Finset (Cities n)) :=
  ∑ d : Dir I, if D.tail d = U then Twins.volume (A.a d) else 0

def Permitted (A : PrimaryFlow F x c s) (z : ℝ) (U : Finset (Cities n)) (fee : ℝ) : Prop :=
  Program.volumeCap x F.root z U ≤ fee ∨ A.GroupLimit D U fee ∨ inStock D A U ≤ fee

namespace Program
variable (Q : A.Program H S z y) [Fintype P]
variable [LinearOrder Q.events]

theorem purchase_stock (U : Finset (Cities n)) :
    Q.scan.total Q.scan.buy (group D U) ≤ inStock D A U := by
  let stock := fun l : LabelPart n I => Q.scan.total Q.scan.buy (· = .inl l)
  have eq : Q.scan.total Q.scan.buy (group D U) =
      ∑ l : LabelPart n I, if D.tail l.1 = U then stock l else 0 := by
    unfold stock Heads.Scan.total
    conv => rhs; rw [← sum_filter,sum_comm]
    simp only [sum_filter]
    refine sum_congr rfl fun t _ => ?_
    cases h : Q.scan.atom t with
    | inr b => simp [group]
    | inl l =>
      rw [sum_eq_single l]
      · by_cases heq : D.tail l.1 = U <;> simp [group,heq]
      · intro k _ hk
        simp [Ne.symm hk]
      simp
  have cap : (∑ l : LabelPart n I, if D.tail l.1 = U then stock l else 0) ≤
      ∑ l : LabelPart n I, if D.tail l.1 = U then A.weight l else 0 := by
    refine sum_le_sum fun l _ => ?_
    split
    · exact Q.scan.once (.inl l)
    exact le_rfl
  rw [eq]
  refine cap.trans_eq ?_
  rw [inStock,Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : D.tail d = U
  · simp only [h,ite_true,weight,Twins.volume,Fintype.sum_prod_type]
  simp [h]

theorem limited_volume (vir : D.Virtual) (lam : D.Nested)
    (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y)
    (ord : Q.Ordered D) (d : Dir I) {fee : ℝ} (estimate : Permitted D A z (D.tail d) fee) :
    Q.scan.total Q.scan.buy (group D (D.tail d)) ≤ fee := by
  rcases estimate with standard|groups|stock
  · exact (Q.restored_volume D vir lam ok hx hz la ord d).trans standard
  · exact Q.grouped_volume D vir lam ok hx hz la ord d groups
  exact (Q.purchase_stock D _).trans stock

end Program
end Reservations.Purchase.Offer.PrimaryFlow
#print axioms Reservations.Purchase.Offer.PrimaryFlow.Program.limited_volume
