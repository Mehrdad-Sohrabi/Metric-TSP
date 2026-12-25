import Reservations.RestoredOffer

/-!
# Separating the fixed common deficit from the signed directional loss

Any surviving supplementary credit enters with a negative sign. The
difference is calculated on the original adjacency prices in both
directions. This includes the zero price of each free edge.
-/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {I P C : Type} {F : Offer n I P C}
  {x c : Edge n → ℝ} {s : I → ℝ} {z : ℝ}
  [Fintype I] (A : PrimaryFlow F x c s)

def loss (m : I → ℝ) := ∑ d, s d.1 * (m d.1-volume (A.a d))

theorem missing (m : I → ℝ) :
    A.deficit = 2*Completion.missing s m + A.loss m := by
  have h : (∑ d : Dir I, s d.1*(1-m d.1)) = 2*Completion.missing s m := by
    rw [Fintype.sum_prod_type,Completion.missing,mul_sum]
    apply sum_congr rfl
    intro i _
    simp [two_mul]
  rw [← h,loss,deficit,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  ring

variable {A} [PartialOrder P] {V : P → Type} {H : Cells (Cities n) V}
   [DecidableEq I] [Fintype C] [∀ q, DecidableEq (V q)] {S : ∀ q, Finset (Test (V q))}
   {y : Rows S ⊕ Dir I → ℝ} {m : I → ℝ} {b : ℝ}

def Restore.balance (R : A.Restore H S z y) (m : I → ℝ) :=
  (Column.J:ℝ)*A.loss m + Diagram.costs F c ⬝ᵥ R.restore + Diagram.costs F c ⬝ᵥ R.special

theorem Restore.fixed (R : A.Restore H S z y) (h : R.balance m ≤ (Column.J:ℝ)*b) :
    R.price ≤ (Column.J:ℝ)*(2*Completion.missing s m + b) := by
  rw [price,A.missing m]
  unfold balance at h
  linarith only [h]

end Reservations.Purchase.Offer.PrimaryFlow

namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
variable {n : ℕ} {I P C : Type} {F : Offer n I P C}
  {x c : Edge n → ℝ} {s : I → ℝ} [Fintype I] (A : PrimaryFlow F x c s)
include A

theorem PrimaryFlow.supply (d : Dir I) : ∃ j e, F.buy j = .primary d e := by
  obtain ⟨j,h,_⟩ := A.pick d
  unfold scope at h
  cases he : F.buy j with
  | extra e => simp [he] at h
  | auxiliary B => simp [he] at h
  | primary d' e =>
    have hh : d' = d := by simpa [he] using h
    exact ⟨j,e,hh ▸ he⟩

theorem PrimaryFlow.outbound (u : Cities n) (hu : u ≠ Fin.last n) :
    ∃ j e, F.buy j = .extra e ∧ F.edge j = (u,Fin.last n) := by
  obtain ⟨j,h,e⟩ := A.extras u (Fin.last n) hu hu
  unfold scope at h
  cases he : F.buy j with
  | extra b => exact ⟨j,b,he,e⟩
  | primary d b => simp [he] at h
  | auxiliary B => simp [he] at h

end Reservations.Purchase.Offer
