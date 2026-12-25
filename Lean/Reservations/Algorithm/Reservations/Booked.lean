import Reservations.BookRows
import Reservations.BookCost

/-! # One joint vector from the extras and completed primaries -/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {I P C : Type} {F : Offer n I P C}
  [Fintype I] [DecidableEq I] [Fintype C]
  {c : Edge n → ℝ} {least : I → Edge n} {f : Flow n} {a : Dir I → Flow n}

def booked (F : Offer n I P C) (f : Flow n) (a : Dir I → Flow n) :=
  F.book .extra f + ∑ d, F.book (.primary d) (a d)

omit [DecidableEq I] [Fintype C] in
theorem booked_nn (F : Offer n I P C) (hf : ∀ h t, 0 ≤ f h t)
    (ha : ∀ d h t, 0 ≤ a d h t) : 0 ≤ F.booked f a :=
  add_nonneg (F.book_nn _ hf) (sum_nonneg fun d _ => F.book_nn _ (ha d))

variable (he : F.accepts .extra f) (hp : ∀ d, F.accepts (.primary d) (a d))
include he hp

omit [DecidableEq I] in
theorem booked_cost (good : ∀ j, (F.buy j).Good c least) :
    Diagram.costs F c ⬝ᵥ F.booked f a =
    p*(bill c F.root f + ∑ d, bill c F.root (a d)) := by
  rw [booked,dotProduct_add,dotProduct_sum,paid_extra _ he,mul_add,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun d _ => paid_primary good (hp d))

variable [PartialOrder P] {V : P → Type} (H : Cells (Cities n) V)
  [∀ q, DecidableEq (V q)] (S : ∀ q, Finset (Test (V q)))

theorem booked_direction (d : Dir I) :
    ((incidence S (F.arcs H) F.target) *ᵥ (F.booked f a)) (.inr d) = volume (a d) := by
  change (fun j => if F.target j = some d then (1:ℝ) else 0) ⬝ᵥ F.booked f a = _
  rw [booked,dotProduct_add,dotProduct_sum,book_primary he]
  simp_rw [fun i => book_primary (hp i) d]
  simp [Scope.direction]

def owned (F : Offer n I P C) (q : P) := univ.filter (fun d => q = F.parent d)

theorem booked_test (q : P) (X : ↥(S q)) :
    ((incidence S (F.arcs H) F.target) *ᵥ (F.booked f a)) (.inl ⟨q,X⟩) =
      contribution f a (F.owned q) (H.expand X.val.inside) (H.expand X.val.outside) := by
  change (fun j => Test.coeff (F.arcs H q j) X.val) ⬝ᵥ F.booked f a = _
  rw [booked,dotProduct_add,dotProduct_sum,book_local H he]
  simp_rw [fun i => book_local H (hp i) X.val]
  rw [ite_eq_left (show (Scope.extra : Scope (Dir I) P).counts F.parent q from trivial)]
  rw [← sum_filter]
  have eq : univ.filter (fun i => (Scope.primary i).counts F.parent q) = (F.owned q)ᶜ := by
    ext i
    rw [mem_filter,mem_compl,owned,mem_filter]
    simp [Scope.counts]
  rw [eq]
  unfold contribution
  simp only [sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end Reservations.Purchase.Offer
