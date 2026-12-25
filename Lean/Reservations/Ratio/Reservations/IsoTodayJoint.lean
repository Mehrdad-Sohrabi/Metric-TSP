import Reservations.IsoToday720

/-!
# §13, compensating a dropped primary at a partner singleton

When a funded active triple is omitted, the edge charge can increase.
The increase is bounded by the decrease of the primary charge. These
counts are measured on the same mask and signs and the primary price
is independent of which neighbor is currently tested.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical Signed.Table
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j y i : J} {b : Bool} {q : D.SinglePair j}
    {primary live : Mask A → (J → Bool) → Prop}

def counted (D : System I J A) (j : J) (primary : Mask A → (J → Bool) → Prop) :=
  16384 * D.chargeMean j (fun x s => ind (primary x s))

def promoted (q : D.SinglePair j) (primary : Mask A → (J → Bool) → Prop)
    (x : Mask A) (s : J → Bool) :=
  primary x s ∨ extra q x s

/-- Count the primary once, regardless of the number of incident edges. -/
theorem joint (q : D.SinglePair j) (i : J) (b : Bool)
    (bound : ∀ x s, live x s → eligible q i b x s ∧ ¬primary x s) :
    counted D j primary + 16384 * (2 * D.mean (fun x s => ind (live x s))) ≤
      counted D j (promoted q primary) + 16384 * remainder q i b := by
  have point (x : Mask A) (s : J → Bool) :
      miss (D.mark j) x * ind (primary x s) + ind (live x s) ≤
      miss (D.mark j) x * ind (promoted q primary x s) +
        ind (eligible q i b x s ∧ ¬extra q x s) := by
    by_cases ev : live x s
    · obtain ⟨ok,no⟩ := bound x s ev
      by_cases ex : extra q x s <;> simp [promoted,miss,ind,ev,ok,no,ex,ok.1]
    rw [show ind (live x s) = 0 from by simp [ind,ev]]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ind_imp (fun h => Or.inl h)) (miss_bounds _ _).1)
      (ind_nonneg _)
  have h := D.mean_mono point
  rw [D.mean_add,D.mean_add] at h
  unfold counted chargeMean remainder
  linarith only [h]

theorem joint720 [Fintype I] (reg : D.Coordinates) (hh : D.Distinct)
    (B C : LowerPair q) (bd : Boundary q y i b)
    {l : I → V × V} (hg : Represents l D.raw univ)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (yes : D.Represented (D.mark q.k))
    (u : C.u = B.u) (bit : C.a = !B.a)
    (bound : ∀ x s, live x s → eligible q i b x s ∧ ¬primary x s) :
    counted D j primary + 16384 * (2 * D.mean (fun x s => ind (live x s))) ≤
      counted D j (promoted q primary) + 1440 := by
  linarith only [joint q i b bound, bound720 hh B C bd hg top u bit reg yes]

/-- Average capacity after using the actual primary count. The larger
record continues to set the source budget L. -/
theorem adjusted_budget {actual nominal shared L ρ : ℝ}
    (c : actual ≤ nominal) (joint : actual + 16384 * shared ≤ nominal + 1440)
    (allow : 720 ≤ L) (risk : 0 ≤ ρ ∧ ρ ≤ 417) :
    let M := L + (nominal-actual)
    let η := ρ / M
    16384 * shared ≤ 2 * M ∧ 0 ≤ η ∧ η ≤ 2/3 ∧
      actual + M * (1 - η) = nominal + L - ρ ∧
      actual + M * (1 + η) = nominal + L + ρ := by
  intro M η
  have good : 720 ≤ M := by unfold M; linarith
  have pos : 0 < M := by linarith
  have eq : M*η = ρ := mul_div_cancel₀ _ pos.ne'
  refine ⟨by unfold M;linarith,div_nonneg risk.1 pos.le,
    (div_le_iff₀ pos).mpr (by linarith [risk.2]),?_,?_⟩
  · rw [mul_sub,eq,mul_one]; unfold M; ring
  rw [mul_add,eq,mul_one]; unfold M; ring

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.joint720
#print axioms Reservations.Selection.System.Transfer.Isolated.adjusted_budget
