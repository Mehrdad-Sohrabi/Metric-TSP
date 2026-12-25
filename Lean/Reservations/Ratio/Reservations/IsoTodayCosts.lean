import Reservations.IsoTodayJoint
/-!
# §13, applying the isolated discount with the original shift

The allowance and the ratio ρ/Λ continue to use the same panel count
as the source tables. Half of the slack in this count can instead be
spent on any one of the incident edges. The first flow allocates total
edge share at most 1/2 at this owner.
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

theorem below_promoted (q : D.SinglePair j) (primary : Mask A → (J → Bool) → Prop) :
    counted D j primary ≤ counted D j (promoted q primary) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 16384)
  apply D.charge_mono
  exact fun _ _ => ind_imp Or.inl

theorem shifted_room {P N L factor : ℝ}
    (pn : P ≤ N) (upper : factor ≤ 2) :
    P + (L + (N-P)/2) * factor ≤ N + L * factor := by
  linarith only [mul_le_mul_of_nonneg_left upper (sub_nonneg.mpr pn)]

theorem nominal_cost {P N L ρ : ℝ} (pn : P ≤ N) (allow : 720 ≤ L)
    (risk : 0 ≤ ρ ∧ ρ ≤ 417) :
    let M := L + (N-P)/2
    let η := ρ / L
    0 ≤ η ∧ η ≤ 2/3 ∧ 0 ≤ M ∧
    P + M * (1-η) ≤ N + L - ρ ∧ P + M * (1+η) ≤ N + L + ρ := by
  intro M η
  have pos : 0 < L := by linarith
  have etaLo : 0 ≤ η := div_nonneg risk.1 pos.le
  have etaHi : η ≤ 2/3 := (div_le_iff₀ pos).mpr (by linarith [risk.2])
  have eq : L*η = ρ := mul_div_cancel₀ _ pos.ne'
  refine ⟨etaLo,etaHi,by unfold M; linarith,?_,?_⟩
  · exact (shifted_room (L:=L) (factor:=1-η) pn (by linarith)).trans_eq
      (by rw [mul_sub,mul_one,eq]; ring)
  exact (shifted_room (L:=L) (factor:=1+η) pn (by linarith)).trans_eq
    (by rw [mul_add,mul_one,eq]; ring)

theorem effective_limit {P N L mass : ℝ} (allow : 720 ≤ L)
    (joint : P + 16384 * mass ≤ N + 1440) :
    16384 * mass ≤ 2 * (L + (N-P)/2) := by linarith

/-- An isolated high owner can use the original shift in both states.
Neither the slack nor the shift depends on the boundary edge. -/
theorem high_cost [Fintype I] (reg : D.Coordinates) (hh : D.Distinct)
    (B C : LowerPair q) (bd : Boundary q y i b)
    {l : I → V × V} (hg : Represents l D.raw univ)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (yes : D.Represented (D.mark q.k))
    (u : C.u = B.u) (bit : C.a = !B.a)
    (bound : ∀ x s, live x s → eligible q i b x s ∧ ¬primary x s)
    {N L ρ : ℝ} (cap : counted D j (promoted q primary) ≤ N)
    (allow : 720 ≤ L) (risk : 0 ≤ ρ ∧ ρ ≤ 417) :
    let P := counted D j primary
    let M := L + (N-P)/2
    let η := ρ / L
    16384 * (2 * D.mean (fun x s => ind (live x s))) ≤ 2*M ∧
    0 ≤ η ∧ η ≤ 2/3 ∧ 0 ≤ M ∧
    P + M * (1-η) ≤ N + L - ρ ∧ P + M * (1+η) ≤ N + L + ρ := by
  refine ⟨effective_limit allow ?_, nominal_cost ((below_promoted q primary).trans cap) allow risk⟩
  exact (joint720 reg hh B C bd hg top yes u bit bound).trans (add_le_add_left cap _)

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.high_cost
