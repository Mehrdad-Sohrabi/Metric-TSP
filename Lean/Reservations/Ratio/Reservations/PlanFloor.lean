import Reservations.MeanLowerB

/-!
# The plan's floors are nonnegative off the type-one key-33 panel

`OwnerPlan.floor` is `E` times an interpolated fee (`extendFee`) between the owner's `need` and its
cap, at type zero and type one (minus the key-33 indicator at type one), and zero otherwise. The
fee is at least the need, hence nonnegative, whenever the need lies between zero and the cap and
its stage mean is within the budget (`extendFee_nonneg`); the plan's `zeroRange`, `zeroBudget`,
`needRange` and `budget` give exactly this (`OwnerPlan.floor_nonneg`). So the floor hypothesis of
the per-case `meanC`/`meanB` lemmas is discharged by the plan itself (`meanC_free_single'`,
`meanC_free_double'`, `meanB_free'`).
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

/-- The interpolated fee is at least the need, hence nonnegative, under the budget. -/
theorem extendFee_nonneg {j : J} {b C : Bool} {g cap : Draw J A} {t : ℝ}
    (hg : ∀ x s, 0 ≤ g x s) (point : ∀ x s, g x s ≤ cap x s)
    (lo : D.stageMean j b C false g ≤ t) (x : Mask A) (s : J → Bool) :
    0 ≤ D.extendFee j b C g cap t x s := by
  have hμ : D.stageMean j b C false g ≤ D.stageMean j b C false cap := D.stage_mono j b C false point
  have ha : 0 ≤ (t - D.stageMean j b C false g) /
      (D.stageMean j b C false cap - D.stageMean j b C false g) :=
    div_nonneg (by linarith) (by linarith)
  have hp : 0 ≤ cap x s - g x s := by linarith [point x s]
  unfold extendFee
  have := mul_nonneg ha hp
  linarith [hg x s]

/-- The plan's floors are nonnegative off the type-one key-33 panel. -/
theorem OwnerPlan.floor_nonneg {Z : D.Family} (w : OwnerPlan Z) (i : J) (b : Bool) (x : Mask A)
    (s : J → Bool) (h33 : ¬ (number (Z i).code = 100 ∧ ((Z i).item x s).key = 33)) :
    0 ≤ w.floor i b x s := by
  unfold OwnerPlan.floor
  split_ifs with h0 h1
  · -- type zero
    have hz : ∃ no, Z i = .empty no := by
      cases hp : Z i with
      | empty no => exact ⟨no, rfl⟩
      | single q =>
        rw [hp] at h0
        simp only [Profile.code] at h0
        split_ifs at h0 <;> simp [number] at h0
      | double P =>
        have := code_double P
        rw [hp] at h0
        omega
    obtain ⟨no, hp⟩ := hz
    have hb := w.zeroBudget i no hp b (decide (x (D.value i b) = 0))
    apply mul_nonneg (by norm_num)
    exact extendFee_nonneg (fun x s => (w.zeroRange i x s).1) (fun x s => (w.zeroRange i x s).2)
      hb x s
  · -- type one, off key 33
    have hk : ((Z i).item x s).key ≠ 33 := fun e => h33 ⟨h1, e⟩
    have hq : ∃ q : D.SinglePair i, Z i = .single q ∧ ¬ D.pairedChild i := by
      cases hp : Z i with
      | empty no =>
        rw [hp] at h1
        simp [Profile.code, number] at h1
      | single q =>
        refine ⟨q, rfl, fun hpc => ?_⟩
        rw [hp] at h1
        simp [Profile.code, hpc, number] at h1
      | double P =>
        have := code_double P
        rw [hp] at h1
        omega
    obtain ⟨q, hp, hpc⟩ := hq
    have he : (Z i).event 33 x s = 0 := by simp [Profile.event, ind, hk]
    rw [he, sub_zero]
    apply mul_nonneg (by norm_num)
    have hr := w.needRange i q hp hpc (decide (x (D.value i b) = 0))
    have hb := w.budget i q hp hpc b (decide (x (D.value i b) = 0))
    rw [hp] at *
    exact extendFee_nonneg (fun x s => (hr x s).1) (fun x s => (hr x s).2) hb x s
  · exact le_rfl

/-- `meanC` at an owner with a free singly represented lower donor, from the plan alone. -/
theorem meanC_free_single' (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (q' : D.SinglePair q.i)
    (hZi : Z q.i = .single q') {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hα : (w.numbers j).α ≤ 64) (b C : Bool) :
    (w.numbers j).takeC ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) :=
  meanC_free_single reg hh Z w q hpc q' hZi top hm
    (fun x s _ _ h33 => w.floor_nonneg q.i q.b x s h33) hα b C

/-- `meanC` at an owner with a free double lower donor of layout `31x` or `32x`, from the plan. -/
theorem meanC_free_double' (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (P : D.Doubled q.i)
    (hZi : Z q.i = .double P) (hlow : number (Z q.i).code < 330)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hα : (w.numbers j).α ≤ 128) (b C : Bool) :
    (w.numbers j).takeC ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) :=
  meanC_free_double reg hh Z w q hpc P hZi hlow top hm
    (fun x s _ _ h33 => w.floor_nonneg q.i q.b x s h33) hα b C

/-- `meanB` at an owner with a free lower donor, from the plan alone. -/
theorem meanB_free' (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.i))
    (hcode : number (Z q.i).code ≠ 0) (hlow : number (Z q.i).code < 330)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeB ≤
      D.stageMean j b C false
        (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) :=
  meanB_free reg hh Z w q hpc G hcode hlow top hm
    (fun x s _ _ h33 => w.floor_nonneg q.i q.b x s h33) hβ b C

end Reservations.Selection.System
