import Reservations.PrimaryLocalLimits
/-!
# §13, the state flow with the actual primary bill

The two schedules, split and source table are unchanged. At type one
the estimate uses the paid primary count, while the source target
continues to be selected by the nominal count. This only weakens the
hypothesis required to obtain an ordinary Allocation.Budget.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical FixedShares
set_option maxHeartbeats 2700000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {raw : J → ℕ}
    (F₀ : FixedShares Z) (c : PathHall.Room J)

def bills (raw : J → ℕ) : Prop :=
  ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    (incident D j ∨ D.Represented (row q)) →
    let p := firstCount q (raw j)
    ∀ C, 16384 * F₀.fees j C + c j C ≤ price q p C - primaryCount Z j

structure Solvency (T : StateTable Z) (raw : J → ℕ) : Prop where
  zero : ∀ j M, D.Top (D.ht M) (D.mark j) → ¬D.Represented (D.mark j) → incident D j →
    ∀ C, 8 * tripleRate D j + 32 * T.exposure j C ≤ 8
  one : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    (incident D j ∨ D.Represented (row q)) →
    let p := firstCount q (raw j)
    ∀ C, primaryCount Z j + 16384 * T.exposure j C ≤ price q p C

theorem finance (zero : F₀.ZeroPaid) (one : bills F₀ c raw)
    (path : PathHall.Fits (demand Z) c) : ∃ T : StateTable Z, Solvency T raw := by
  let S := F₀.schedule c
  have fits : S.scheme.Fits := PathHall.sufficient _ c (demand_nn Z) (demand_symm Z) path
  obtain ⟨R⟩ := S.scheme.route fits
  refine ⟨S.table R,?_,?_⟩
  · intro j M top no inc C
    have room : S.Room j C 32 (8 - 8 * tripleRate D j) := by
      have hz : number (Z j).code = 0 := no_code no
      refine ⟨0,le_rfl,fun v e => ?_,?_⟩
      · have h := F₀.weight c j C v e
        change 16384 * _ = demand Z j v.1 e / 2 at h
        simp [demand,shared,hz] at h
        unfold S
        rw [h,mul_zero,zero_mul]
      unfold S
      rw [fixed_zero F₀ c j C hz,zero_mul,add_zero]
      exact zero j M top no inc C
    linarith only [S.pays R j C room]
  intro j q hz hp inc p C
  have room : S.Room j C 16384 (price q p C - primaryCount Z j) := by
    refine ⟨1,by norm_num,fun v e => ?_,?_⟩
    · unfold S
      rw [F₀.weight,one_mul]
    rw [one_mul]
    exact one j q hz hp inc C
  linarith only [S.pays R j C room]

theorem actual_budget (reg : D.Regular) (hh : D.Distinct) (T : StateTable Z)
    (u : Allocation Z) (matchT : T.Matches u) (a : Tickets D) (sol : Solvency T raw) :
    u.Budget a (tableNumbers Z reg hh (localCount Z raw)) where
  zero j mk no b C := by
    unfold unmarked at mk
    push Not at mk
    obtain ⟨M,e⟩ := mk
    have top : D.Top (D.ht M) (D.mark j) := by rw [e]; exact D.height_top reg (hh.nz j)
    apply u.zero_budget a reg hh top b C
    by_cases inc : incident D j
    · exact (add_le_add_right (T.bill u matchT reg hh (no_code no) b C) _).trans
        (sol.zero j M top no inc C)
    rw [u.cost_clear inc,add_zero]
    linarith only [bounded_triples reg hh top]
  one j q hz off b C := by
    apply u.one_budget a reg hh q b C le_rfl
    rw [table_refill q reg hh (localCount Z raw) hz,local_single raw q hz]
    have paid : primaryCount Z j + u.sharedCount j b C ≤ price q (firstCount q (raw j)) C := by
      by_cases inc : incident D j ∨ D.Represented (row q)
      · exact (add_le_add_right (T.bill_one u matchT reg hh j b C) _).trans
          (sol.one j q hz off inc C)
      push Not at inc
      rw [u.share_clear inc.1,add_zero]
      have small : (firstCount q (raw j) : ℝ) ≤ 1536 := by
        exact_mod_cast small_first q (raw j) inc.2
      have h := initial reg hh raw q hz off (fun h => (inc.2 h).elim)
      rw [local_single raw q hz] at h
      exact ((h.trans small).trans (by norm_num : (1536:ℝ) ≤ 1669)).trans (price_floor q _ C)
    exact paid.trans_eq (by unfold price; dsimp only; ring)

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.actual_budget
#print axioms Reservations.Selection.System.Transfer.Isolated.finance
