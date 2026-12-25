import Reservations.PaperZeroPath
import Reservations.PaperZeroHall
import Reservations.PrimaryLocalLimits

/-!
# Constructing the initial shares

The type-zero capacities and their reduced cuts produce the initial
shares. On a path the schedule pays no fixed charges. At an eligible
vertex the initial estimate is 768, or any smaller number certified
by the local live-edge test.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} (T : ZeroData Z)
    (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    {raw : J → ℕ} {c : PathHall.Room J}

def PriceTest (raw : J → ℕ) (c : PathHall.Room J) : Prop :=
  ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    (incident D j ∨ D.Represented (row q)) →
    let p := firstCount q (raw j)
    (representedPath D j → ∀ C, c j C ≤ price q p C - p) ∧
    (¬representedPath D j →
      ∃ M : ℝ, 0 ≤ M ∧ (M = 768 ∨ Limit Z j M) ∧
        ∀ C,M*T.factor j C + c j C ≤ price q p C - p)

include reg hh ex

theorem solve (localTest : T.Local) (hall : T.Test) :
    ∃ F₀ : FixedShares Z, F₀.ZeroPaid ∧ ∀ (c : PathHall.Room J) j, number (Z j).code = 100 →
      ∀ C, 16384 * (F₀.schedule c).overhead j C ≤ 2 * 768 * T.factor j C * T.room j := by
  obtain ⟨R⟩ := T.routeData.route (T.fits hall)
  refine ⟨T.fixed R,T.zero_paid R reg hh localTest,?_⟩
  intro c j one C
  exact T.overhead_bound R reg hh ex c one C (by norm_num) (ordinary reg hh one)

theorem solve_limit (localTest : T.Local) (hall : T.Test) :
    ∃ F₀ : FixedShares Z, F₀.ZeroPaid ∧ ∀ (c : PathHall.Room J) j, number (Z j).code = 100 →
      ∀ C M, 0 ≤ M → Limit Z j M →
      16384 * (F₀.schedule c).overhead j C ≤ 2 * M * T.factor j C * T.room j := by
  obtain ⟨R⟩ := T.routeData.route (T.fits hall)
  exact ⟨T.fixed R,T.zero_paid R reg hh localTest,
    fun c _ one C _ mn lim => T.overhead_bound R reg hh ex c one C mn lim⟩

theorem owner (R : T.routeData.Route) (pr : T.PriceTest raw c) :
    (T.fixed R).OwnerRoom c raw := by
  intro j q hz hp act p C
  have one : number (Z j).code = 100 := by rw [hz,code_single q hp]
  have test := pr j q hz hp act
  rw [← FixedShares.fixed_cost _ c]
  by_cases path : representedPath D j
  · have bound := T.overhead_bound R reg hh ex c one C (by norm_num) (ordinary reg hh one)
    rw [T.path j (represented_one one) path,mul_zero] at bound
    exact (add_le_add_left bound _).trans (by rw [zero_add]; exact test.1 path C)
  obtain ⟨M,mn,h,fit⟩ := test.2 path
  have limit : Limit Z j M := h.elim (fun eq => eq.symm ▸ ordinary reg hh one) id
  have pay := T.overhead_bound R reg hh ex c one C mn limit
  have cap := mul_le_mul_of_nonneg_left (T.small j (fun z => z.1 (represented_one one)))
    (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) mn) (T.factor_bounds j C).1)
  exact (add_le_add_left (show 16384 * ((T.fixed R).schedule c).overhead j C ≤ M*T.factor j C
    by linarith only [pay,cap]) _).trans (fit C)

theorem funded (localTest : T.Local) (hall : T.Test) (pr : T.PriceTest raw c)
    (path : PathHall.Fits (FixedShares.demand Z) c) : FixedShares.Funded Z raw := by
  obtain ⟨R⟩ := T.routeData.route (T.fits hall)
  exact ⟨T.fixed R,c,T.zero_paid R reg hh localTest,T.owner reg hh ex R pr,path⟩

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.funded
