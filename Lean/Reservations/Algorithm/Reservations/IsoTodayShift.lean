import Reservations.IsoTodayRoute
import Reservations.IsoTodayCosts
import Reservations.PrimaryLocalScalar
/-!
# §13, the first Hall flow under the joint estimate

Pay each primary at its actual charge. At an isolated owner the old
allowance and old shift cover any increase up to half the resulting
slack in each incident edge price. No change is made on paths.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical TwoFlows
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {raw : J → ℕ} {j : J} {q : D.SinglePair j} {n : ℕ}

def adjusted (Z : D.Family) (q : D.SinglePair j) (n : ℕ) :=
  let p := firstCount q n
  let L := allowance q p
  (representedPath D j → rho q ≤ L) ∧
  (¬representedPath D j → 3*rho q ≤ 2*L ∧
    (768 ≤ L ∨ ZeroData.Limit Z j (L + ((p:ℝ) - primaryCount Z j)/2)))

theorem ordinary_pass (h : singleOK Z q n) (pn : primaryCount Z j ≤ firstCount q n) :
    adjusted Z q n := by
  dsimp only [singleOK] at h
  dsimp only [adjusted]
  refine ⟨h.1,fun off => ⟨(h.2 off).1,?_⟩⟩
  rcases (h.2 off).2 with cap|lim
  · exact .inl cap
  right
  intro k r adj
  linarith only [lim k r adj,pn]

def owners (Z : D.Family) (raw : J → ℕ) :=
  ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    (incident D j ∨ D.Represented (row q)) → adjusted Z q (raw j)

theorem adjusted_bills (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (T : ZeroData Z) (R : (reset Z raw T).routeData.Route)
    (covered : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
      primaryCount Z j ≤ localCount Z raw j)
    (ad : owners Z raw) : bills ((reset Z raw T).fixed R) (reserved Z raw) raw := by
  intro j q hz hp inc p C
  let T' := reset Z raw T
  let L := allowance q p
  have one : number (Z j).code = 100 := by rw [hz,code_single q hp]
  have pn : primaryCount Z j ≤ (p:ℝ) := (covered j q hz hp).trans_eq
    (congrArg Nat.cast (local_single raw q hz))
  have ok := ad j q hz hp inc
  rw [← FixedShares.fixed_cost _ (reserved Z raw)]
  by_cases path : representedPath D j
  · have bound := T'.overhead_bound R reg hh ex (reserved Z raw) one C
      (by norm_num) (ZeroData.ordinary reg hh one)
    rw [T'.path j (ZeroData.represented_one one) path,mul_zero] at bound
    have pos : 0 ≤ price q p C - p := by
      have risk : rho q ≤ allowance q p := ok.1 path
      rw [TwoFlows.residual]
      split <;> linarith only [risk,rho_pos q]
    have eq : reserved Z raw j C = price q p C - p := by
      simp only [reserved,ite_eq_left path,hz]
      exact max_eq_right pos
    rw [eq]
    exact (add_le_add_left bound _).trans (by rw [zero_add]; linarith only [pn])
  have risk : 3*rho q ≤ 2*L := (ok.2 path).1
  let M := L + ((p:ℝ) - primaryCount Z j)/2
  have lo : L ≤ M := by unfold M; linarith only [pn]
  have mn : 0 ≤ M := by linarith only [lo,risk,rho_pos q]
  have lim : ZeroData.Limit Z j M := by
    rcases (ok.2 path).2 with high|h
    · intro k r adj
      have large : 768 ≤ L := high
      linarith only [ZeroData.ordinary reg hh one k r adj,large,lo]
    exact h
  have pay := T'.overhead_bound R reg hh ex (reserved Z raw) one C mn lim
  have cap := mul_le_mul_of_nonneg_left (T'.small j (fun z => z.1 (ZeroData.represented_one one)))
    (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) mn) (T'.factor_bounds j C).1)
  have cost : 16384 * ((T'.fixed R).schedule (reserved Z raw)).overhead j C ≤ M * T'.factor j C := by
    linarith only [pay,cap]
  have base : L * T'.factor j C = price q p C - p := isolated Z raw q T hz risk C
  have fit : primaryCount Z j + M*T'.factor j C ≤ (p:ℝ) + L*T'.factor j C :=
    shifted_room pn (T'.factor_bounds j C).2
  rw [reserved,ite_eq_right path,add_zero]
  exact cost.trans (by linarith only [base,fit])

theorem get_solvent (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (T : ZeroData Z) (loc : T.Local) (hall : T.Test)
    (covered : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
      primaryCount Z j ≤ localCount Z raw j)
    (ad : owners Z raw)
    (path : PathHall.Fits (FixedShares.demand Z) (reserved Z raw)) :
    ∃ M : StateTable Z, Solvency M raw := by
  let T' := reset Z raw T
  obtain ⟨R⟩ := T'.routeData.route (T'.fits hall)
  exact finance (T'.fixed R) (reserved Z raw) (T'.zero_paid R reg hh loc)
    (adjusted_bills reg hh ex T R covered ad) path

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.get_solvent
