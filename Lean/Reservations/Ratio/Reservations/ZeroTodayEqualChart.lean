import Reservations.ZeroTodayEndpoint
import Reservations.ZeroTodayEqualOff

/-!
# §13. Completion of the equal-height rows

For ordinary L all but one represented coefficient are at most 9/4.
The possible double costs at most three. In special L all the represented
coefficients are at most 9/4 and the represented load saves at least 9/8.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M : J}

theorem L_band (high : 1/4 < tripleRate D j)
    (low : tripleRate D j ≤ 5/16) (no : ¬complementary D j) : band D j = .L := by
  unfold band
  split_ifs <;> first | rfl | linarith

theorem equal_chart (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (top : D.Top (D.ht M) (D.mark j)) (z : zeroOwner D j)
    (high : 1/4 < tripleRate D j) (no : ¬complementary D j)
    (same : D.height (remRow D j M false) = D.height (remRow D j M true))
    (Z : D.Family) (η : J → ℝ)
    (limit : ∀ k r,cost Z j k r ≤ 3)
    (uniq : ∀ k w, adj D j k → adj D j w → twoSides D M k → twoSides D M w → k = w)
    (sp : (seed Z).specialNode j → ∀ k,adj D j k → ¬twoSides D M k)
    (big : (seed Z).specialNode j → 1 < (seed Z).burden {j}) :
    8 * tripleRate D j + (chart Z η).scale j * (chart Z η).room j +
      (chart Z η).margin j ≤ 8 := by
  have rate := equal_rate (p:=false) reg hh top no same high
  have band' := L_band high rate no
  have off (k : J) (r : J × Bool) (edge : boundary D k j r) (one : ¬twoSides D M k) :
      cost Z j k r ≤ 9/4 := by
    obtain ⟨i,b⟩ := r
    by_contra! p
    obtain ⟨q,u,a,ne,side,obs⟩ := one_side_price reg hh ex top edge one p
    have eq : D.height (remRow D j M q) = D.height (remRow D j M (!q)) := by
      cases q
      · exact same
      exact same.symm
    exact equal_off reg hh top no high eq ne side obs
  have cap : (chart Z η).room j = 2 := by
    rw [chart_c _ _ z,band']
    simp [Band.cap]
  by_cases special : (seed Z).specialNode j
  · have d : (chart Z η).scale j = 3 := by simp [chart_d,band',Band.scale,special]
    have cut := price_saving hh (chart Z η) z (a:=9/4) (by rw [d];norm_num)
      (fun k r h => off k r h (sp special _ (adj_symm ⟨r,h.2.2⟩)))
    have eq : (chart Z η).burden {j} = (seed Z).burden {j} := by
      unfold chart
      exact configure_burden _ _ _ _ _ _ _ (by simp [z])
    rw [d,eq] at cut
    rw [d,cap]
    linarith only [cut,rate,load_round hh Z z (big special)]
  have d : (chart Z η).scale j = 5/2 := by simp [chart_d,band',Band.scale,special]
  have cut := margin_exception hh (chart Z η) (twoSides D M) (a:=1/2) (by norm_num) uniq
    (fun k r h one => (off k r h one).trans (by rw [d];norm_num))
    (fun k r _ _ => (limit k r).trans (by rw [d];norm_num))
  rw [d,cap]
  linarith only [rate,cut]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.equal_chart
