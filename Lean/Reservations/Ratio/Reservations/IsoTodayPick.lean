import Reservations.IsoTodayHigh
import Reservations.PrimaryLocalComplete
/-!
# §13, common primary records for the two flows and source bounds
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity Classical LocalBits
set_option maxHeartbeats 2400000
set_option maxRecDepth 12500
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {Z : D.Family} (reg : D.Regular) (hh : D.Distinct)
    (rest : D.ChildRestriction)

include reg hh rest
theorem select_paid (q : D.SinglePair j) (hz : Z j = .single q) :
    ∃ n, Pick Z q n ∧ paid Z q n := by
  by_cases high : twice D (row q) ∧ D.height (D.mark q.k) = D.ht q.i
  · obtain ⟨n,h,p⟩ := paid_high reg hh rest hz high.1 high.2
    refine ⟨n,⟨h.count,fun _ _ => h,fun _ lt => (lt.ne high.2.symm).elim,
      fun r => (r.elim (fun no => no high.1) (fun h => h.2.ne high.2.symm)).elim⟩,p⟩
  obtain ⟨n,h⟩ := pick_exists reg hh rest q hz
  exact ⟨n,h,fun _ tw top _ => (high ⟨tw,top⟩).elim⟩

theorem select_all (Z : D.Family) :
    ∃ raw : J → ℕ, PrimaryRecords Z raw ∧
      (∀ j (q : D.SinglePair j), Z j = .single q → Pick Z q (raw j)) ∧
      ∀ j (q : D.SinglePair j), Z j = .single q → paid Z q (raw j) := by
  have h (j : J) : ∃ n, ∀ q : D.SinglePair j, Z j = .single q → Pick Z q n ∧ paid Z q n := by
    by_cases ex : ∃ q, Z j = .single q
    · obtain ⟨q,hz⟩ := ex
      obtain ⟨n,p⟩ := select_paid reg hh rest q hz
      refine ⟨n,fun q' he => ?_⟩
      obtain rfl := Profile.single.inj (hz.symm.trans he)
      exact p
    exact ⟨0,fun q hq => (ex ⟨q,hq⟩).elim⟩
  choose raw sel using h
  refine ⟨raw,primary_records reg hh raw ?_ ?_ ?_ ?_,
    fun j q hz => (sel j q hz).1,fun j q hz => (sel j q hz).2⟩
  · exact fun j q h _ _ => (sel j q h).1.count
  · exact fun j q h _ tw e _ => ((sel j q h).1.high tw e).exceptional
  · exact fun j q h _ tw e _ _ => ((sel j q h).1.high tw e).short
  exact fun j q h _ tw lt no _ => ((sel j q h).1.low tw lt no).special

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.select_all
