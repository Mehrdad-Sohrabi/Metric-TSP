import Reservations.PaperLowAnomalyC

/-!
# Complete type-one lower C comparison for unpaired records

The case split uses only the actual donor layouts and the single
geometric implication supplied by the child law. In particular no
additional reimbursement is required for any active triple.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 2000000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {Z : D.Family}

theorem low_free_C (reg : D.Regular) (hh : D.Distinct) (w : OwnerPlan Z)
    (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (noPair : NoPairedTriple D) (q : D.SinglePair j)
    (hpc : ¬D.pairedChild j) {raw : J → ℕ}
    (hz : Z j = .single q) (hn : w.numbers = tableNumbers Z reg hh raw)
    (rep : D.Represented (row q)) (lt : D.ht q.i < D.height (D.mark q.k))
    (off : ¬paired q) (one : number (Z q.i).code = 100)
    (b C : Bool) : cSide w q b C := by
  have yes := small_repr Z one
  obtain ⟨S⟩ := low_panel reg hh q lt off rep
  have hα := (targets_eq reg hh q hz hn).1
  simp only [sourceTarget,rep,not_true_eq_false,lt,off,yes,↓reduceIte] at hα
  by_cases upper : D.Represented (D.mark q.k)
  case neg =>
    apply S.plain_C reg hh w hw hfr upper hpc one _ b C
    rw [hα]
    split_ifs <;> norm_num [targets]
  obtain ⟨p,hp,pk,pc,code⟩ := S.selected hh Z noPair upper
  have tw : ¬twice D (row q) := by
    intro h
    obtain ⟨P⟩ := h.pair
    exact P.low_no hh (P.lk reg hh lt) off upper
  simp only [tw,upper,↓reduceIte] at hα
  have bound : (w.numbers j).α ≤ 112 := by
    rw [hα]
    split_ifs <;> norm_num [targets]
  by_cases ex : S.exceptional
  · exact S.special_C reg hh w ex hpc one hp pk code (by linarith) b C
  by_cases bad : S.anomaly p
  · obtain ⟨v,_,nv⟩ := single_code (q:=q) Z one
    have revised : lowAnomaly q :=
      ⟨⟨v.single,nv⟩,p,S.k,S.t,S.d,S.e,pk,S.tk,S.pair,bad⟩
    exact S.anomaly_C reg hh w hpc one ex hp pk pc code bad
      (by rw [hα];norm_num [revised,targets]) b C
  exact S.both_C reg hh w ex hpc one hp pk pc code bad bound b C

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.low_free_C
