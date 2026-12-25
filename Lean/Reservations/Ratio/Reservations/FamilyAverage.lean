import Reservations.SlotLedger

/-!
# The mean of simultaneous history lookups

The three independent sampling laws already proved for each profile
are combined here. The common pad can be averaged before processing
any cut because the slot inequalities are linear.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 850000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}

def Profile.quoteAt (p : D.Profile j) (F : D.Family) (g : Data → Bill)
    (x : Mask A) (s : J → Bool) :=
  padding (fun a => historyQuote p.code g (p.read x s) (p.first F x s a) (p.next F x s a))/4

theorem Profile.empty_quote (p : D.Profile j) (F : D.Family) (g : Data → Bill)
    (x : Mask A) (s : J → Bool) (lo : number p.code < 330) :
    p.quoteAt F g x s = quote p.code g (p.read x s) := by
  have he : (p.item x s).history = [] := by
    have ok := p.valid x s
    rw [validCell,Bool.and_eq_true] at ok
    have h := ok.2
    split at h
    · rw [Bool.and_eq_true] at h
      exact List.isEmpty_iff.mp h.2
    · simp only [validActive,Bool.and_eq_true] at h
      have he := h.1.1.1.1.1.2
      rw [ite_eq_right lo.not_ge] at he
      exact List.isEmpty_iff.mp he
  have same (a b : Fin 3) : historyQuote p.code g (p.read x s) a b =
      historyQuote p.code g (p.read x s) 0 0 := by
    unfold item retrieve at he
    simp only [historyQuote,entryFee,amount,extra,he]
    simp
  rw [← padded_quote]
  simp only [quoteAt,padding2,padding,same]
  ring

variable [Fintype J]

theorem Profile.family_base (p : D.Profile j) (F : D.Family) (reg : D.Regular)
    (hh : D.Distinct) :
    BaseComparison p.code (fun g => D.mean (p.quoteAt F g)) := by
  by_cases hlo : number p.code < 330
  · have he (g : Data → Bill) : p.quoteAt F g = fun x s => quote p.code g (p.read x s) :=
      funext fun x => funext fun s => p.empty_quote F g x s hlo
    simp only [he]
    exact p.base reg hh
  cases p with
  | empty _ => simp [code,number] at hlo
  | single h =>
    simp only [code] at hlo
    split at hlo <;> contradiction
  | double h =>
    have eq : D.kind h.i = 3 := by
      have hi := h.bounds.2.1
      rw [← h.index]
      omega
    have hd : D.Double h.i := by
      by_contra ne
      simp only [kind,ne,ite_false] at eq
      split_ifs at eq <;> contradiction
    cases hq : F h.i with
    | empty no => exact (no (D.double_repr _ hd)).elim
    | single q => exact (q.single hd).elim
    | double q =>
      cases hr : F q.i with
      | empty no =>
        have same (g : Data → Bill) :
            (double h).quoteAt F g = fun x s =>
            padding (historyQuote (double h).code g ((double h).read x s) (h.symbol q x s))/4 := by
          funext x s
          simp only [quoteAt,first,next,hq,hr,Doubled.initialSymbol]
        simp only [same]
        exact h.base_one q reg hh
      | single r =>
        have same (g : Data → Bill) :
            (double h).quoteAt F g = fun x s =>
            padding (historyQuote (double h).code g ((double h).read x s) (h.symbol q x s))/4 := by
          funext x s
          simp only [quoteAt,first,next,hq,hr,Doubled.initialSymbol]
        simp only [same]
        exact h.base_one q reg hh
      | double r =>
        have same (g : Data → Bill) :
            (double h).quoteAt F g = fun x s =>
            historyQuote (double h).code g ((double h).read x s)
              (h.symbol q x s) (q.symbol r x s) := by
          funext x s
          simp only [quoteAt,first,next,hq,hr,Doubled.initialSymbol,padding]
          ring
        simp only [same]
        exact h.base_two q r reg hh

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Profile.family_base
