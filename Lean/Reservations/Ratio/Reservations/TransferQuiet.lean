import Reservations.TransferReductions
import Reservations.TransferState

/-!
# A singleton outside the full regime

The positive singleton test costs 1/8. Jointly with the full regime
it costs at least 1/32 by homogeneous halving on five rows, including
the owner's mark, and one independent designation. Thus its cost in
the remaining regimes is at most 3/32, uniformly in either state.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j i k M : J} {b : Bool}

def quiet (D : System I J A) (j i : J) (b : Bool) : Draw J A := fun x s =>
  ind (¬full D j x ∧ D.PositiveC x s i b)

theorem quiet_mass (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (low : D.ht i < D.ht j)
    (b d C : Bool) :
    D.stageMean j d C false (quiet D j i b) ≤ 3/32 := by
  let U := D.mark j + D.value M true
  let v : Fin 5 → A := ![D.mark j,D.value i b,D.mark i,U,D.mark M]
  have bound : ∀ r, D.Below D.n (v r) := by
    intro r
    fin_cases r
    · exact D.mark_below _
    · exact D.value_below _ _
    · exact D.mark_below _
    · exact D.below_add (D.mark_below _) (D.value_below _ _)
    exact D.mark_below _
  let g : Draw J A := fun x _ => ∏ r, miss (v r) x
  let pay : Draw J A := fun x s => ind (full D j x ∧ D.PositiveC x s i b)
  have cap : 1/32 ≤ D.chargeMean j pay := by
    have eq : (fun x s => miss (D.mark j) x * pay x s) =
        fun x s => ind (s i = b) * g x s := by
      funext x s
      simp only [g,pay,full_equiv top,PositiveC,Fin.prod_univ_succ,v,U,
        Finset.univ_eq_empty,prod_empty,Matrix.cons_val_zero,Matrix.cons_val_succ,miss,ind_and]
      by_cases act : x (D.mark j) = 0
      · rw [show ind (x (D.mark j) = 0) = 1 from ind_oneP act]
        ring
      rw [show ind (x (D.mark j) = 0) = 0 from ind_zeroP act]
      ring
    have mass := intersection D reg univ v bound
    norm_num at mass
    rw [chargeMean,eq,coin_half D i b (f:=g) (fun _ _ => rfl)]
    unfold g
    rw [D.mean_ignore]
    linarith only [mass]
  have test : D.Readable (D.ht j) (quiet D j i b) :=
    (((full_at reg hh (top_le reg hh j)).comp Not).comp₂ (readable_positive low b) And).comp ind
  have eq (x : Mask A) (s : J → Bool) : quiet D j i b x s + pay x s = D.singleCharge i b x s := by
    by_cases f : full D j x <;>
      simp only [quiet,pay,f,not_true_eq_false,not_false_eq_true,true_and,false_and,
        PositiveC,ind_and,singleCharge,miss,show ind True = 1 from ind_oneP trivial,show ind False = 0 from ind_zeroP id] <;> ring
  rw [stage_charge (early_of_readable test)]
  have h := congrArg (D.chargeMean j) (funext fun x => funext fun s => eq x s)
  rw [D.charge_add,D.single_mean hh reg low] at h
  linarith only [h,cap]
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.quiet_mass
