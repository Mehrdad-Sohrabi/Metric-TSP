import CloudCoverFairAmounts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Exact rational evaluation of a candidate mask on the input book.
Each ordinary row contributes its coalesced weight once. Each owner
contributes its mark weight when its two slot evaluations differ. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 8200

def maskScore (p : Book) (v : Bits) : ℚ :=
  (p.2.1.1.map (fun r => if eval p.1.1 v r.2.1 then r.2.2 else 0)).sum +
    (p.2.1.2.map (fun o => if markedOn p.1.1 v o then o.1.2 else 0)).sum

noncomputable section
open scoped Classical

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {u : I → ℝ} {r t w : J → ℝ}
    {row : I → Row} {own : J → Owner}

namespace Reads
variable (h : Reads p D e B edge (D.ordinary u r t) w row own)
include h

theorem maskScore_eq (v : Bits) :
    ((maskScore p v : ℚ) : ℝ) = D.val u r t w (mask D v) := by
  have rows :
      (((p.2.1.1.map (fun r => if eval p.1.1 v r.2.1 then r.2.2 else 0)).sum : ℚ) : ℝ) =
        ∑ i, D.ordinary u r t i * bit (mask D v (D.raw i)) := by
    rw [(h.rows.map (fun r => if eval p.1.1 v r.2.1 then r.2.2 else 0)).sum_eq,
      Finset.sum_map_toList]
    push_cast
    refine sum_congr rfl (fun i _ => ?_)
    rw [h.form,h.width,eval_query D (m:=m)]
    cases eval (D.n+m) v (query D i) <;> simp [bit,h.weight]
  have owners :
      (((p.2.1.2.map (fun o => if markedOn p.1.1 v o then o.1.2 else 0)).sum : ℚ) : ℝ) =
        ∑ j, w j * bit (mask D v (D.mark j)) := by
    rw [(h.owners.map (fun o => if markedOn p.1.1 v o then o.1.2 else 0)).sum_eq,
      Finset.sum_map_toList]
    push_cast
    refine sum_congr rfl (fun j _ => ?_)
    rcases binary (mask D v (D.mark j)) with hz|hz
    · simp [bit,hz,(h.mark_active v j).mpr hz]
    have on : markedOn p.1.1 v (own j) = true := by
      apply Bool.eq_true_of_not_eq_false
      rw [h.mark_active,hz]
      exact one_ne_zero
    simp [bit,hz,on,h.mark]
  rw [maskScore,Rat.cast_add,rows,owners,System.val,evaluation]
  simp only [System.ordinary,add_mul,sum_add_distrib,collect_sum,value,slot,ite_true,
    Bool.false_eq_true,ite_false]
  ring

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.maskScore_eq
