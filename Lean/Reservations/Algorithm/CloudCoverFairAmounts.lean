import CloudCoverFairProgram
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The signed objective fed to the join agrees entry by entry with
the orientation and mask of the sampled comparison. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open scoped Classical
set_option maxHeartbeats 1650000
set_option maxRecDepth 8700

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

namespace Reads
variable (h : Reads p D e B edge w r row own)
include h


theorem designated_row (v : Bits) (j : J) (b : Bool) :
    designated b v (own j) =
      (row (if b then D.pos (orientation D.n e v) j else D.neg (orientation D.n e v) j)).1 := by
  cases b <;> cases he : orientation D.n e v j <;>
    simp only [designated,h.left,h.right,h.coin,show v.contains (D.n+(e j).val) = _ from he,
      System.pos,System.neg,System.slot,he] <;> rfl

theorem mark_active (v : Bits) (j : J) :
    markedOn p.1.1 v (own j) = false ↔ mask D v (D.mark j) = 0 := by
  rw [markedOn,h.left,h.right,h.width,h.form,h.form,System.mark,marked,map_add,
    eval_query D (m:=m),eval_query D (m:=m)]
  cases eval (D.n+m) v (query D (D.p j)) <;> cases eval (D.n+m) v (query D (D.v j)) <;>
    simp [Parity.double_zero]

theorem signed_piece (v : Bits) (i : I) (j : J) (b : Bool) :
    (addition b p.1.1 v (row i) (own j):ℝ) =
      if (if b then D.pos (orientation D.n e v) j else D.neg (orientation D.n e v) j) = i
      then maskedWeight D.mark (mask D v) r j else 0 := by
  simp only [addition,h.designated_row,beq_iff_eq,h.unique.eq_iff,maskedWeight]
  simp only [← h.mark_active]
  cases markedOn p.1.1 v (own j) <;> split_ifs <;> simp_all only [h.mark,
    Rat.cast_zero,Bool.false_eq_true,not_false_eq_true,ne_eq]

theorem signed_sum (v : Bits) (i : I) (b : Bool) :
    ((p.2.1.2.map (addition b p.1.1 v (row i))).sum:ℝ) =
      collect (if b then D.pos (orientation D.n e v) else D.neg (orientation D.n e v))
        (maskedWeight D.mark (mask D v) r) i := by
  rw [(h.owners.map (addition b p.1.1 v (row i))).sum_eq,Finset.sum_map_toList]
  push_cast
  unfold collect
  exact sum_congr rfl fun j _ => by cases b <;> exact h.signed_piece v i j _

theorem amount_eq (v : Bits) (i : I) :
    (amount p v (row i):ℝ) = maskedWeight D.raw (mask D v) w i +
      collect (D.pos (orientation D.n e v)) (maskedWeight D.mark (mask D v) r) i -
      collect (D.neg (orientation D.n e v)) (maskedWeight D.mark (mask D v) r) i := by
  rw [amount,Rat.cast_sub,Rat.cast_add,h.signed_sum,h.signed_sum,h.form,h.width,
    maskedWeight,eval_query D (m:=m)]
  cases eval (D.n+m) v (query D i) <;> simp [h.weight]

end Reads
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.amount_eq
