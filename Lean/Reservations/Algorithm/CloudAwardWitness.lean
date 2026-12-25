import CloudAwardBase
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Witness gain and collapse for a mark represented by slots -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2000000
set_option maxRecDepth 10500
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k : J} {b d : Bool}
    {a v : A} {m n : ℕ}

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem witness_gain (g : D.Regular) (R : Readable C) (q : D.SinglePair j) (b : Bool) :
    C.picked μ q.k q.c + C.picked μ q.i q.b - 3*C.collapse μ j ≤ C.gain μ j b := by
  have eq := q.pair.trans (add_comm _ _)
  have ht := D.repr_top q.c q.b q.earlier eq
  have hj := D.lower_top ht (D.mark_lower j)
  have S := C.δ.scan_shapes C.hh g.complete
  have p (z : Outcome J A) :
      ind (D.AllowedAt (C.rule z) z.x z.s j b) ≤
        miss (D.mark j) z.x - miss (D.mark j) z.x * ind (C.inSpan z (D.value q.k q.c))
        - miss (D.mark j) z.x * ind (C.inSpan z (D.value q.i q.b))
        + miss (D.mark j) z.x * ind (C.inSpan z (D.mark j)) := by
    rw [← D.slot_pairedR]
    exact D.witness_pairRE _ b z.x z.s hj q.earlier eq (S.upper j q z.ω) (S.lower j q z.ω)
  have r := H.mono p
  have hs := (Short.mark D j).mono (show 2 ≤ 64 by decide)
  rw [← H.pick_pair R,H.add,H.sub,H.sub,H.fresh_mark g,H.fresh_pick ht (D.bound q.k) hs
    (le_refl _),H.fresh_pick ht (D.bound q.k) hs q.earlier.le] at r
  unfold Source.gain Source.collapse
  linarith only [r]

theorem single_collapse (q : D.SinglePair j) :
    C.collapse μ j =
      μ (fun z => ind (C.inSpan z (D.value q.k q.c)) * ind (C.inSpan z (D.value q.i q.b))) := by
  have eq := q.pair.trans (add_comm _ _)
  have ht := D.repr_top q.c q.b q.earlier eq
  rw [H.collapse_eq ht]
  apply congrArg μ
  funext z
  have P := (C.δ.scan C.hh).descent z.ω
  have hr : D.value q.k q.c + D.value q.i q.b ∈ P.H := eq ▸ P.marks j
  rw [eq,← ind_and]
  exact congrArg ind (propext (D.productM z.x z.s P.toDescentM _ P.hopp q.c q.b q.earlier hr))

theorem double_zero_loss (h : D.Doubled j) : C.collapse μ j = 0 := by
  rw [H.collapse_eq (D.repr_top h.d h.b h.lt h.left),← H.unit 0]
  apply congrArg μ
  funext z
  have P := (C.δ.scan C.hh).descent z.ω
  have hr : D.value h.i h.d + D.value h.k h.b ∈ P.H := h.left ▸ P.marks j
  rw [h.left]
  exact ind_zeroP (D.double_survivesM z.x z.s P.toDescentM _ P.hopp h.d h.b h.c
    h.lt h.lt' hr (h.left.symm.trans h.right))

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.witness_gain
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.single_collapse
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.double_zero_loss
