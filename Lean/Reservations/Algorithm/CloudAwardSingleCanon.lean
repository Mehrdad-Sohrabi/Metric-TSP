import CloudAwardSingleKnown
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k : J} {b d : Bool}
    {a v : A} {m n : ℕ}


def dueOpp (C : Source D) (q : D.SinglePair j) : Price J A :=
  fun z => D.hgC (C.δ.tests C.hh z.ω) z.x z.s q.k q.i q.c

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem high_canon (g : D.Regular) (R : Readable C) (q : D.SinglePair j)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : (C.δ.scan C.hh).EarlyTests q) (b : Bool) :
    (μ (fun z => miss (D.mark q.k) z.x * prePass C q z) +
      μ (fun z => (1 - miss (D.mark q.i) z.x) * (miss (D.mark q.k) z.x * prePass C q z)))/4 +
    μ (fun z => (1 - miss (D.mark q.k) z.x) * ind (C.inSpan z (D.value q.i q.b))) -
    μ (fun z => miss (D.mark q.k) z.x * prePass C q z * dueOpp C q z *
      (1 - ind (C.inSpan z (D.value q.i q.b))))/2 ≤ C.gain μ j b := by
  have ht := D.height_top g (C.hh.nz q.k)
  have below : D.Below (D.ht q.i) (D.mark q.k) := fun l hk => ht.1 l (by omega)
  refine H.anti_xyz g R q b (prePass C q) (dueOpp C q) (Knows.prePass' _ _) (fun _ => ind_nonneg _)
    (fun z _ => (D.hgD_flip _ _ _ _ _ _).symm.le) ?_
  intro z
  exact D.hg_acc (C.δ.tests C.hh z.ω) z.x z.s q.c q.earlier.le below (early.excl z.ω) (early.wit z.ω)

theorem high_paid (R : Readable C) (q : D.SinglePair j) :
    2*C.picked μ q.k q.c ≤ μ (fun z => miss (D.mark q.k) z.x * prePass C q z) := by
  rw [H.pick_pair R]
  exact H.mono fun z => D.hg_acc_le (C.δ.tests C.hh z.ω) z.x z.s q.c q.earlier.le

theorem high_conditional (R : Readable C) (q : D.SinglePair j) :
    2*μ (fun z => (1 - miss (D.mark q.i) z.x) * ind (C.inSpan z (D.value q.k q.c))) ≤
    μ (fun z => (1 - miss (D.mark q.i) z.x) * (miss (D.mark q.k) z.x * prePass C q z)) := by
  have kn := (Knows.miss' C (k:=D.ht q.k) (Short.mark D q.i) (by decide)).map (fun t => 1-t)
  rw [H.pair_coin (kn.mul (R.slot q.k q.c)) (by decide)]
  refine H.mono fun z => ?_
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (miss_bounds _ _).2)
  exact (D.slot_pairedR (C.rule z) z.x z.s q.k q.c).le.trans
    (D.hg_acc_le (C.δ.tests C.hh z.ω) z.x z.s q.c q.earlier.le)

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.high_canon
