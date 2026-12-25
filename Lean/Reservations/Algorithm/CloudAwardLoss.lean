import CloudAwardWitness
import CloudSecondEarly
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Loss of a represented mark and the conditional exclusion of its lower slot -/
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

theorem readable_of_regular (C : Source D) (g : D.Regular) : Readable C :=
  ⟨fun j _ ht hs => Knows.pin_early C g j ht hs⟩

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem product_cap (R : Readable C) (hi : D.ht i < D.ht k) (b d : Bool) :
    2 * μ (fun z => ind (C.inSpan z (D.value k d)) * ind (C.inSpan z (D.value i b))) ≤
    μ (fun z => miss (D.mark k) z.x * ind (C.inSpan z (D.value i b))) := by
  have low : D.Below (D.ht k) (D.value i b) := fun u hu => (D.top i b).1 _ (by omega)
  have hl := Knows.pin C (Short.value D i b) (by decide) low
  rw [H.pair_coin ((R.slot k d).mul hl) (by decide)]
  apply H.mono
  intro z
  change ind (C.inSpan z (D.value k d)) * ind (C.inSpan z (D.value i b)) +
    ind (D.FallsR (C.rule z) z.x (Selection.flip k z.s) (D.value k d)) *
      ind (D.FallsR (C.rule z) z.x (Selection.flip k z.s) (D.value i b)) ≤ _
  rw [D.flip_lowerR _ _ _ _ low]
  change _ + _ * ind (C.inSpan z (D.value i b)) ≤ _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (D.pair_capR _ _ _ k (D.top k d)) (ind_nonneg _)

theorem single_cap (R : Readable C) (q : D.SinglePair j) :
    2 * C.collapse μ j ≤
    μ (fun z => miss (D.mark q.k) z.x * ind (C.inSpan z (D.value q.i q.b))) := by
  rw [H.single_collapse q]
  exact H.product_cap R q.earlier _ _

theorem single_blocked (g : D.Regular) (R : Readable C) (acc : AcceptFacts C μ)
    (q : D.SinglePair j) :
    2*C.collapse μ j + 3/64 ≤ C.picked μ q.i q.b := by
  have he := acc.blocked q.i q.b q.k (fun h => q.earlier.ne (congrArg D.ht h.symm))
  simp only [sub_mul,one_mul,H.sub] at he
  unfold Source.picked
  linarith only [H.single_cap R q,he]

theorem low_loss (g : D.Regular) (R : Readable C) (q : D.SinglePair j)
    (hl : D.ht q.i ≤ D.height (D.mark q.k)) :
    4*C.collapse μ j ≤ C.picked μ q.i q.b := by
  have ht := D.height_top g (C.hh.nz q.k)
  have hm := (D.lower_top ht (D.mark_lower q.k)).trans (D.bound q.k)
  have h := H.single_cap R q
  rw [H.fresh_pick ht hm ((Short.mark _ _).mono (by decide)) hl] at h
  linarith only [h]

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.low_loss
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.single_blocked
