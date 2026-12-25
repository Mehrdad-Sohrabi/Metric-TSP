import CloudSecondMean
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Separating the last pivot of a mark from earlier span events -/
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

theorem fresh_draw (ht : D.Top m a) (hm : m < D.n) (ha : Short D 64 a)
    {f : Price J A} (hf : Knows C (m+1) n f) (hn : n ≤ 1000)
    (inv : ∀ z, f {z with x := z.x + D.test m} = f z) :
    μ (fun z => miss a z.x * f z) = μ f / 2 := by
  have h := H.mask_flip hm ((Knows.miss' C ha (by decide)).mul hf)
    (by unfold lengthLimit; omega)
  have e (z : Outcome J A) :
      miss a (z.x + D.test m) * f {z with x := z.x + D.test m} =
      f z - miss a z.x * f z := by
    rw [inv]
    rcases binary (z.x a) with h|h <;>
      simp [miss,ind,LinearMap.add_apply,ht.2,h,double_zero]
  change μ (fun z => miss a z.x * f z) =
    μ (fun z => miss a (z.x + D.test m) * f {z with x := z.x + D.test m}) at h
  simp only [e,H.sub] at h
  linarith only [h]

theorem fresh_mark (g : D.Regular) (j : J) : μ (fun z => miss (D.mark j) z.x) = 1/2 := by
  obtain ⟨t,ht⟩ := g.complete _ (C.hh.nz j)
  have h := H.fresh_draw ht ((D.lower_top ht (D.mark_lower j)).trans (D.bound j))
    ((Short.mark D j).mono (by decide)) (Knows.const C _ 1) (by decide) (fun _ => rfl)
  simpa only [mul_one,H.unit] using h

theorem fresh_span (ht : D.Top m a) (hm : m < D.n) (ha : Short D 64 a)
    (hv : Short D 64 v) (hl : D.Below (m+1) v) :
    μ (fun z => miss a z.x * ind (C.inSpan z v)) = μ (fun z => ind (C.inSpan z v)) / 2 := by
  refine H.fresh_draw ht hm ha (Knows.pin C hv (by decide) hl) (by decide) (fun z => ?_)
  exact congrArg ind (propext (Pulse.before D (.mask m) true z (k:=m+1) le_rfl hl hm C))

theorem fresh_pick (ht : D.Top m a) (hm : m < D.n) (ha : Short D 64 a)
    (hk : D.ht k ≤ m) (b : Bool) :
    μ (fun z => miss a z.x * ind (C.inSpan z (D.value k b))) = C.picked μ k b / 2 :=
  H.fresh_span ht hm ha ((Short.value D k b).mono (by decide))
    (fun i hi => (D.top k b).1 _ (by omega))

theorem collapse_eq (ht : D.Top m (D.mark j)) :
    C.collapse μ j = μ (fun z => ind (C.inSpan z (D.mark j))) := by
  have h := (D.lower_top ht (D.mark_lower j)).trans (D.bound j)
  rw [Source.collapse,H.fresh_span ht h ((Short.mark D j).mono (by decide))
      ((Short.mark D j).mono (by decide)) ht.1]
  ring

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.collapse_eq
