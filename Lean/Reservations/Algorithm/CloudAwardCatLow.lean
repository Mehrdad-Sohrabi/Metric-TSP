import CloudAwardCatMean
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Low single marks in the selective comparison -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j : J}

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem cat_gain (g : D.Regular) (R : Readable C) (acc : AcceptFacts C μ) (facts : CatFacts C μ)
    (q : D.SinglePair j) (hlt : D.ht q.i < D.height (D.mark q.k))
    (hk : D.Represented (D.mark q.k)) (hi : D.Represented (D.mark q.i))
    (hr : D.Represented (D.mark q.k + D.value q.i q.b)) (b : Bool) :
    155/1024 ≤ C.gain μ j b := by
  have top := D.height_top g (C.hh.nz q.k)
  have hs := D.cat0_not_doubleP C.hh q top hlt hr
  obtain ⟨r⟩ := Descending.single_of_repr hs hk
  have rep := r.pair.trans (add_comm _ _)
  have height := D.unique_top top (D.repr_top r.c r.b r.earlier rep)
  rw [height] at hlt
  have accepted := acc.accepted q.i q.b
  by_cases exc : ∃ o, D.ht o < D.ht q.i ∧ D.mark r.k = D.mark q.i + D.mark o
  · obtain ⟨o,lo,eq⟩ := exc
    have ht := D.cat0_exc_topP C.hh q r.earlier rep hlt hr lo eq
    have lt := D.lower_top ht (D.mark_lower r.i)
    have h := H.cat_mean g R facts q r (.inr ⟨rfl,rfl⟩) lt b
    rw [H.fresh_pick ht (D.bound q.i) ((Short.mark _ _).mono (by decide)) le_rfl] at h
    linarith only [h,accepted]
  have free : D.IndepAt q.i r.k := ⟨hlt,fun o ho eq => exc ⟨o,ho,eq⟩⟩
  have lower := facts.extra q.b free hi
  have h := H.cat_mean g R facts q r (.inl ⟨rfl,rfl⟩) hlt b
  linarith only [h,lower,accepted]

theorem all_low (g : D.Regular) (R : Readable C) (acc : AcceptFacts C μ) (facts : CatFacts C μ)
    (q : D.SinglePair j) (hl : D.ht q.i ≤ D.height (D.mark q.k)) {e : ℝ}
    (he : D.LowCountP q e) (b : Bool) :
    33/256 + e/(4*16384*(Signed.T:ℝ)) ≤ C.gain μ j b := by
  have gain := H.witness_gain g R q b
  have loss := H.low_loss g R q hl
  have ht := acc.accepted q.k q.c
  have hb := acc.accepted q.i q.b
  rcases he with he | ⟨hu,he⟩ | ⟨lt,hr,he⟩
  · apply count_shiftP (g₀ := 75/512) he (by norm_num [Signed.T])
    linarith only [gain,loss,ht,hb]
  · have high := acc.unrep q.k q.c hu
    apply count_shiftP (g₀ := 87/512) he (by norm_num [Signed.T])
    linarith only [gain,loss,high,hb]
  by_cases hk : D.Represented (D.mark q.k)
  · by_cases hi : D.Represented (D.mark q.i)
    · apply count_shiftP (g₀ := 155/1024) he (by norm_num [Signed.T])
      exact H.cat_gain g R acc facts q lt hk hi hr b
    have high := acc.unrep q.i q.b hi
    apply count_shiftP (g₀ := 39/256) he (by norm_num [Signed.T])
    linarith only [gain,loss,ht,high]
  have high := acc.unrep q.k q.c hk
  apply count_shiftP (g₀ := 87/512) he (by norm_num [Signed.T])
  linarith only [gain,loss,high,hb]

end FairLaw
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.all_low
