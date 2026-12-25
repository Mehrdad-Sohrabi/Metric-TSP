import CloudAwardSinglePair
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Net certificate for a one-sided early exclusion and a residual charge. -/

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

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem anti_xyz (g : D.Regular) (R : Readable C) (q : D.SinglePair j) (b : Bool)
    (W F : Price J A)
    (known : Knows C (D.ht q.i) 700 W)
    (h0 : ∀ z, 0 ≤ W z)
    (hflip : ∀ z, z.s q.i = q.b → W z ≤ W {z with s := Selection.flip q.i z.s})
    (hacc : ∀ z, miss (D.mark q.k) z.x * W z * (1 - F z) ≤
      ind (D.AllowedAt (C.rule z) z.x z.s q.k q.c)) :
    (μ (fun z => miss (D.mark q.k) z.x * W z) +
      μ (fun z => (1 - miss (D.mark q.i) z.x) * (miss (D.mark q.k) z.x * W z)))/4 +
    μ (fun z => (1 - miss (D.mark q.k) z.x) * ind (C.inSpan z (D.value q.i q.b))) -
    μ (fun z => miss (D.mark q.k) z.x * W z * F z *
      (1 - ind (C.inSpan z (D.value q.i q.b))))/2 ≤ C.gain μ j b := by
  have one := H.high_sign R q W known h0 hflip
  have two := H.high_split g R q b
  have point (z : Outcome J A) :
      miss (D.mark q.k) z.x * W z -
      miss (D.mark q.k) z.x * W z * ind (C.inSpan z (D.value q.i q.b)) -
      miss (D.mark q.k) z.x * W z * F z * (1 - ind (C.inSpan z (D.value q.i q.b))) ≤
      ind (D.AllowedAt (C.rule z) z.x z.s q.k q.c) * (1 - ind (C.inSpan z (D.value q.i q.b))) := by
    linarith only [mul_le_mul_of_nonneg_right (hacc z)
      (sub_nonneg.mpr (ind_le_one (C.inSpan z (D.value q.i q.b))))]
  have three := H.mono point
  rw [H.sub,H.sub] at three
  simp only [sub_mul,one_mul,H.sub] at two ⊢
  linarith only [one,two,three]


end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.anti_xyz
