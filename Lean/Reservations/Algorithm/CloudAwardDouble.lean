import CloudAwardDoubleCore
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Both designations of a double achieve the table gain 60/256 -/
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
variable (H : FairLaw C μ) (g : D.Regular) (R : Readable C)
include H g R

theorem double_union (h : D.Doubled j) (ds : Bool)
    (hk : D.ht k ≤ D.ht h.i) (hi : D.ht i ≤ D.ht h.i)
    (hw : ∀ ω, D.value k b ∈ (C.δ.tests C.hh ω).wit j ds ∧
      D.value i d ∈ (C.δ.tests C.hh ω).wit j ds)
    (Z : Outcome J A → Prop)
    (hz : ∀ z, Z z → D.ExclAt (C.rule z) z.x z.s j ds)
    (hx : ∀ z, Z z → ¬C.inSpan z (D.value k b))
    (hy : ∀ z, Z z → ¬C.inSpan z (D.value i d)) :
    C.picked μ k b + C.picked μ i d -
      μ (fun z => ind (C.inSpan z (D.value k b)) * ind (C.inSpan z (D.value i d))) +
      2 * μ (fun z => miss (D.mark j) z.x * ind (Z z)) ≤ C.gain μ j ds := by
  have pt (z : Outcome J A) :
      miss (D.mark j) z.x * (ind (C.inSpan z (D.value k b)) +
        ind (C.inSpan z (D.value i d)) -
        ind (C.inSpan z (D.value k b)) * ind (C.inSpan z (D.value i d)) +
        ind (Z z)) ≤ miss (D.mark j) z.x * ind (D.ExclAt (C.rule z) z.x z.s j ds) := by
    apply mul_le_mul_of_nonneg_left _ (miss_bounds _ _).1
    exact triple_union_bound _ _ _ _
      (D.excl_of_witP _ z.x z.s (hk.trans_lt h.top) (hw z.ω).1)
      (D.excl_of_witP _ z.x z.s (hi.trans_lt h.top) (hw z.ω).2)
      (hz z) (hx z) (hy z)
  have r := H.mono pt
  have ht := D.repr_top h.d h.b h.lt h.left
  have hs := (Short.mark D j).mono (show 2 ≤ 64 by decide)
  simp only [mul_add,mul_sub,H.add,H.sub,H.fresh_pick ht (D.bound _) hs hk,
    H.fresh_pick ht (D.bound _) hs hi,H.two_draws ht (D.bound _) hs hk hi] at r
  rw [H.double_exclusion g R h]
  linarith only [r]

theorem double_gain (acc : AcceptFacts C μ) (h : D.Doubled j) (ds : Bool) :
    60/256 ≤ C.gain μ j ds := by
  obtain ⟨u,v,b,d,hu,hv,hw,case⟩ := C.δ.witness_pattern C.hh h ds
  rcases case with sep|⟨lt,t,c,ht,hx,hy,hz⟩
  · have q := H.double_union g R h ds hu hv hw (fun _ => False)
      (fun _ e => e.elim) (fun _ e => e.elim) (fun _ e => e.elim)
    have zero (z : Outcome J A) :
        ind (C.inSpan z (D.value u b)) * ind (C.inSpan z (D.value v d)) = 0 := by
      rw [← ind_and]
      exact ind_zeroP (sep z.ω z.x z.s)
    simp only [zero,ind_zeroP (not_false),mul_zero,H.unit] at q
    linarith only [q,acc.accepted u b,acc.accepted v d]
  have q := H.double_union g R h ds hu hv hw
    (fun z => TrialWords.includeExtra z.ω j ds ∧ C.inSpan z (D.value t c))
    (fun z zt => D.excl_of_witP _ z.x z.s (ht.trans_lt h.top) (hz z.ω zt.1) zt.2)
    (fun z zt eu => hx z.ω z.x z.s ⟨zt.2,eu⟩) (fun z zt ev => hy z.ω z.x z.s ⟨zt.2,ev⟩)
  have top := D.repr_top h.d h.b h.lt h.left
  rw [H.bonus_draw (ht.trans_lt h.top),H.fresh_pick top (D.bound h.i)
    ((Short.mark D j).mono (by decide)) ht] at q
  have block := acc.blocked v d u (fun he => lt.ne (congrArg D.ht he.symm))
  simp only [sub_mul,one_mul,H.sub] at block
  have a₁ := acc.accepted u b
  have a₂ := acc.accepted v d
  have a₃ := acc.accepted t c
  unfold Source.picked at q a₁ a₂ a₃
  linarith only [q,block,H.product_cap R lt d b,a₁,a₂,a₃]

theorem represented_blocked (acc : AcceptFacts C μ)
    (hr : D.Represented (D.mark j)) (b : Bool) : C.picked μ j b ≤ 205/1024 := by
  by_cases hd : D.Double j
  · obtain ⟨p⟩ := D.doubled C.hh hd
    have h := H.double_gain g R acc p b
    rw [Source.gain,H.double_zero_loss p] at h
    linarith only [h]
  obtain ⟨q,_⟩ := (C.δ.scan_shapes C.hh g.complete).singles j b hd hr
  have h := H.witness_gain g R q b
  unfold Source.gain at h
  linarith only [h,H.single_blocked g R acc q,acc.accepted q.i q.b,acc.accepted q.k q.c]

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.double_gain
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.represented_blocked
