import CloudAwardCat
import CloudAwardLoss
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Integrating the three category terms under local refresh -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k t : J} {b d e : Bool}
    {a v : A} {m n : ℕ}

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem cat_two (q : D.SinglePair j) (r : D.SinglePair q.k) (hi : D.ht q.i ≤ D.ht r.k) :
    μ (fun z => ind (z.s q.k = q.c) * (miss (D.mark q.k) z.x *
      ind (C.inSpan z (D.value q.i q.b)))) = C.picked μ q.i q.b / 4 := by
  have low : D.Below (D.ht q.k) (D.value q.i q.b) :=
    fun l hl => (D.top _ _).1 _ (q.earlier.trans_le hl)
  have pin := Knows.pin C (Short.value _ q.i q.b) (by decide) low
  have h := (Knows.miss' C (Short.mark _ q.k) (by decide)).mul pin
  have ht := D.repr_top r.c r.b r.earlier (r.pair.trans (add_comm _ _))
  rw [H.cat_coin q.k q.c h (by decide) (fun z =>
    congrArg (miss (D.mark q.k) z.x * ·) (cat_slot_flip C q.i q.b q.earlier z)),
    H.fresh_pick ht (D.bound r.k) ((Short.mark _ _).mono (by decide)) hi]
  ring

theorem cat_three (q : D.SinglePair j) (r : D.SinglePair q.k)
    (hi : D.ht q.i < D.ht t) (ht : D.ht t ≤ D.ht r.k) (e : Bool) :
    μ (fun z => ind (z.s q.k = q.c) * (ind (z.s t = e) * (miss (D.mark q.k) z.x *
      (miss (D.mark t) z.x * ind (C.inSpan z (D.value q.i q.b)))))) =
    μ (fun z => miss (D.mark t) z.x * ind (C.inSpan z (D.value q.i q.b))) / 8 := by
  have low : D.Below (D.ht t) (D.value q.i q.b) :=
    fun l hl => (D.top _ _).1 _ (hi.trans_le hl)
  have pin := Knows.pin C (Short.value _ q.i q.b) (by decide) low
  have F := (Knows.miss' C (Short.mark _ t) (by decide)).mul pin
  have G := (Knows.miss' C (Short.mark _ q.k) (by decide)).mul F
  have tk := ht.trans_lt r.below
  have ne : t ≠ q.k := fun h => tk.ne (congrArg D.ht h)
  have K := ((Knows.coin C t).map (fun a => ind (a = e))).mul (G.mono tk.le le_rfl)
  rw [H.cat_coin q.k q.c K (by decide) (by
    intro z
    have eq : Selection.flip q.k z.s t = z.s t := by simp [Selection.flip,ne]
    simp only [eq,cat_slot_flip C _ _ q.earlier])]
  rw [H.cat_coin t e G (by decide) (by
    intro z
    simp only [cat_slot_flip C _ _ hi])]
  have top := D.repr_top r.c r.b r.earlier (r.pair.trans (add_comm _ _))
  have mask := H.fresh_draw top (D.bound r.k) ((Short.mark _ _).mono (by decide))
    (F.mono (show D.ht t ≤ D.ht r.k + 1 by omega) le_rfl) (by decide) (by
      intro z
      have ht' : D.Below (D.ht r.k+1) (D.value q.i q.b) := fun l hl => low l (by omega)
      have eq := Pulse.before D (.mask (D.ht r.k)) true z (k:=D.ht r.k+1)
        le_rfl ht' (D.bound r.k) C
      have same : C.inSpan {z with x := z.x + D.test (D.ht r.k)} (D.value q.i q.b) ↔
          C.inSpan z (D.value q.i q.b) := eq
      simp only [same,miss,LinearMap.add_apply,D.mark_lower t _ ht,add_zero])
  rw [mask]
  ring

theorem cat_mean (g : D.Regular) (R : Readable C) (facts : CatFacts C μ)
    (q : D.SinglePair j) (r : D.SinglePair q.k)
    (he : (t = r.k ∧ e = r.c) ∨ (t = r.i ∧ e = r.b)) (hi : D.ht q.i < D.ht t)
    (b : Bool) :
    15/128 + C.picked μ q.i q.b / 4 +
      μ (fun z => miss (D.mark t) z.x * ind (C.inSpan z (D.value q.i q.b))) / 8 ≤
    C.gain μ j b := by
  have ht : D.ht t ≤ D.ht r.k := by
    rcases he with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact le_rfl
    exact r.earlier.le
  have sum := H.mono (cat_block C q t e)
  have top := D.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))
  rw [H.add,H.sub,H.add,H.mul,H.cat_two q r (hi.le.trans ht),H.cat_three q r hi ht e,
    H.sub,H.add,H.mul,← H.collapse_eq top] at sum
  have lower := facts.single_accept r q.c t e he
  have gain := H.witness_gain g R q b
  unfold Source.picked at *
  linarith only [sum,lower,gain]

end FairLaw
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.cat_mean
