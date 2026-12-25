import CloudAwardPattern
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exclusion at a double and the biased third witness -/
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

variable {t : J} {c : Bool}

theorem earlier_mask (C : Source D) (z : Outcome J A) (hm : m < D.n)
    (hk : D.ht k ≤ m) (d : Bool) :
    ind (C.inSpan {z with x := z.x + D.test m} (D.value k d)) =
    ind (C.inSpan z (D.value k d)) := by
  have low : D.Below (m+1) (D.value k d) := fun u hu => (D.top k d).1 u (by omega)
  exact congrArg ind (propext (Pulse.before D (.mask m) true z (k:=m+1) le_rfl low hm C))

theorem triple_union_bound (X Y Z E : Prop) (p : X → E) (q : Y → E)
    (h : Z → E) (u : Z → ¬X) (v : Z → ¬Y) :
    ind X + ind Y - ind X * ind Y + ind Z ≤ ind E := by
  by_cases hz : Z
  · simp [ind,hz,u hz,v hz,h hz]
  by_cases hx : X
  · simp [ind,hx,hz,p hx]
  by_cases hy : Y
  · simp [ind,hx,hy,hz,q hy]
  simpa [ind_zeroP hx,ind_zeroP hy,ind_zeroP hz] using ind_nonneg E

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem bonus_draw (lt : D.ht t < D.ht j) (c b : Bool) :
    μ (fun z => miss (D.mark j) z.x *
      ind (TrialWords.includeExtra z.ω j b ∧ C.inSpan z (D.value t c))) =
    5/16 * μ (fun z => miss (D.mark j) z.x * ind (C.inSpan z (D.value t c))) := by
  let f : Price J A := fun z => miss (D.mark j) z.x *
      ind (TrialWords.includeExtra z.ω j b ∧ C.inSpan z (D.value t c))
  have low : D.Below (D.ht j) (D.value t c) := fun u hu => (D.top t c).1 u (lt.trans_le hu)
  have hf : Knows C (D.ht j) 3 f := by
    have l := (Knows.read C (.extra j b) (k:=D.ht j) trivial).map (fun s => ind (s = true))
    have p := l.mul (Knows.pin C (Short.value D t c) (by decide) low)
    simpa only [Source.read,decide_eq_true_eq,f,ind_and] using
      (Knows.miss' C (Short.mark D j) (by decide)).mul p
  have eq (v : Bool) : pull D (.flag j b) v f = fun z =>
      if v then miss (D.mark j) z.x * ind (C.inSpan z (D.value t c)) else 0 := by
    funext z
    have he := Pulse.before D (.flag j b) v z (k:=D.ht j) le_rfl low (D.bound j).le C
    unfold pull f
    rw [he]
    cases v <;> simp [Pulse.move,TrialWords.includeExtra,Pulse.word,ind]
  have r := H.flag j b f (hf.mono le_rfl (by decide))
  rw [refresh,eq,eq] at r
  simp only [blend,Bool.false_eq_true,ite_false,ite_true,H.unit] at r
  change μ f = _
  linarith only [r]

theorem two_draws (ht : D.Top m a) (hm : m < D.n) (ha : Short D 64 a)
    (hk : D.ht k ≤ m) (hi : D.ht i ≤ m) (b d : Bool) :
    μ (fun z => miss a z.x *
      (ind (C.inSpan z (D.value k b)) * ind (C.inSpan z (D.value i d)))) =
    μ (fun z => ind (C.inSpan z (D.value k b)) * ind (C.inSpan z (D.value i d))) / 2 := by
  have t (j : J) (e : Bool) (h : D.ht j ≤ m) : D.Below (m+1) (D.value j e) :=
    fun u hu => (D.top j e).1 u (by omega)
  exact H.fresh_draw ht hm ha
    ((Knows.pin C (Short.value D k b) (by decide) (t k b hk)).mul
      (Knows.pin C (Short.value D i d) (by decide) (t i d hi))) (by decide) fun z =>
        congrArg₂ (· * ·) (earlier_mask C z hm hk b) (earlier_mask C z hm hi d)

theorem double_exclusion (g : D.Regular) (R : Readable C) (h : D.Doubled j) (b : Bool) :
    C.gain μ j b = 2 * μ (fun z =>
      miss (D.mark j) z.x * ind (D.ExclAt (C.rule z) z.x z.s j b)) := by
  unfold Source.gain
  rw [H.double_zero_loss h]
  linarith only [H.exclusion g R j b]

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.bonus_draw
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.double_exclusion
