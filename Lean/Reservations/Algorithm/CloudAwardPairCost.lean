import CloudSecondAwardPositive
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Bounds on a forced or optional designation and on the two masks
retained by the homogeneous acceptance calculation. -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select.Award
open Finset Selection Selection.System TSPGap Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9600
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}
    {j i k l r : J} {b c e : Bool} {d : Option A} {a : A}
    (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i))


def added (D : System I J A) (j : J) (b : Bool) (r : J) (e : Bool) (z : Outcome J A) :=
  TrialWords.includeExtra z.ω j b ∧ (dry D j z ∧ wants D r e z)

def conditioned (a : A) (E : Event J A) (z : Outcome J A) := z.x a = 0 ∧ E z

def ForcedResult (C : Source D) (μ : Mean J A) (j : J) (b : Bool) :=
  cost μ none (lost C j b) ≤ 17/64 ∧
  (∀ l : J, l ≠ j → cost μ (some (D.mark l)) (lost C j b) ≤ 5/16) ∧
  (∀ l : J, l ≠ j → D.NoComplement j l → D.NoLowerPair j l →
    cost μ (some (D.mark l)) (lost C j b) ≤ 9/32) ∧
  (∀ a : A, Short D 6 a → D.ZeroRow j a →
    5/128 ≤ μ (fun z => miss a z.x * ind (C.inSpan z (D.value j b)))) ∧
  (∀ t : J, D.IndepAt j t →
    5/128 ≤ μ (fun z => miss (D.mark t) z.x * ind (C.inSpan z (D.value j b))))

structure Free (D : System I J A) (j : J) (a : A) : Prop where
  short : Short D 6 a
  nz : a ≠ 0
  diff : ∀ k, D.ht k ≤ D.ht j → a ≠ D.mark k
  pair : ∀ {k l : J} {c e : Bool}, k ≠ l → D.ht k < D.ht j →
    D.mark j = D.value k c + D.value l e → D.mark k ≠ a + D.mark j

theorem Free.zero (hs : Short D 6 a) (h : D.ZeroRow j a) : Free D j a :=
  ⟨hs,h.nz,h.diff,fun hne _ he => h.free hne he⟩

theorem Free.at_mark (hh : D.Distinct) (h : D.IndepAt j k) : Free D j (D.mark k) := by
  refine ⟨(Short.mark _ _).mono (by decide),hh.nz _,?_,fun _ hl _ => h.free hl⟩
  intro i hi e
  exact D.ht_ne (hi.trans_lt h.1) (hh.inj e)

include H

theorem extra_cost (hd : Good D d) (j r : J) (b e : Bool) :
    cost μ d (added D j b r e) = (5/16) * cost μ d (fun z => dry D j z ∧ wants D r e z) := by
  let f := fun z => wt d z.x * ind (added D j b r e z)
  have m := (Knows.read C (.extra j b) (k:=D.ht j) trivial).map (fun v => v = true)
  have q := (knows_dry C (D.ht j) j).pair (knows_wants C _ r e) And
  have hf : Knows C (D.ht j) 5 f := by
    simpa only [f,added,Source.read,decide_eq_true_eq] using
      (hd.knows C _).mul ((m.pair q And).map ind)
  have eq (v : Bool) : pull D (.flag j b) v f = fun z =>
      if v then wt d z.x * ind (dry D j z ∧ wants D r e z) else 0 := by
    funext z
    have h : TrialWords.includeExtra (Pulse.move D v z (.flag j b)).ω j b ↔ v = true := by
      simp only [Pulse.move,TrialWords.includeExtra,Function.update_self,Pulse.word_iff]
    change wt d z.x * ind (TrialWords.includeExtra (Pulse.move D v z (.flag j b)).ω j b ∧
      (dry D j z ∧ wants D r e z)) = _
    cases v <;> simp only [h,Bool.false_eq_true,false_and,true_and,ite_false,ite_true]
    simp [ind]
  have t := H.flag j b f (hf.mono le_rfl (by decide))
  rw [refresh,eq,eq] at t
  simp only [blend,Bool.false_eq_true,ite_false,ite_true,H.unit] at t
  change μ f = (5/16) * μ _
  linarith only [t]

include g hb

theorem one_want (hd : Good D d) (hr : j ≠ r) (e : Bool) :
    cost μ d (fun z => dry D j z ∧ wants D r e z) ≤ 1/8 := by
  have h := coin H hd ((knows_dry C (D.ht r) j).pair (knows_dry C _ r) And)
    (by decide) (fun _ => Iff.rfl) e
  simp only [and_assoc] at h
  unfold wants
  linarith only [h,pair_le H g hb hd hr]

theorem extra_bound (hd : Good D d) (hr : j ≠ r) (b e : Bool) :
    cost μ d (added D j b r e) ≤ 5/128 := by
  rw [extra_cost H hd]
  linarith only [one_want H g hb hd hr e]

theorem conditioned_slot (ha : Free D j a) (b : Bool)
    (h : cost μ none (conditioned a (lost C j b)) ≤ 11/64) :
    5/128 ≤ μ (fun z => miss a z.x * ind (C.inSpan z (D.value j b))) := by
  rw [cost_none] at h
  simp only [conditioned,ind_and] at h
  change μ (fun z => miss a z.x * ind (lost C j b z)) ≤ 11/64 at h
  linarith only [h,positive_slot H g hb ha.short ha.nz (ha.diff _ le_rfl) b]

end Reservations.Paper.Fair.Search.Select.Award
#print axioms Reservations.Paper.Fair.Search.Select.Award.extra_bound
#print axioms Reservations.Paper.Fair.Search.Select.Award.conditioned_slot
