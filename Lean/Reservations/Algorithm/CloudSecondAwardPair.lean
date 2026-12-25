import CloudSecondAwardPoint
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Joint costs of the two ordinary or special witness designations -/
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

namespace Award
variable {m q : J} (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i))
    {P : Mask A → (J → Bool) → Prop}
include H g hb

theorem design_cost (j : J) (hP : Knows C 0 4 (fun z => P z.x z.s)) :
    cost μ none (fun z => dry D j z ∧ P z.x z.s) =
    D.E 0 (fun x => miss (D.mark j) x * ∑ s, ind (P x s)) / samples J := by
  rw [cost_none]
  have eq := H.local_mean (f:=fun x s => ind (x (D.mark j) = 0 ∧ P x s)) g hb
    ((knows_dry C 0 j).pair hP (fun a b => ind (a ∧ b))) (by decide)
  simpa only [ind_and,← mul_sum,dry,miss] using eq

theorem design_cond (j k : J) (hP : Knows C 0 4 (fun z => P z.x z.s)) :
    cost μ (some (D.mark k)) (fun z => dry D j z ∧ P z.x z.s) =
    2 * D.E 0 (fun x => (1 - miss (D.mark k) x) *
      (miss (D.mark j) x * ∑ s, ind (P x s))) / samples J := by
  have hw := ((Knows.miss' (k:=0) C (Short.mark D k) (by decide)).map
    (fun a => 2 * (1 - a))).mul ((knows_dry C 0 j).pair hP (fun a b => ind (a ∧ b)))
  have eq := H.local_mean (f:=fun x s =>
    2 * (1 - miss (D.mark k) x) * ind (x (D.mark j) = 0 ∧ P x s)) g hb hw (by decide)
  simp only [ind_and,← mul_sum,mul_assoc,D.E_mul] at eq
  simpa only [cost,dry,wt,miss,ind_and,mul_assoc] using eq

variable (u v : Bool) (mq : m ≠ q) (jm : j ≠ m) (jq : j ≠ q)
include mq jm jq

theorem basic_cost : cost μ none (fun z => dry D j z ∧ basic D m q u v z) ≤ 7/32 := by
  unfold basic
  rw [design_cost H g hb j (knows_pair C 0 m q u v),div_le_iff₀ samples_pos]
  unfold designPair
  linarith only [D.witness_designR C.hh g.complete u v mq jm jq]

theorem basic_cond (k : J) :
    cost μ (some (D.mark k)) (fun z => dry D j z ∧ basic D m q u v z) ≤ 1/4 := by
  unfold basic
  rw [design_cond H g hb j k (knows_pair C 0 m q u v),div_le_iff₀ samples_pos]
  unfold designPair
  linarith only [D.witness_design_homR C.hh g.complete u v mq jm jq (D.mark_below k)]

theorem basic_sharp {k : J} (jk : j ≠ k) (nk : D.mark m + D.mark q ≠ D.mark k)
    (ns : D.mark m + D.mark q ≠ D.mark j + D.mark k) :
    cost μ (some (D.mark k)) (fun z => dry D j z ∧ basic D m q u v z) ≤ 7/32 := by
  unfold basic
  rw [design_cond H g hb j k (knows_pair C 0 m q u v),div_le_iff₀ samples_pos]
  linarith only [D.design_improved C.hh g u v mq jm jq jk nk ns]

theorem spec_cost : cost μ none (fun z => dry D j z ∧ special D m q u v z) ≤ 1/4 := by
  unfold special
  rw [design_cost (P:=fun x s => D.SpecW x s m q u v) H g hb j (knows_spec C 0 m q u v),
    div_le_iff₀ samples_pos]
  linarith only [D.specW_cost C.hh g.complete u v mq jm jq]

theorem spec_cond (k : J) :
    cost μ (some (D.mark k)) (fun z => dry D j z ∧ special D m q u v z) ≤ 1/4 := by
  unfold special
  rw [design_cond (P:=fun x s => D.SpecW x s m q u v) H g hb j k (knows_spec C 0 m q u v),
    div_le_iff₀ samples_pos]
  linarith only [D.spec_opposite C.hh g.complete u v mq jm jq k]

end Award
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.Award.basic_cost
#print axioms Reservations.Paper.Fair.Search.Select.Award.basic_cond
#print axioms Reservations.Paper.Fair.Search.Select.Award.basic_sharp
#print axioms Reservations.Paper.Fair.Search.Select.Award.spec_cost
#print axioms Reservations.Paper.Fair.Search.Select.Award.spec_cond
