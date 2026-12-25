import CloudSecondAwardGate
import CloudAwardLocal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Savings from avoiding a witness designation. The remaining event
involves three homogeneous mask conditions, and its price decreases
by a quarter for one independent witness coin. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false


open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}

namespace Award
variable {d : Option A} {E G : Event J A} (H : FairLaw C μ) (g : D.Regular)
    (hb : ∀ i, D.Below D.n (D.raw i))


variable {j m l : J} {a : A}

def three (D : System I J A) (j m l : J) (z : Outcome J A) :=
  (dry D j z ∧ dry D m z) ∧ dry D l z

theorem three_knows (C : Source D) (k : ℕ) (j m l : J) :
    Knows C k 3 (three D j m l) :=
  ((knows_dry C k j).pair (knows_dry C k m) And).pair (knows_dry C k l) And

theorem knows_spec (C : Source D) (k : ℕ) (r t : J) (v w : Bool) :
    Knows C k 4 (fun z => D.SpecW z.x z.s r t v w) :=
  ((knows_dry C k r).pair (Knows.coin C r) Prod.mk).pair
    ((knows_dry C k t).pair (Knows.coin C t) Prod.mk)
    (fun a b => (a.1 ∧ a.2 = v) ∨ (b.1 ∧ b.2 = w) ∨ (a.1 ∧ a.2 = !v ∧ b.1 ∧ b.2 = !w))

theorem knows_pair (C : Source D) (k : ℕ) (r t : J) (v w : Bool) :
    Knows C k 4 (fun z => D.designPair r t v w z.x z.s) :=
  (knows_wants C k r v).pair (knows_wants C k t w) Or

include H
theorem avoid (E G : Event J A) :
    cost μ none (fun z => E z ∧ ¬ G z) =
      cost μ none E - cost μ none (fun z => E z ∧ G z) := by
  have eq (z : Outcome J A) : ind (E z ∧ ¬ G z) = ind (E z) - ind (E z ∧ G z) := by
    by_cases hg : G z <;> simp [ind,hg]
  simp only [cost_none,eq,H.sub]

include g hb
theorem three_avoid (j m l r : J) (v : Bool) :
    cost μ none (fun z => three D j m l z ∧ ¬ wants D r v z) ≤
      3/4 * cost μ none (three D j m l) := by
  rw [avoid H]
  have h := coin H (narrow_none D).good
    ((three_knows C (D.ht r) j m l).pair (knows_dry C _ r) And)
    (by decide) (fun _ => Iff.rfl) v
  simp only [and_assoc] at h
  have hq : cost μ none (three D j m l) / 2 ≤
      cost μ none (fun z => three D j m l z ∧ dry D r z) := quad_halving H g hb j m l r
  unfold wants
  linarith only [h,hq]

theorem three_half (j m l r : J) :
    cost μ none (fun z => three D j m l z ∧ ¬dry D r z) ≤
      cost μ none (three D j m l) / 2 := by
  rw [avoid H]
  have hq : cost μ none (three D j m l) / 2 ≤
      cost μ none (fun z => three D j m l z ∧ dry D r z) := quad_halving H g hb j m l r
  linarith only [hq]

theorem three_spec {r t : J} (j m l : J) (v w : Bool) (hrt : r ≠ t) :
    cost μ none (fun z => three D j m l z ∧ ¬ D.SpecW z.x z.s r t v w) ≤
      cost μ none (three D j m l) / 2 := by
  rw [avoid H]
  have known := (three_knows C 0 j m l).pair (knows_spec C 0 r t v w) (fun P Q => ind (P ∧ Q))
  let f (x : Mask A) := miss (D.mark j) x * miss (D.mark m) x * miss (D.mark l) x
  let k (x : Mask A) (s : J → Bool) := f x * ind (D.SpecW x s r t v w)
  have h : Knows C 0 7 (fun z => k z.x z.s) := by
    simp only [three,ind_and] at known
    exact known
  have cs : cost μ none (fun z => three D j m l z ∧ D.SpecW z.x z.s r t v w) =
      D.E 0 (fun x => ∑ s, k x s) / samples J := by
    rw [cost_none]
    simp only [three,ind_and]
    exact H.local_mean g hb (f:=k) h (by decide)
  have hf : Knows C 0 3 (fun z => f z.x) := by
    have hv := (three_knows C 0 j m l).map ind
    simp only [three,ind_and] at hv
    exact hv
  have eq (x : Mask A) : (∑ s, k x s) =
      samples J / 2 * (f x * miss (D.mark r) x) +
      samples J / 2 * (f x * miss (D.mark t) x) := by
    simp only [k,←mul_sum,D.specW_sum x v w hrt]
    ring
  rw [funext eq,D.E_add,D.E_mul,D.E_mul] at cs
  have hu : cost μ none (three D j m l) = D.E 0 f := by
    rw [cost_none]
    simp only [three,ind_and]
    exact H.mask_eq g hb (f:=f) hf (by decide)
  have h₁ : D.E 0 f / 2 ≤ D.E 0 (fun x => f x * miss (D.mark r) x) :=
    D.E_halving_three g.complete (D.mark_below j) (D.mark_below m) (D.mark_below l) (D.mark_below r)
  have h₂ : D.E 0 f / 2 ≤ D.E 0 (fun x => f x * miss (D.mark t) x) :=
    D.E_halving_three g.complete (D.mark_below j) (D.mark_below m) (D.mark_below l) (D.mark_below t)
  rw [hu,cs]
  have hS := samples_pos (J:=J)
  field_simp
  linarith only [h₁,h₂]

theorem gate_saving (ha : Gate D j m a) (u : Bool)
    (ht : D.Top (D.ht l) a) {n : ℕ} (hE : Knows C 0 n E) (hn : n ≤ 100)
    (hm : ∀ z, E {z with s := Selection.flip m z.s} ↔ E z)
    (hl : ∀ z, E {z with s := Selection.flip l z.s} ↔ E z)
    {b : ℝ} (hp : 0 ≤ b)
    (hv : cost μ none (fun z => three D j m l z ∧ E z) ≤ b * cost μ none (three D j m l)) :
    cost μ none (fun z => enters C j m u a z ∧ E z) ≤ b/32 := by
  obtain ⟨hjm,hjl,hml,hx⟩ := ha.indices ht
  have h3 : cost μ none (three D j m l) ≤ 1/8 :=
    triple_cost H g hb (narrow_none D).good hjm hjl hml hx
  have h := enter_le H g hb (narrow_none D).good ha u ht hE hn hm hl
  change _ ≤ cost μ none (fun z => three D j m l z ∧ E z) / 4 at h
  linarith only [h,hv,mul_le_mul_of_nonneg_left h3 hp]

theorem gate_avoid (ha : Gate D j m a) (u : Bool) (ht : D.Top (D.ht l) a)
    {r : J} (v : Bool) (hrm : r ≠ m) (hrl : r ≠ l) :
    cost μ none (fun z => enters C j m u a z ∧ ¬wants D r v z) ≤ 3/128 := by
  have h := gate_saving H g hb ha u ht ((knows_wants C 0 r v).map Not) (by decide)
    (fun z => by simp [wants,dry,Selection.flip,hrm])
    (fun z => by simp [wants,dry,Selection.flip,hrl])
    (by norm_num : (0:ℝ) ≤ 3/4) (three_avoid H g hb j m l r v)
  exact h.trans (by norm_num)

theorem gate_half (ha : Gate D j m a) (u : Bool) (ht : D.Top (D.ht l) a) (r : J) :
    cost μ none (fun z => enters C j m u a z ∧ ¬dry D r z) ≤ 1/64 := by
  have hp := three_half H g hb j m l r
  have h := gate_saving H g hb ha u ht ((knows_dry C 0 r).map Not) (by decide)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (by norm_num : (0:ℝ) ≤ 1/2) (by linarith only [hp])
  exact h.trans (by norm_num)

end Award

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Award.gate_avoid
