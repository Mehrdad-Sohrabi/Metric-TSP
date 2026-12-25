import CloudSecondFresh
import CloudCoverFairEnvelope
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D}


variable {μ : Mean J A}

namespace Source
variable (C μ)
def picked (j : J) (b : Bool) := μ (fun z => ind (C.inSpan z (D.value j b)))
def collapse (j : J) := 2 * μ (fun z => miss (D.mark j) z.x * ind (C.inSpan z (D.mark j)))
def gain (j : J) (b : Bool) := 1 - 2*C.collapse μ j - 4*C.picked μ j b
end Source

namespace FairLaw
variable (H : FairLaw C μ)
include H
theorem sub (f g : Price J A) :
    μ (fun x => f x - g x) = μ f - μ g := by
  have h := H.add f (fun z => (-1)*g z)
  rw [H.mul] at h
  simpa only [neg_one_mul,sub_eq_add_neg] using h

theorem mul' (f : Price J A) (c : ℝ) :
    μ (fun x => f x * c) = μ f * c := by
  simpa only [mul_comm c] using H.mul c f

theorem div (f : Price J A) (c : ℝ) :
    μ (fun x => f x / c) = μ f / c := by
  simp only [div_eq_mul_inv,H.mul']

theorem sum {α : Type} (U : Finset α) (f : α → Price J A) :
    μ (fun x => ∑ i ∈ U, f i x) = ∑ i ∈ U, μ (f i) := by
  induction U using Finset.induction with
  | empty => simp [H.unit]
  | @insert i U hi ih => simp only [sum_insert hi,H.add,ih]

theorem nonneg {f : Price J A} (hf : ∀ x, 0 ≤ f x) : 0 ≤ μ f :=
  (H.unit 0).symm.le.trans (H.mono hf)

theorem mask_flip {k n : ℕ} {f : Price J A} (hk : k < D.n)
    (hf : Knows C (k+1) n f) (hn : n ≤ lengthLimit) :
    μ f = μ (fun z => f {z with x := z.x + D.test k}) := by
  have h := H.mask k hk f (hf.mono le_rfl hn)
  change μ f = (μ f + μ (fun z => f {z with x := z.x + D.test k}))/2 at h
  linarith only [h]

theorem coin_flip {j : J} {n : ℕ} {f : Price J A} (hf : Knows C (D.ht j) n f)
    (hn : n ≤ lengthLimit) :
    μ f = μ (fun z => f {z with s := Selection.flip j z.s}) := by
  have h := H.coin j f (hf.mono le_rfl hn)
  change μ f = (μ f + μ (fun z => f {z with s := Selection.flip j z.s}))/2 at h
  linarith only [h]

theorem pair_coin {j : J} {n : ℕ} {f : Price J A} (hf : Knows C (D.ht j) n f)
    (hn : n ≤ lengthLimit) :
    2 * μ f = μ (fun z => f z + f {z with s := Selection.flip j z.s}) := by
  rw [H.add,← H.coin_flip hf hn,two_mul]

end FairLaw

namespace Knows
variable {k n m : ℕ} {a : A}

theorem mask (C : Source D) (ha : Short D n a) (hw : n ≤ widthLimit) :
    Knows C k 1 (fun z => z.x a) := by
  refine ⟨[.mask a],by simp,by simpa only [List.mem_singleton,forall_eq,Valid] using ha.mono hw,?_⟩
  intro u v he
  specialize he _ List.mem_cons_self
  simp only [Source.read] at he
  rcases binary (u.x a) with e|e <;> rcases binary (v.x a) with t|t <;> simp [e,t] at he ⊢

theorem miss' (C : Source D) (ha : Short D n a) (hw : n ≤ widthLimit) :
    Knows C k 1 (fun z => miss a z.x) :=
  (mask C ha hw).map (fun v => ind (v = 0))

theorem pin (C : Source D) (ha : Short D n a) (hw : n ≤ widthLimit) (hb : D.Below k a) :
    Knows C k 1 (fun z => ind (C.inSpan z a)) := by
  have h := (read C (.span a) (k:=k) ⟨ha.mono hw,hb⟩).map (fun d => ind (d = true))
  simpa only [Source.read,decide_eq_true_eq] using h

theorem coin (C : Source D) (j : J) : Knows C k 1 (fun z => z.s j) :=
  read C (.bit j) trivial

theorem mul {f g : Price J A} (hf : Knows C k n f) (hg : Knows C k m g) :
    Knows C k (n+m) (fun z => f z * g z) :=
  hf.pair hg (· * ·)

end Knows

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.pair_coin
#print axioms Reservations.Paper.Fair.Search.Select.Knows.pin

