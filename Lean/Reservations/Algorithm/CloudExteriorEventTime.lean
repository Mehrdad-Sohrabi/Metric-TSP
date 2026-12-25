import CloudExteriorCountTime
import CloudExteriorDigitsTime
import CloudExteriorEvent

/-! Closure of executable tests under fixed finite conjunctions of
prescribed counts. No encoding of higher-order functions is needed.
The weight and exponent routines are uniform in the original input. -/
namespace Reservations.Exterior.Code.Event
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 850000

variable {α β : Type} {src : α ↪ List Bool} {dst : β ↪ List Bool}
structure Runs (src : α ↪ List Bool) (A : α → Event) : Prop where
  degree : ComputableInPolyTime (fun p : α × Pair => (A p.1).degree p.2) (encPair src pairEnc) encUnary
  goal : ComputableInPolyTime (fun a => (A a).goal) src encUnary
  good : ComputableInPolyTime (fun a => (A a).good) src encBool

variable {A : α → Event}
attribute [local irreducible] encUnary encNat encRat encIntBin encPair encList encBool

theorem bit_time {b : α → Bool} (h : ComputableInPolyTime b src encBool) :
    ComputableInPolyTime (fun a => (b a).toNat) src encUnary := by
  refine (h.ite (const (encOut:=encUnary) 1) (const 0)).of_enc_eq ?_
  intro a
  cases b a <;> rfl

theorem Runs.comp (h : Runs src A) {f : β → α} (hf : ComputableInPolyTime f dst src) :
    Runs dst (A ∘ f) :=
  ⟨h.degree.comp ((hf.comp (fst dst pairEnc)).prod (snd dst pairEnc)),
    h.goal.comp hf,h.good.comp hf⟩

theorem Runs.restrict (h : Runs src A) {n k : α → ℕ} {test : α → Pair → Bool}
    (hn : ComputableInPolyTime n src encUnary)
    (ht : ComputableInPolyTime (fun p : α × Pair => test p.1 p.2) (encPair src pairEnc) encBool)
    (hk : ComputableInPolyTime k src encUnary) :
    Runs src (fun x => (A x).restrict (n x) (test x) (k x)) :=
  ⟨unary_add' (unary_mul' (hn.comp (fst src pairEnc)) h.degree) (bit_time ht),
    unary_add' (unary_mul' hn h.goal) hk,bool_and' h.good (unary_lt' hk hn)⟩

theorem Runs.guarded (h : Runs src A) {b : α → Bool} (hb : ComputableInPolyTime b src encBool) :
    Runs src (fun x => (A x).guarded (b x)) :=
  ⟨h.degree,h.goal,bool_and' h.good hb⟩

theorem Runs.mass {counter : Counter} (time : ComputableInPolyTime counter counterEnc encIntBin)
    {n : α → ℕ} {l : α → List Pair} (hn : ComputableInPolyTime n src encUnary)
    (hl : ComputableInPolyTime l src bookEnc) (h : Runs src A) :
    ComputableInPolyTime (fun a => (A a).mass counter (n a) (l a)) src encRat := by
  let w := fun a => weight (n a) (l a)
  have input := fst src pairEnc
  have hw := weight_time (hn.comp input) (hl.comp input) (snd src pairEnc)
  have num := histogram_time (w:=w) (r:=fun a => (A a).degree) time hn hw h.degree h.goal
  have den := total_time (w:=w) time hn hw
  exact h.good.ite (rat_div' (rat_natCast.comp num) (rat_natCast.comp den)) (const 0)

end Reservations.Exterior.Code.Event
#print axioms Reservations.Exterior.Code.Event.Runs.mass
