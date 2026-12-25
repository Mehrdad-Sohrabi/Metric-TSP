import CloudAwardLocal
import CloudSecondAwardMask
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Conditional upper bounds from one fresh designation. These allow
additional mask factors, but only observable factors invariant under
the relevant designation. -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {n : ℕ}
    {j t m a : J} {e u v : Bool} {y : A} {f : Price J A}
namespace Late

theorem knowMark (C : Source D) (i : J) {k : ℕ} :
    Knows C k 1 (fun z => miss (D.mark i) z.x) :=
  Knows.miss' C (Short.mark D i) (by decide)

theorem knowDesign (C : Source D) (m a : J) (u v : Bool) {k : ℕ} :
    Knows C k 4 (fun z => D.designPair m a u v z.x z.s) :=
  (Award.knows_wants C k m u).pair (Award.knows_wants C k a v) Or

theorem knowBlock (C : Source D) (t m : J) (e u : Bool) {k : ℕ} :
    Knows C k 4 (fun z => D.blockingPair t m e u z.x z.s) :=
  (Award.knows_wants C k t (!e)).pair (Award.knows_wants C k m (!u)) And

theorem knowSign (C : Source D) (i : J) (b : Bool) {k : ℕ} :
    Knows C k 1 (fun z => ind (z.s i = b)) :=
  (Knows.coin C i).map (fun x => ind (x = b))

variable (H : FairLaw C μ)
include H

theorem coin (b : Bool) (hf : Knows C (D.ht t) n f) (hn : n ≤ 1000)
    (inv : ∀ z, f {z with s := Selection.flip t z.s} = f z) :
    μ (fun z => f z * ind (z.s t = b)) = μ f / 2 := by
  have h := H.pair_coin (hf.mul (knowSign C t b)) (by unfold lengthLimit; omega)
  have e (z : Outcome J A) :
      f z * ind (z.s t = b) + f {z with s := Selection.flip t z.s} *
        ind (Selection.flip t z.s t = b) = f z := by
    rw [inv]
    simp only [Selection.flip,ite_true]
    cases b <;> cases z.s t <;> simp [ind]
  simp only [e] at h
  linarith only [h]

theorem cap (R : Readable C) (ht : D.Top (D.ht m) y) (hy : Short D 64 y)
    (hf : Knows C (D.ht m) n f) (hn : n ≤ 1000) (pos : ∀ z, 0 ≤ f z)
    (inv : ∀ z, f {z with s := Selection.flip m z.s} = f z) :
    2 * μ (fun z => f z * ind (C.inSpan z y)) ≤
      μ (fun z => f z * miss (D.mark m) z.x) := by
  rw [H.pair_coin (hf.mul (R.pin m ht hy)) (by unfold lengthLimit; omega)]
  apply H.mono
  intro z
  rw [inv,←mul_add]
  exact mul_le_mul_of_nonneg_left (D.pair_capR (C.rule z) z.x z.s m ht) (pos z)

theorem cap_half (g : D.Regular) (R : Readable C) (nz : y ≠ 0) (hy : Short D 64 y)
    (hf : Knows C 0 n f) (hn : n ≤ 1000) (pos : ∀ z, 0 ≤ f z)
    (inv : ∀ m z, f {z with s := Selection.flip m z.s} = f z) :
    2 * μ (fun z => f z * ind (C.inSpan z y)) ≤ μ f := by
  obtain ⟨l,ht⟩ := g.complete _ nz
  cases ho : D.owner l with
  | none =>
    have h (z : Outcome J A) : ind (C.inSpan z y) = 0 :=
      ind_zeroP (D.outsideR (C.rule z) z.x z.s ht ho)
    simp only [h,mul_zero,H.unit]
    exact H.nonneg pos
  | some m =>
    obtain rfl := (D.owner_eq _ _).mp ho
    refine (cap H R ht hy (hf.mono (Nat.zero_le _) le_rfl) hn pos (inv m)).trans ?_
    exact H.mono fun z => mul_le_of_le_one_right (pos z) (miss_bounds _ _).2

end Late
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.Late.cap_half
