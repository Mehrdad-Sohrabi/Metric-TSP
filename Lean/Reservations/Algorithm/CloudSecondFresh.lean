import CloudSecondPulse
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Exact local refresh identities survive every subsequent extension
and compression of the sample. This is the substitute for a full table of spans. -/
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

abbrev Price (J A : Type) [AddCommGroup A] [Module F A] := Outcome J A → ℝ
abbrev Mean (J A : Type) [AddCommGroup A] [Module F A] := Price J A → ℝ

def blend (u : Pulse J) (a b : ℝ) : ℝ :=
  match u with
  | .flag _ _ => (11*a + 5*b)/16
  | _ => (a+b)/2

def pull (D : System I J A) (u : Pulse J) (b : Bool) (f : Price J A) : Price J A :=
  fun x => f (u.move D b x)

def refresh (D : System I J A) (u : Pulse J) (μ : Mean J A) : Mean J A :=
  fun f => blend u (μ (pull D u false f)) (μ (pull D u true f))

def Advances (C : Source D) (u : Pulse J) (μ ν : Mean J A) :=
  ∀ f, Knows C (u.time D) lengthLimit f → ν f = refresh D u μ f

def Fresh (C : Source D) (u : Pulse J) (μ : Mean J A) := Advances C u μ μ

def Timely (D : System I J A) (u : Pulse J) := u.time D ≤ D.n

variable {μ ν : Mean J A} {u v : Pulse J}

theorem refresh_comm (D : System I J A) (h : u ≠ v) (μ : Mean J A) (f : Price J A) :
    refresh D u (refresh D v μ) f = refresh D v (refresh D u μ) f := by
  have e (b c : Bool) : pull D v c (pull D u b f) = pull D u b (pull D v c f) := by
    funext z
    simp only [pull,Pulse.commute h]
  simp only [refresh,e]
  generalize μ (pull D u false (pull D v false f)) = a
  generalize μ (pull D u false (pull D v true f)) = b
  generalize μ (pull D u true (pull D v false f)) = c
  generalize μ (pull D u true (pull D v true f)) = d
  cases u <;> cases v <;> simp only [blend] <;> ring

theorem refresh_twice (D : System I J A) (u : Pulse J) (μ : Mean J A) (f : Price J A) :
    refresh D u (refresh D u μ) f = refresh D u μ f := by
  have e (b c : Bool) : pull D u b (pull D u c f) =
      pull D u (match u with | .flag _ _ => c | _ => b ^^ c) f := by
    funext z
    simp only [pull,Pulse.twice]
    cases u <;> rfl
  simp only [refresh,e]
  cases u <;> simp only [blend,Bool.false_xor,Bool.true_xor,Bool.not_true,Bool.not_false] <;> ring

theorem Advances.fresh (a : Advances C u μ ν) (hu : Timely D u) :
    Fresh C u ν := by
  intro f hf
  have e (b : Bool) : ν (pull D u b f) = refresh D u μ (pull D u b f) :=
    a _ (hf.move le_rfl hu b)
  rw [a f hf,← refresh_twice D u μ f]
  exact (congrArg₂ (blend u) (e false) (e true)).symm

theorem Advances.keep (a : Advances C v μ ν) (hu : Timely D u) (hv : Timely D v)
    (ht : u.time D ≤ v.time D) (p : Fresh C u μ) :
    Fresh C u ν := by
  by_cases eq : u = v
  · subst u; exact a.fresh hv
  intro f hf
  have e (b : Bool) : ν (pull D u b f) = refresh D v μ (pull D u b f) :=
    a _ ((hf.move le_rfl hu b).mono ht le_rfl)
  have t (b : Bool) : μ (pull D v b f) = refresh D u μ (pull D v b f) :=
    p _ (hf.move ht hu b)
  calc ν f = refresh D v μ f := a f (hf.mono ht le_rfl)
    _ = refresh D v (refresh D u μ) f := congrArg₂ (blend v) (t false) (t true)
    _ = refresh D u (refresh D v μ) f := (refresh_comm D eq _ _).symm
    _ = refresh D u ν f := (congrArg₂ (blend u) (e false) (e true)).symm

structure FairLaw (C : Source D) (μ : Mean J A) : Prop where
  unit : ∀ c, μ (fun _ => c) = c
  add : ∀ f g, μ (fun x => f x + g x) = μ f + μ g
  mul : ∀ c f, μ (fun x => c * f x) = c * μ f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → μ f ≤ μ g
  mask : ∀ k, k < D.n → Fresh C (.mask k) μ
  coin : ∀ j, Fresh C (.coin j) μ
  flag : ∀ j b, Fresh C (.flag j b) μ

end Select
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Select.Advances.keep
