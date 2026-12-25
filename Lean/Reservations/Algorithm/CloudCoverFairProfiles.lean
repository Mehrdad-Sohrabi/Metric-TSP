import CloudCoverFairDepends
import Reservations.EntryShift
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Explicit support bounds for the reference panel and its history.
A profile reads its own two ordinary coordinates and designation,
then at most three other owners and two unused history symbols. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 8500

variable {I J A α β γ : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  {k l : ℕ} {j : J} {f : Mask A → (J → Bool) → α}

theorem Depends.of_eq (h : Depends D k f) {g : Mask A → (J → Bool) → α}
    (e : ∀ x s, f x s = g x s) : Depends D k g := by
  rw [← funext (fun x => funext (e x))]
  exact h

theorem Depends.determines (h : Depends D k f) {g : Mask A → (J → Bool) → β}
    (e : ∀ x s y t, f x s = f y t → g x s = g y t) : Depends D k g := by
  obtain ⟨S,U,sz,val⟩ := h
  exact ⟨S,U,sz,fun x s y t hs hu => e x s y t (val x s y t hs hu)⟩

def address (D : System I J A) (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  (x (D.value j b), x (D.mark j), decide (s j = b))

theorem address_bound (D : System I J A) (j : J) (b : Bool) :
    Depends D 3 (address D j b) := by
  refine ⟨{D.p j,D.v j},{j},?_,?_⟩
  · have le := card_insert_le (D.p j) ({D.v j} : Finset I)
    simp only [card_singleton] at le ⊢
    omega
  intro x s y t hs hu
  have hp := hs (D.p j) (by simp)
  have hv := hs (D.v j) (by simp)
  have hc := hu j (by simp)
  cases b <;> simp [address,System.value,System.slot,System.mark,marked,hp,hv,hc]

theorem symbol_bound (D : System I J A) (j : J) (b : Bool) :
    Depends D 3 (fun x s => D.symbol x s j b) :=
  (address_bound D j b).map (fun a => digit a.1 a.2.1 a.2.2)

theorem read_bound (p : D.Profile j) : Depends D 15 p.read := by
  have hs := symbol_bound D
  cases p with
  | empty no =>
    exact ((address_bound D j false).map (fun a =>
      (⟨a.1,a.2.1,a.2.2,0⟩ : Readout))).mono (by decide)
  | single h =>
    have t := (hs h.i h.b).pair (hs h.k h.c) (fun u v => 10*u+v)
    exact ((address_bound D j h.zero).pair t (fun a r =>
      (⟨a.1,a.2.1,a.2.2,r⟩ : Readout))).mono (by decide)
  | double h =>
    have t := (((hs h.i h.d).pair (hs h.k h.b) (fun u v =>
      1000*u+100*v)).pair (hs h.i (!h.d)) (fun u v => u+10*v)).pair (hs h.l h.c) (· + ·)
    exact (address_bound D j h.zero).pair t (fun a r =>
      (⟨a.1,a.2.1,a.2.2,r⟩ : Readout))

theorem item_bound (p : D.Profile j) : Depends D 15 p.item :=
  (read_bound p).map (retrieve p.code)

theorem addr_bound (p : D.Profile j) : Depends D 3 p.addr :=
  (address_bound D j p.zero).of_eq (fun x s => (p.addr_val x s).symm)

theorem initial_bound (p : D.Doubled j) (q : D.Profile p.i) :
    Depends D 3 (fun x s a => p.initialSymbol q x s a) := by
  cases q with
  | double h =>
    let k := (p.unused h).1
    exact (Depends.mark D k).pair (Depends.coin D k)
      (fun z t _ => history z (decide (t = (p.unused h).2)))
  | empty _ => exact (Depends.const D (fun a : Fin 3 => a)).mono (by decide)
  | single _ => exact (Depends.const D (fun a : Fin 3 => a)).mono (by decide)

theorem first_bound (Z : D.Family) (p : D.Profile j) :
    Depends D 3 (fun x s => p.first Z x s) := by
  cases p with
  | double h => exact initial_bound h (Z h.i)
  | empty _ => exact (Depends.const D (fun a : Fin 3 => a)).mono (by decide)
  | single _ => exact (Depends.const D (fun a : Fin 3 => a)).mono (by decide)

theorem next_bound (Z : D.Family) (p : D.Profile j) :
    Depends D 3 (fun x s => p.next Z x s) := by
  cases p with
  | double h => exact first_bound Z (Z h.i)
  | empty _ => exact (Depends.const D (fun a : Fin 3 => a)).mono (by decide)
  | single _ => exact (Depends.const D (fun a : Fin 3 => a)).mono (by decide)

theorem reference_bound (Z : D.Family) (w : J → Bool → ℝ) (j : J) (b : Bool) :
    Depends D 21 (reference Z w j b) := by
  let p := Z j
  have h := (read_bound p).pair ((first_bound Z p).pair (next_bound Z p) Prod.mk) Prod.mk
  refine h.determines ?_
  intro x s y t eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨hr,hf,hn⟩ := eq
  simp only [reference,Profile.addr,Profile.amountAt,show Z j = p from rfl,hr,hf,hn]

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.reference_bound
