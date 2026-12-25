import CloudThirdPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Reading the signed coefficients from the book without separate
storage for the nonslot part. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false


noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {u : I → ℝ} {r t w : J → ℝ}
    {row : I → Row} {own : J → Owner}


theorem no_ordinary (hu : D.UnmarkedSupport u) (i : I) (hi : ¬D.Nonslot (D.raw i)) : u i = 0 := by
  by_contra hn
  obtain ⟨k,_,ht,ho⟩ := hu i hn
  apply hi
  intro j b he
  rw [he] at ht
  have eq := D.unique_top (D.top j b) ht
  rw [(D.owner_eq _ j).mpr eq] at ho
  contradiction

theorem slot_unique (hh : D.Distinct) (j i : J) (b c : Bool) :
    D.slot j b = D.slot i c ↔ j = i ∧ b = c := by
  constructor
  · intro he
    have e : D.value j b = D.value i c := congrArg D.raw he
    obtain rfl : j = i := D.inj (D.unique_top (D.top j b) (e.symm ▸ D.top i c))
    refine ⟨rfl,?_⟩
    by_contra hn
    obtain rfl : c = !b := by cases c <;> cases b <;> simp_all
    exact hh.nz j (by rw [← D.partner j b,e,double_zero])
  rintro ⟨rfl,rfl⟩
  rfl

theorem ordinary_slots (hh : D.Distinct) (hu : D.UnmarkedSupport u)
    (r t : J → ℝ) (j : J) (b : Bool) :
    D.ordinary u r t (D.slot j b) = if b then r j else t j := by
  have hu₀ := no_ordinary hu (D.slot j b) (fun h => h j b rfl)
  have hp (i : J) : D.p i = D.slot j b ↔ i = j ∧ true = b := slot_unique hh i j true b
  have hv (i : J) : D.v i = D.slot j b ↔ i = j ∧ false = b := slot_unique hh i j false b
  unfold System.ordinary collect
  rw [hu₀]
  cases b <;> simp [hp,hv]

theorem nonslot_ordinary {i : I} (h₀ : D.Nonslot (D.raw i)) (u : I → ℝ) (r t : J → ℝ) :
    D.ordinary u r t i = u i := by
  have hp (j : J) : D.p j ≠ i := fun h => h₀ j true (congrArg D.raw h.symm)
  have hv (j : J) : D.v j ≠ i := fun h => h₀ j false (congrArg D.raw h.symm)
  simp [System.ordinary,collect,hp,hv]

namespace Reads
variable (h : Reads p D e B edge (D.ordinary u r t) w row own) (hh : D.Distinct)
    (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i)) (hu : D.UnmarkedSupport u)
include h hh hu

theorem left_amount (j : J) : ((own j).2.1.2.2 : ℝ) = r j := by
  rw [h.left,h.weight]
  exact ordinary_slots hh hu r t j true

theorem right_amount (j : J) : ((own j).2.2.2.2 : ℝ) = t j := by
  rw [h.right,h.weight]
  exact ordinary_slots hh hu r t j false

include hc hb
theorem chargeCode_eq (j : J) :
    (chargeCode p (own j) : ℝ) = D.slotCharge j (r j) (t j) := by
  rw [chargeCode,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,h.biasCode_eq hc hb,
    positivePart_eq,positivePart_eq,h.left_amount hh hu,h.right_amount hh hu,slotCharge]
  norm_num

omit hh in
theorem looseCode_eq {x : Mask A} {v : Bits} (hx : CorrectMask D p v x) (k : ℕ) (i : I) :
    (looseCode p k v (row i) : ℝ) = D.itemCost k x (D.raw i) (u i) := by
  rw [looseCode,h.form,query,h.itemCode_eq hc hb hx k (hb _)]
  split
  next he =>
    rw [h.weight,nonslot_ordinary ((h.nonslotCode_iff hc hb (hb i)).mp he)]
  next he =>
    rw [Rat.cast_zero,no_ordinary hu i ((h.nonslotCode_iff hc hb (hb i)).not.mp he)]

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.looseCode_eq
