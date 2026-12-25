import CloudThirdCodeBias
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Truncated conditional character sums

The depth is fixed independently of the book, so the binary recursion
can be compiled with a fixed number of compositions.
-/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

def shiftSlot (n : ℕ) (a : Bits) (o : Owner) (b : Bool) :=
  xorBits n a (slotWord o b)

def phaseCode (n : ℕ) (v a : Bits) (c : ℚ) : ℚ :=
  if eval n v a then 0-c else c

def upperCode : ℕ → Book → ℕ → Bits → Bits → ℚ → ℚ
  | 0,p,k,v,a,c => if settled k a then phaseCode p.1.1 v a c else
      if decide (c < 0) then 0-c else c
  | d+1,p,k,v,a,c => if settled k a then phaseCode p.1.1 v a c else
    let lead := leadCode p a
    if lead.1 then biasCode p lead.2 / 2 *
      (upperCode d p k v (shiftSlot p.1.1 a lead.2 true) (0-c) +
       upperCode d p k v (shiftSlot p.1.1 a lead.2 false) (0-c)) else 0

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}
    {a : A} {x : Mask A} {v : Bits}

theorem CorrectMask.phase (hx : CorrectMask D p v x) (ha : D.Below D.n a) (c : ℚ) :
    (phaseCode p.1.1 v (queryAt D D.n a) c : ℝ) = c * Selection.char a x := by
  rcases binary (x a) with z|z <;> simp [phaseCode,hx a ha,z,Selection.char]

namespace Reads
variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i))
include h

theorem mask_correct (v : Bits) : CorrectMask D p v (mask D v) := by
  intro a _
  have he : support (D.n+m) (queryAt D D.n a) = queryAt D D.n a := support_prefix D.n m _
  have eq : mask D v a = if eval (D.n+m) v (queryAt D D.n a) then 1 else 0 := by
    rw [eval_eq _ _ _ he]
    exact pivot_eval D v _ _ le_rfl
  rw [eq,h.width]
  split <;> simp [*]

include hb

theorem shiftSlot_eq (ha : D.Below D.n a) (j : J) (b : Bool) :
    shiftSlot p.1.1 (queryAt D D.n a) (own j) b = queryAt D D.n (a+D.value j b) := by
  rw [shiftSlot,h.slotWord_eq,h.width,query_sum ha (below_value hb _ _)]

include hc
theorem upperCode_eq (hx : CorrectMask D p v x) (d k : ℕ) (ha : D.Below D.n a) (c : ℚ) :
    (upperCode d p k v (queryAt D D.n a) c : ℝ) = D.upper d k x a c := by
  induction d generalizing a c with
  | zero =>
    rw [upperCode,upper]
    by_cases h₀ : D.Below k a
    · rw [ite_eq_left ((query_settled ha _).mpr h₀),ite_eq_left h₀,hx.phase ha]
    rw [ite_eq_right ((query_settled ha _).not.mpr h₀),ite_eq_right h₀]
    by_cases neg : c < 0
    · rw [ite_eq_left (decide_eq_true neg),abs_of_neg (Rat.cast_lt_zero.mpr neg)]
      simp
    rw [ite_eq_right (by simpa using neg), abs_of_nonneg (Rat.cast_nonneg.mpr (not_lt.mp neg))]
  | succ d ih =>
    rw [upperCode,upper]
    by_cases h₀ : D.Below k a
    · rw [ite_eq_left ((query_settled ha _).mpr h₀),ite_eq_left h₀,hx.phase ha]
    rw [ite_eq_right ((query_settled ha _).not.mpr h₀),ite_eq_right h₀,h.leadCode_eq hb ha]
    cases e₀ : D.markedLead a with
    | none => simp
    | some j =>
      simp only [ite_true,h.shiftSlot_eq hb ha,Rat.cast_mul,Rat.cast_add,Rat.cast_div,
        Rat.cast_ofNat,h.biasCode_eq hc hb,ih (below_sum ha (below_value hb j true)),
        ih (below_sum ha (below_value hb j false)),Rat.cast_neg,zero_sub]

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.upperCode_eq
