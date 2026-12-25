import CloudThirdCodeGate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Executable estimate of the partial-span event

The truncation of the character series and the depth of the translate
test are separate fixed integers. Passing to a child adds exactly one
mark to its list, increasing the window bound by one.
-/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 2100000
set_option maxRecDepth 10400
set_option linter.unusedSectionVars false

def trimCode (p : Book) (a : Bits) (i : Owner) (b : Bool) (q : ℚ) : ℚ :=
  if nonslotCode p (shiftSlot p.1.1 a i (!b)) then q else 0

def wrapCode (fuel : ℕ) (p : Book) (k : ℕ) (v d : Bits) (js : List Owner)
    (a : Bits) (f : Owner → ℚ) : ℚ :=
  if settled k a then (if inSpan p k v d a then 1 else 0) * indicatorCode fuel p k v js else
    let lead := leadCode p a
    if lead.1 then
      if nonslotCode p a then f lead.2 else
        (1/2)*indicatorCode (fuel+1) p k v (lead.2::js)
    else 0

def collapseCode : ℕ → ℕ → Book → ℕ → Bits → Bits → List Owner → Bits → ℚ
  | 0,fuel,p,k,v,d,js,a => wrapCode fuel p k v d js a (fun i =>
      gateCode p k v d a i * indicatorCode (fuel+1) p k v (i::js))
  | depth+1,fuel,p,k,v,d,js,a => wrapCode fuel p k v d js a (fun i => (1/2)*
      (trimCode p a i true
        (collapseCode depth (fuel+1) p k v d (i::js) (shiftSlot p.1.1 a i true)) +
       trimCode p a i false
        (collapseCode depth (fuel+1) p k v d (i::js) (shiftSlot p.1.1 a i false))))

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}
    {a : A} {x : Mask A} {v d : Bits} {s : J → Bool} {k : ℕ} {js : List J}

namespace Reads
variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i)) (hx : CorrectMask D p v x)
    (hs : ∀ j, d.contains (own j).1.1 = s j) (hk : k ≤ D.n)
include h hc hb
attribute [local irreducible] indicatorCode System.indicator inSpan gateCode System.gate

theorem trimCode_eq (ha : D.Below D.n a) (i : J) (b : Bool) (q : ℚ) :
    (trimCode p (queryAt D D.n a) (own i) b q : ℝ) = D.trim a i b q := by
  rw [trimCode,h.shiftSlot_eq hb ha,trim]
  have z := h.nonslotCode_iff hc hb (below_sum ha (below_value hb i (!b)))
  by_cases yes : D.Nonslot (a + D.value i (!b))
  · rw [ite_eq_left (z.mpr yes),ite_eq_left yes]
  rw [ite_eq_right (z.not.mpr yes),ite_eq_right yes,Rat.cast_zero]

include hx hs hk
theorem wrapCode_eq {fuel : ℕ} (len : js.length ≤ fuel) (ha : D.Below D.n a)
    {f : Owner → ℚ} {g : J → ℝ} (agree : ∀ j, (f (own j) : ℝ) = g j) :
    (wrapCode fuel p k v d (js.map own) (queryAt D D.n a) f : ℝ) = D.wrap k x s js a g := by
  rw [wrapCode,wrap]
  by_cases low : D.Below k a
  · rw [ite_eq_left ((query_settled ha k).mpr low),ite_eq_left low,Rat.cast_mul,
      h.indicatorCode_eq hc hb hx k len,ind]
    have hit := h.inSpan_iff hc hb hx hs hk ha
    by_cases yes : a ∈ D.L x s k
    · rw [ite_eq_left (hit.mpr yes),ite_eq_left yes,Rat.cast_one]
    rw [ite_eq_right (hit.not.mpr yes),ite_eq_right yes,Rat.cast_zero]
  rw [ite_eq_right ((query_settled ha k).not.mpr low),ite_eq_right low,h.leadCode_eq hb ha]
  cases he : D.markedLead a with
  | none => simp
  | some i =>
    have ns := h.nonslotCode_iff hc hb ha
    have le : (i::js).length ≤ fuel+1 := Nat.succ_le_succ len
    simp only [ite_true]
    by_cases yes : D.Nonslot a
    · rw [ite_eq_left (ns.mpr yes),ite_eq_left yes,agree]
    rw [ite_eq_right (ns.not.mpr yes),ite_eq_right yes,Rat.cast_mul,Rat.cast_div,Rat.cast_one,
      Rat.cast_ofNat,← List.map_cons,h.indicatorCode_eq hc hb hx k le]

attribute [local irreducible] trimCode wrapCode System.trim System.wrap

theorem collapseCode_eq (depth : ℕ) {fuel : ℕ} (len : js.length ≤ fuel) (ha : D.Below D.n a) :
    (collapseCode depth fuel p k v d (js.map own) (queryAt D D.n a) : ℝ) =
      D.collapseThird k x s depth js a := by
  induction depth generalizing fuel js a with
  | zero =>
    rw [collapseCode,collapseThird]
    apply h.wrapCode_eq hc hb hx hs hk len ha
    intro i
    have le : (i::js).length ≤ fuel+1 := Nat.succ_le_succ len
    rw [Rat.cast_mul,h.gateCode_eq hc hb hx hs hk ha,← List.map_cons,
      h.indicatorCode_eq hc hb hx k le]
  | succ depth ih =>
    rw [collapseCode,collapseThird]
    apply h.wrapCode_eq hc hb hx hs hk len ha
    intro i
    have le : (i::js).length ≤ fuel+1 := Nat.succ_le_succ len
    simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_add,
      h.trimCode_eq hc hb ha,h.shiftSlot_eq hb ha,← List.map_cons,
      ih le (below_sum ha (below_value hb i true)),
      ih le (below_sum ha (below_value hb i false))]

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.collapseCode_eq
