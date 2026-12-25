import CloudThirdCodeUpper
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Products of a bounded list of mask tests -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false

def windowCode : ℕ → Book → ℕ → Bits → List Owner → Bits → ℚ
  | 0,p,k,v,_,a => upperCode 40 p k v a 1
  | d+1,p,k,v,js,a => if js.isEmpty then upperCode 40 p k v a 1 else
    let u := markWord p.1.1 (js.headD default)
    (windowCode d p k v js.tail a + windowCode d p k v js.tail (xorBits p.1.1 a u))/2

def indicatorCode (fuel : ℕ) (p : Book) (k : ℕ) (v : Bits) (js : List Owner) :=
  windowCode fuel p k v js []

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}
    {a : A} {x : Mask A} {v : Bits} {js : List J}
namespace Reads
variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i)) (hx : CorrectMask D p v x)
include h hc hb hx
attribute [local irreducible] upperCode System.upper

theorem windowCode_eq (k : ℕ) {fuel : ℕ} (len : js.length ≤ fuel) (ha : D.Below D.n a) :
    (windowCode fuel p k v (js.map own) (queryAt D D.n a) : ℝ) = D.window k x js a := by
  induction fuel generalizing js a with
  | zero =>
    have : js = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)
    subst js
    rw [windowCode,window,h.upperCode_eq hc hb hx 40 k ha,Rat.cast_one]
  | succ d ih =>
    cases js with
    | nil => simp only [windowCode,List.map_nil,List.isEmpty_nil,ite_true,window,
        h.upperCode_eq hc hb hx 40 k ha,Rat.cast_one]
    | cons i js =>
      have le := Nat.le_of_succ_le_succ (show js.length+1 ≤ d+1 from len)
      have eq : xorBits p.1.1 (queryAt D D.n a) (markWord p.1.1 (own i)) =
          queryAt D D.n (a+D.mark i) := by
        rw [h.markWord_eq hb,h.width,query_sum ha (D.mark_below _)]
      simp only [windowCode,List.map_cons,List.isEmpty_cons,Bool.false_eq_true,ite_false,
        List.headD_cons,List.tail_cons,eq,window,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,
        ih le ha,ih le (below_sum ha (D.mark_below i))]

theorem indicatorCode_eq (k : ℕ) {fuel : ℕ} (len : js.length ≤ fuel) :
    (indicatorCode fuel p k v (js.map own) : ℝ) = D.indicator k x js := by
  have z : queryAt D D.n 0 = [] := by simp [queryAt]
  rw [indicatorCode,indicator,← z]
  exact h.windowCode_eq hc hb hx k len (by simp [Below])
end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.indicatorCode_eq
