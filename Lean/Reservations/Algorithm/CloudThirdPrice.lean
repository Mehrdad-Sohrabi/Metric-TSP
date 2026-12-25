import CloudThirdRun
import CloudThirdCodeHint
import CloudThirdCodeCollapse
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Rational evaluation of the one-sided owner loss, directly on a
book and a pair of finite bit lists. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false

def itemCode (p : Book) (k : ℕ) (v a : Bits) (w : ℚ) :=
  (upperCode 40 p k v a (0-w) - 7*w)/12

def positivePart (r : ℚ) := if decide (r < 0) then 0 else r

def missedCode (n : ℕ) (v a : Bits) : ℚ := if eval n v a then 0 else 1

def paidCode (p : Book) (k : ℕ) (v d a : Bits) : ℚ := if inSpan p k v d a then 1 else 0

def costCode (p : Book) (k : ℕ) (v d a : Bits) :=
  missedCode p.1.1 v a * paidCode p k v d a

def chargeCode (p : Book) (o : Owner) :=
  (1-biasCode p o)*(positivePart o.2.1.2.2 + positivePart o.2.2.2.2)/4

def actualCode (p : Book) (k : ℕ) (v d : Bits) (o : Owner) :=
  o.1.2 * costCode p k v d (markWord p.1.1 o) +
  positivePart o.2.1.2.2 * costCode p k v d (slotWord o true) +
  positivePart o.2.2.2.2 * costCode p k v d (slotWord o false)

def clearCode (p : Book) (k : ℕ) (v d : Bits) (o : Owner) : ℚ :=
  if !(inSpan p k v d (markWord p.1.1 o)) && clearPolicy p (clearRun p v d k) o false then 1 else 0

def middleCode (p : Book) (k : ℕ) (v d : Bits) (o : Owner) :=
  missedCode p.1.1 v (markWord p.1.1 o) *
    (o.1.2*paidCode p k v d (markWord p.1.1 o) + chargeCode p o * clearCode p k v d o)

def factorCode (h : AdviceCode) : ℚ := if h.1 then 11/10 else 1

def rebateCode (p : Book) (k : ℕ) (v d : Bits) (h : AdviceCode) : ℚ :=
  let a := markWord p.1.1 h.2.1
  if h.1 && settled k a then
    ((748896/10000000+251104/1000000)*missedCode p.1.1 v a - 251104/1000000) *
      paidCode p k v d (slotWord h.2.2.1 h.2.2.2)
  else 0

def earlyCode (p : Book) (k : ℕ) (v d : Bits) (o : Owner) :=
  let c := chargeCode p o
  let h := hintCode p o
  c * indicatorCode 1 p k v [o] +
    positivePart (o.1.2 - 2 * factorCode h * c) *
      collapseCode 3 1 p k v d [o] (markWord p.1.1 o) +
    c * rebateCode p k v d h

def jointCode (p : Book) (k : ℕ) (v d : Bits) (o : Owner) :=
  if settled k (slotWord o true) then actualCode p k v d o
  else if settled k (markWord p.1.1 o) then middleCode p k v d o
  else earlyCode p k v d o

def ownerCode (p : Book) (k : ℕ) (v d : Bits) (o : Owner) :=
  itemCode p k v (markWord p.1.1 o) o.1.2 +
  itemCode p k v (slotWord o true) o.2.1.2.2 +
  itemCode p k v (slotWord o false) o.2.2.2.2 +
  2/3 * jointCode p k v d o

def looseCode (p : Book) (k : ℕ) (v : Bits) (i : Row) :=
  itemCode p k v i.2.1 (if nonslotCode p i.2.1 then i.2.2 else 0)

def rateThird : Rater := fun p k z =>
  (p.2.1.1.map (looseCode p k z.1)).sum +
  (p.2.1.2.map (ownerCode p k z.1 z.2)).sum

def thirdTrials := runWith rateThird

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {u : I → ℝ} {r t w : J → ℝ}
    {row : I → Row} {own : J → Owner}
variable {a : A} {v d : Bits} {x : Mask A} {s : J → Bool} {k : ℕ}

attribute [local irreducible] upper upperCode indicatorCode System.indicator collapseCode
    collapseThird inSpan gateCode System.gate

theorem positivePart_eq (r : ℚ) : (positivePart r : ℝ) = max (r:ℝ) 0 := by
  unfold positivePart
  simp only [decide_eq_true_eq]
  split
  next h => rw [Rat.cast_zero,max_eq_right (Rat.cast_nonpos.mpr h.le)]
  next h => rw [max_eq_left (Rat.cast_nonneg.mpr (le_of_not_gt h))]

theorem factorCode_eq (h : Hint J) : (factorCode (encodeHint own h) : ℝ) = System.factor h := by
  rcases h with _|⟨i,l,b⟩ <;> norm_num [factorCode,System.factor,encodeHint]

theorem CorrectMask.missedCode_eq (hx : CorrectMask D p v x) (ha : D.Below D.n a) :
    (missedCode p.1.1 v (queryAt D D.n a) : ℝ) = miss a x := by
  rcases binary (x a) with he|he <;> simp [missedCode,hx _ ha,miss,ind,he]

namespace Reads
variable (h : Reads p D e B edge (D.ordinary u r t) w row own) (hc : D.Coordinates)
    (hb : ∀ i, D.Below D.n (D.raw i)) (hx : CorrectMask D p v x)
    (hs : ∀ j, d.contains (own j).1.1 = s j) (hk : k ≤ D.n)
include h hc hb hx

theorem itemCode_eq (k : ℕ) (ha : D.Below D.n a) (c : ℚ) :
    (itemCode p k v (queryAt D D.n a) c : ℝ) = D.itemCost k x a c := by
  rw [itemCode,itemCost,Rat.cast_div,Rat.cast_sub,h.upperCode_eq hc hb hx 40 k ha]
  push_cast
  simp

include hs hk
theorem paidCode_eq (ha : D.Below D.n a) :
    (paidCode p k v d (queryAt D D.n a) : ℝ) = ind (a ∈ D.L x s k) := by
  simp only [paidCode,ind,h.inSpan_iff hc hb hx hs hk ha]
  split_ifs <;> norm_num

theorem costCode_eq (ha : D.Below D.n a) :
    (costCode p k v d (queryAt D D.n a) : ℝ) = D.rowLoss k x s a := by
  rw [costCode,Rat.cast_mul,hx.missedCode_eq ha,h.paidCode_eq hc hb hx hs hk ha,rowLoss]

theorem clearCode_eq (j : J) : (clearCode p k v d (own j) : ℝ) = D.acceptedNow k x s j := by
  have form (i : I) : eval p.1.1 v (row i).2.1 = true ↔ x (D.raw i) = 1 := by
    rw [h.form,query]; exact hx _ (hb i)
  have e := h.clearPolicy_eq hc hb (h.clearRun_spec hc hb form hs k) (separated_run D x s k) j false
  simp only [clearCode,h.markWord_eq hb,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      h.inSpan_iff hc hb hx hs hk (D.mark_below j),e,acceptedNow,ind]
  split
  next hyes => rw [Rat.cast_one,ite_eq_left (show D.Clear j (D.run x s k) from hyes)]
  next hno => rw [Rat.cast_zero,ite_eq_right (show ¬ D.Clear j (D.run x s k) from hno)]

theorem rebateCode_eq (z : Hint J) :
    (rebateCode p k v d (encodeHint own z) : ℝ) = D.rebate k x s z := by
  rcases z with _|⟨i,l,b⟩
  · simp [rebateCode,rebate,encodeHint]
  simp only [rebateCode,rebate,encodeHint,h.markWord_eq hb,h.slotWord_eq,Bool.true_and,
    query_settled (D.mark_below i)]
  split
  · rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_mul,hx.missedCode_eq (D.mark_below i),
      h.paidCode_eq hc hb hx hs hk (D.value_below l b)]
    norm_num [creditRate,α,β,q]
  exact Rat.cast_zero
end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.rebateCode_eq
