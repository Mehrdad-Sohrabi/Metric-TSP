import CloudThirdAmounts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Identification of the exact rational rates with the certified
conditional score. -/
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


variable {v d : Bits} {x : Mask A} {s : J → Bool} {k : ℕ}
attribute [local irreducible] upper upperCode indicatorCode System.indicator collapseCode
    collapseThird inSpan gateCode System.gate paidCode clearCode chargeCode rebateCode

namespace Reads
variable (h : Reads p D e B edge (D.ordinary u r t) w row own) (hh : D.Distinct)
    (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i)) (hu : D.UnmarkedSupport u)
    (hx : CorrectMask D p v x) (hs : ∀ j, d.contains (own j).1.1 = s j) (hk : k ≤ D.n)
include h hh hc hb hu hx hs hk

theorem actualCode_eq (j : J) :
    (actualCode p k v d (own j) : ℝ) = D.actualLoss k x s j (w j) (r j) (t j) := by
  rw [actualCode,Rat.cast_add,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_mul,
    h.mark,h.markWord_eq hb,h.slotWord_eq,h.slotWord_eq,positivePart_eq,positivePart_eq,
    h.left_amount hh hu,h.right_amount hh hu,h.costCode_eq hc hb hx hs hk (D.mark_below j),
    h.costCode_eq hc hb hx hs hk (D.value_below j true),
    h.costCode_eq hc hb hx hs hk (D.value_below j false),actualLoss]

theorem middleCode_eq (j : J) :
    (middleCode p k v d (own j) : ℝ) =
      D.middleLoss k x s j (w j) (D.slotCharge j (r j) (t j)) := by
  rw [middleCode,Rat.cast_mul,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,h.mark,
    h.markWord_eq hb,hx.missedCode_eq (D.mark_below j),h.chargeCode_eq hh hc hb hu,
    h.paidCode_eq hc hb hx hs hk (D.mark_below j),h.clearCode_eq hc hb hx hs hk,middleLoss,paid]

theorem earlyCode_eq (j : J) {z : Hint J} (hz : hintCode p (own j) = encodeHint own z) :
    (earlyCode p k v d (own j) : ℝ) =
      D.earlyLoss k x s j z (w j) (D.slotCharge j (r j) (t j)) := by
  have h₁ := h.indicatorCode_eq hc hb hx k (js:=[j]) (fuel:=1) le_rfl
  have h₂ := h.collapseCode_eq hc hb hx hs hk 3 (js:=[j]) (fuel:=1) le_rfl (D.mark_below j)
  simp only [List.map_cons,List.map_nil] at h₁ h₂
  simp only [earlyCode,hz,Rat.cast_add,Rat.cast_mul,positivePart_eq,Rat.cast_sub,
    h.markWord_eq hb,h₁,h₂,h.chargeCode_eq hh hc hb hu,h.rebateCode_eq hc hb hx hs hk,
    factorCode_eq,h.mark,earlyLoss,System.residual]
  norm_num

theorem jointCode_eq (j : J) {z : Hint J} (hz : hintCode p (own j) = encodeHint own z) :
    (jointCode p k v d (own j) : ℝ) = D.jointLoss k x s j z (w j) (r j) (t j) := by
  have he : D.Below k (D.value j true) ↔ D.ht j < k :=
    ⟨D.lower_top (D.top j true),fun hl m hm => (D.top j true).1 _ (hl.trans_le hm)⟩
  simp only [jointCode,h.slotWord_eq,h.markWord_eq hb,query_settled (D.value_below j true),
    he,query_settled (D.mark_below j),jointLoss]
  split
  · exact h.actualCode_eq hh hc hb hu hx hs hk j
  split
  · exact h.middleCode_eq hh hc hb hu hx hs hk j
  exact h.earlyCode_eq hh hc hb hu hx hs hk j hz

theorem ownerCode_eq (j : J) {z : Hint J} (hz : hintCode p (own j) = encodeHint own z) :
    (ownerCode p k v d (own j) : ℝ) = D.ownerCost k x s j z (w j) (r j) (t j) := by
  rw [ownerCode,Rat.cast_add,Rat.cast_add,Rat.cast_add,Rat.cast_mul,
    h.jointCode_eq hh hc hb hu hx hs hk j hz,h.markWord_eq hb,h.slotWord_eq,h.slotWord_eq,
    h.itemCode_eq hc hb hx k (D.mark_below j),h.itemCode_eq hc hb hx k (D.value_below j true),
    h.itemCode_eq hc hb hx k (D.value_below j false),h.mark,h.left_amount hh hu,h.right_amount hh hu,
    ownerCost]
  norm_num

omit hx hs hk in
theorem rateThird_spec : ∃ H, (∀ j, D.advised j (H j)) ∧ RatesThird D p own H u r t w rateThird := by
  choose H ha hz using h.hintCode_spec hc hb
  refine ⟨H,ha,?_⟩
  intro k hk z x s hx hs
  rw [rateThird,Rat.cast_add,(h.rows.map (looseCode p k z.1)).sum_eq,Finset.sum_map_toList,
    (h.owners.map (ownerCode p k z.1 z.2)).sum_eq,Finset.sum_map_toList,Rat.cast_sum,
    Rat.cast_sum,thirdCost]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => h.looseCode_eq hc hb hu hx k i)
    (sum_congr rfl fun j _ => h.ownerCode_eq hh hc hb hu hx hs hk j (hz j))

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.rateThird_spec
