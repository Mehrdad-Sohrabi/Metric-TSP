import Reservations.PaperRebateSize

/-!
# The remaining short-row checks for the selective comparison in §13

All payments in the tests below use one coefficient vector. The bounds
on individual slots, the unchanged four-slot tests, and the tests
covered by the individual lower bounds are proved here. The actual
order supplies the restriction on children when invoking the lemma.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Classical
set_option maxHeartbeats 1250000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- The strongest lower bound from the active, retained and absent cases. -/
def slotMinimum (D : System I J A) (x : Mask A) (i : J) (b : Bool) : ℝ :=
  if x (D.mark i) = 0 then -1/6 else if x (D.value i b) = 0 then 2/3 else 3/2

theorem Size.slot_minimum {y : Payments J A} (hy : D.Size y)
    (x : Mask A) (s : J → Bool) (i : J) (b : Bool) :
    D.slotMinimum x i b ≤ y i b x s := by
  rw [slotMinimum]
  split
  · exact (hy.range _ _ _ _).1
  rename_i h
  split
  · exact hy.retained _ _ _ _ h
  rename_i g
  exact (hy.absent _ _ _ _ h g).symm.le

structure ShortPanelCuts (Z : D.Family) (y : Payments J A) : Prop where
  mixed : ∀ (x : Mask A) (s : J → Bool) j i b a, x (D.mark j) = 0 →
    D.Ordinary a → ¬ D.slotRow a → D.mark j = D.value i b + a →
    x (D.mark i) = 0 → x (D.value i b) = 0 → s i = b →
    y j true x s + y j false x s < 1/12 →
    -1/12 ≤ y j true x s + y j false x s + y i b x s
  four : ∀ (x : Mask A) (s : J → Bool) j i k b c, x (D.mark j) = 0 →
    D.ht k < D.ht i → D.mark j = D.value i b + D.value k c →
    D.preferred x s (D.value i b) = D.preferred x s (D.value k c) →
    y j true x s + y j false x s + D.slotMinimum x i b + D.slotMinimum x k c < 1 →
    y j true x s + y j false x s + y i b x s + y k c x s <
      booked Z j true x s + booked Z j false x s + booked Z i b x s + booked Z k c x s →
    1 ≤ y j true x s + y j false x s + y i b x s + y k c x s
  five : ∀ (x : Mask A) (s : J → Bool) j i k l b c e, x (D.mark j) = 0 →
    D.value i b ≠ D.value k c → D.value i b ≠ D.value l e → D.value k c ≠ D.value l e →
    D.mark j = D.value i b + (D.value k c + D.value l e) →
    x (D.mark i) = 0 → x (D.mark k) = 0 → x (D.mark l) = 0 →
    Even (pop (decide (s i = b)) + pop (decide (s k = c)) + pop (decide (s l = e))) →
    y j true x s + y j false x s < 1/2 →
    0 ≤ y j true x s + y j false x s + y i b x s + y k c x s + y l e x s

theorem ShortPanelCuts.complete {Z : D.Family} {y : Payments J A}
    (h : ShortPanelCuts Z y) (bound : D.Size y) (hh : D.Distinct) (rest : D.ChildRestriction) :
    D.FourMixed y ∧ D.FourSlots y ∧ D.FiveSlots y := by
  refine ⟨?_,?_,?_⟩
  · intro x s j i b a act ha ns eq hi hx hb
    by_cases low : y j true x s + y j false x s < 1/12
    · exact h.mixed x s j i b a act ha ns eq hi hx hb low
    linarith only [low,(bound.range i b x s).1]
  · intro x s j i k b c act hk eq same
    by_cases low : y j true x s + y j false x s + D.slotMinimum x i b + D.slotMinimum x k c < 1
    · apply le_of_not_gt
      intro fail
      have old := four_booked Z hh rest x s j i k b c act hk eq same
      exact fail.not_ge (h.four x s j i k b c act hk eq same low (fail.trans_le old))
    exact (le_of_not_gt low).trans (add_le_add
      (add_le_add le_rfl (bound.slot_minimum x s i b)) (bound.slot_minimum x s k c))
  · intro x s j i k l b c e act ab ac bc eq hi hk hl sign
    by_cases low : y j true x s + y j false x s < 1/2
    · exact h.five x s j i k l b c e act ab ac bc eq hi hk hl sign low
    linarith only [low,(bound.range i b x s).1,(bound.range k c x s).1,(bound.range l e x s).1]

theorem ShortPanelCuts.of_all {Z : D.Family} {y : Payments J A}
    (h : D.FourMixed y ∧ D.FourSlots y ∧ D.FiveSlots y) : ShortPanelCuts Z y where
  mixed x s j i b a act ha ns eq hi hx hb _ := h.1 x s j i b a act ha ns eq hi hx hb
  four x s j i k b c act hk eq same _ _ := h.2.1 x s j i k b c act hk eq same
  five x s j i k l b c e act ab ac bc eq hi hk hl sign _ :=
    h.2.2 x s j i k l b c e act ab ac bc eq hi hk hl sign

variable [Fintype J] {Z : D.Family} {N : J → Totals}

theorem reimbursement_cuts_iff (v : ∀ j, Reimbursement (Z j) (N j))
    (reg : D.Regular) (hh : D.Distinct) (rest : D.ChildRestriction) :
    PanelCuts Z (fun j => (v j).shift) ↔
      ShortPanelCuts Z (revise Z 0 (fun j => (v j).shift)) := by
  rw [panelCuts_iff]
  exact ⟨fun h => ShortPanelCuts.of_all h.2,fun h =>
    ⟨reimbursement_range v reg hh 0,h.complete (reimbursement_size v reg hh 0) hh rest⟩⟩

structure Transfers (Z : D.Family) (N : J → Totals) where
  source : ∀ j, Reimbursement (Z j) (N j)
  cuts : ShortPanelCuts Z (revise Z 0 (fun j => (source j).shift))

def Transfers.panels (T : Transfers Z N)
    (reg : D.Regular) (hh : D.Distinct) (rest : D.ChildRestriction) : SelectiveScan.Panels Z N where
  shifts j := (T.source j).shift
  means j := (T.source j).limits reg hh
  cuts := (reimbursement_cuts_iff T.source reg hh rest).mpr T.cuts

end Reservations.Selection.System
#print axioms Reservations.Selection.System.reimbursement_cuts_iff
#print axioms Reservations.Selection.System.Transfers.panels
