import Reservations.ManuscriptSupport

/-!
# Funding the remaining four-slot rows

For an ordinary representation only positive claims need a test. For a
double representation one checks the actual child and upper-slot changes
only when at least one of them is negative. Their tests are against the
unused funds of the corresponding donor slots.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 1200000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
    {Z : D.Family} {N : J → Totals} (v : Reimbursements Z N)

theorem reimbursed_floor (reg : D.Regular) (hh : D.Distinct)
    (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    D.floorCharge j b x s ≤ reimbursed v j b x s := by
  by_cases he : x (D.mark j) = 0
  · have h := ((reimbursement_size v reg hh 0).range j b x s).1
    have eq : D.floorCharge j b x s = -1/6 := by
      simp only [floorCharge,symbol,digit,he,zero_ne_one,ite_false]
      split_ifs <;> norm_num [fundedFloor,floorOf,Signed.Table.d,unit]
    exact eq.le.trans h
  · rw [reimbursed,inactive_revise _ _ _ he]
    exact floor_fee _ _ _ _ _ _

def excessSlot (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  reimbursed v j b x s - D.floorCharge j b x s

def changedSlot (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  reimbursed v j b x s - booked Z j b x s

def DonorSupport : Prop :=
  ∀ (x : Mask A) (s : J → Bool) j i k b c,
  x (D.mark j) = 0 → D.ht k < D.ht i →
  D.mark j = D.value i b + D.value k c →
  D.preferred x s (D.value i b) = D.preferred x s (D.value k c) →
  if D.Double j then
    ((v j).payment x s < 0 ∨ changedSlot v i b x s < 0) →
    0 ≤ (v j).payment x s + changedSlot v i b x s + excessSlot v k c x s
  else
    0 < (v j).claim x s → (v j).claim x s ≤ excessSlot v i b x s + excessSlot v k c x s

theorem DonorSupport.four {v : Reimbursements Z N} (h : DonorSupport v)
    (reg : D.Regular) (hh : D.Distinct) (rest : D.ChildRestriction) :
    D.FourSlots (reimbursed v) := by
  intro x s j i k b c act hk eq same
  have base := floor_raw Z hh rest act hk eq same
  have source := h x s j i k b c act hk eq same
  have first := reimbursed_floor v reg hh i b x s
  have second := reimbursed_floor v reg hh k c x s
  rw [reimbursed_change v act]
  by_cases hd : D.Double j
  · rw [ite_eq_left hd] at source base
    by_cases he : (v j).payment x s < 0 ∨ changedSlot v i b x s < 0
    · have hp := source he
      unfold changedSlot excessSlot at hp
      linarith only [hp,base]
    · push Not at he
      unfold changedSlot at he
      linarith only [base,he.1,he.2,second]
  · rw [ite_eq_right hd] at source base
    have relief := (v j).relief reg hh x s act
    by_cases he : 0 < (v j).claim x s
    · have hp := source he
      unfold excessSlot at hp
      linarith only [hp,base,relief]
    · linarith only [he,base,relief,first,second]

def Transfers.of_support (reg : D.Regular) (hh : D.Distinct) (rest : D.ChildRestriction)
    (cover : RebateSupport v) (support : DonorSupport v) : Transfers Z N where
  source := v
  cuts := ShortPanelCuts.of_all
    ⟨cover.mixed reg hh,support.four reg hh rest,cover.five reg hh⟩

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Transfers.of_support
