import Reservations.ManuscriptTransfers
import Reservations.Coverage

/-!
# Available funds on the detached reimbursement panels

The active total is the booked total plus the actual change. An owner
can spend a full unit on a protected panel and at least its requested
amount elsewhere. In particular these statements need no estimate for
the savings or collapse probabilities of the selection pass.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 1200000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
    {j : J} {p : D.Profile j} {n : Totals} {x : Mask A} {s : J → Bool}
    {Z : D.Family} {N : J → Totals}

abbrev Reimbursements (Z : D.Family) (N : J → Totals) := ∀ j, Reimbursement (Z j) (N j)

def reimbursed (v : Reimbursements Z N) := revise Z 0 (fun j => (v j).shift)

def Reimbursement.payment (v : Reimbursement p n) (x : Mask A) (s : J → Bool) :=
  v.cost true x s + v.cost false x s

def Reimbursement.claim : Reimbursement p n → Draw J A
  | .single a _ => fun x s => (5/6)*(a.excessC x s+a.excessB x s)
  | .child a => fun x s => (5/6)*a.saving x s
  | _ => fun _ _ => 0

theorem Reimbursement.relief (v : Reimbursement p n) (reg : D.Regular) (hh : D.Distinct)
    (x : Mask A) (s : J → Bool) (act : x (D.mark j) = 0) :
    -(v.claim x s) ≤ v.payment x s := by
  have pair : v.payment x s = v.cost (!s j) x s + v.cost (s j) x s := by
    unfold payment
    cases s j <;> first | rfl | exact add_comm _ _
  rw [pair]
  let C := decide (x (D.value j true) = 0)
  have sign : v.payment x s =
      v.inc (!s j) C false x s + v.inc (s j) C true x s := by
    rw [pair]
    unfold cost
    rw [active_bit (!s j) true act,active_bit (s j) true act]
    simp [C]
  rw [← pair,sign]
  cases v with
  | zero a =>
    simp only [claim,inc,ZeroSources.shift]
    linarith only [a.pointwise reg hh (!s j) C x s,a.range x s]
  | plain _ => simp [claim,inc]
  | child a =>
    cases C <;> simp only [claim,inc,ChildRebate.shift] <;>
      linarith only [a.costRange x s,a.savingRange x s]
  | single a _ =>
    have low (c : Bool) : 0 ≤ a.raise (!s j) c x s :=
      (a.need_range c x s).1.trans (a.raise_limits reg hh (!s j) c x s).1
    have eb := (a.rangeB x s).1
    have ec := (a.rangeC x s).1
    cases C <;> simp only [claim,inc,SingleRebate.inc,Bool.false_eq_true,ite_false,ite_true]
    · linarith only [low false,(a.rebateB_limits (!s j) false x s).2,
        (a.rebateC_limits (s j) false x s).2]
    · linarith only [low true,(a.rebateB_limits (!s j) true x s).2,
        (a.rebateC_limits (!s j) true x s).2]


theorem reimbursed_change (v : Reimbursements Z N) (act : x (D.mark j) = 0) :
    reimbursed v j true x s + reimbursed v j false x s =
      booked Z j true x s + booked Z j false x s + (v j).payment x s := by
  simp only [reimbursed,active_reimbursed v _ j _ s act,rawPayment,act,ne_eq,not_true_eq_false,
     false_and,ite_false,Reimbursement.payment]
  ring

theorem Reimbursement.charge_bound (a : Reimbursement p n) (x : Mask A) (s : J → Bool)
    (h : p.protectedAt x s) (hc : 0 < a.claim x s) :
    a.claim x s ≤ 5/6 ∧ number p.code = 100 ∧
      ((p.item x s).key = 55 ∨ (p.item x s).key = 33) := by
  cases a with
  | zero a => simp [claim] at hc
  | plain _ => simp [claim] at hc
  | single a _ =>
    have he := a.rangeB x s
    have hf := a.rangeC x s
    refine ⟨?_,a.layout,?_⟩
    · unfold claim
      by_cases h : (p.item x s).key = 55
      · norm_num [Profile.event,ind,h] at he hf
        linarith
      · simp [Profile.event,ind,h] at hf
        have hx : a.excessB x s ≤ 1 := he.2.trans (ind_le_one _)
        linarith
    · by_contra! ne
      simp [Profile.event,ind,ne.1,ne.2] at he hf
      unfold claim at hc
      linarith
  | child a =>
    have he := a.savingRange x s
    have hn : (p.item x s).key = 5565 ∨ (p.item x s).key = 6555 := by
      by_contra! ne
      simp [Profile.jointC,Profile.event,ind,ne.1,ne.2] at he
      unfold claim at hc
      linarith
    have hl : 300 ≤ number p.code := by have ho := a.layout; omega
    unfold Profile.protectedAt protectedPair at h
    have hx := (h.resolve_left (by rintro ⟨h,_⟩; omega)).2
    rcases hn with k|k <;> rw [k] at hx <;> exact (by contradiction)

theorem reimbursed_cover (v : Reimbursements Z N) (reg : D.Regular)
    (hh : D.Distinct) (act : x (D.mark j) = 0) (h : (Z j).protectedAt x s) :
    1/2 ≤ reimbursed v j true x s + reimbursed v j false x s := by
  rw [reimbursed_change v act]
  have test := (Z j).price_cell true s act
  have he := (v j).relief reg hh x s act
  by_cases hc : 0 < (v j).claim x s
  · obtain ⟨hu,hl,hk⟩ := (v j).charge_bound x s h hc
    have hp := pair_min Z act _ (surplus_cell test hl hk)
    norm_num [unit,Signed.Table.d] at hp
    linarith only [hu,he,hp]
  · have hp := pair_min Z act _ (protected_cell test h)
    norm_num [unit,Signed.Table.d] at hp
    linarith only [he,hp,hc]

def Reimbursement.request : Reimbursement p n → Draw J A
  | .zero a => a.need
  | .single a _ => fun x s => a.need (decide (x (D.value j true) = 0)) x s
  | _ => fun _ _ => 0

def Reimbursement.available (a : Reimbursement p n) (x : Mask A) (s : J → Bool) :=
  if p.protectedAt x s then (1:ℝ) else a.request x s

theorem Reimbursement.available_bounds (a : Reimbursement p n) (x : Mask A) (s : J → Bool) :
    0 ≤ a.available x s ∧ a.available x s ≤ 1 := by
  unfold available
  split
  · norm_num
  cases a with
  | zero t => exact t.range _ _
  | single t _ =>
    have hr := t.need_range (decide (x (D.value j true) = 0)) x s
    exact ⟨hr.1,hr.2.trans (ind_le_one _)⟩
  | child t => norm_num [request]
  | plain _ => norm_num [request]

theorem Reimbursement.obligation (a : Reimbursement p n) (reg : D.Regular) (hh : D.Distinct)
    (act : x (D.mark j) = 0) (unpaid : ¬p.protectedAt x s)
    (early : number p.code ≤ 100) :
    (5/6)*a.request x s ≤ a.payment x s := by
  let C := decide (x (D.value j true) = 0)
  have he : a.payment x s = a.inc (!s j) C false x s + a.inc (s j) C true x s := by
    have pair : a.payment x s = a.cost (!s j) x s + a.cost (s j) x s := by
      unfold payment
      cases s j <;> first | rfl | exact add_comm _ _
    rw [pair]
    unfold cost
    rw [active_bit (!s j) true act,active_bit (s j) true act]
    simp [C]
  rw [he]
  cases a with
  | child t => have hx := t.layout; omega
  | plain hi => omega
  | zero t =>
    simp only [inc,request,ZeroSources.shift,add_zero]
    linarith only [(t.pointwise reg hh (!s j) C x s).1]
  | single t _ =>
    have ne : (p.item x s).key ≠ 33 ∧ (p.item x s).key ≠ 55 := by
      constructor <;> intro e <;> apply unpaid <;>
        unfold Profile.protectedAt <;> rw [e,t.layout] <;> left <;> decide
    have b0 (b C) : t.rebateB b C x s = 0 := by
      have h := t.rebateB_limits b C x s
      have k := t.rangeB x s
      simp [Profile.event,ind,ne.1] at k
      linarith
    have c0 (b C) : t.rebateC b C x s = 0 := by
      have h := t.rebateC_limits b C x s
      have k := t.rangeC x s
      simp [Profile.event,ind,ne.2] at k
      linarith
    change 5/6*t.need C x s ≤ _
    have h := (t.raise_limits reg hh (!s j) C x s).1
    simp [inc,SingleRebate.inc,b0,c0,Profile.event,ind,ne.2]
    linarith only [h]

theorem reimbursed_available (v : Reimbursements Z N) (reg : D.Regular)
    (hh : D.Distinct) (j : J) (x : Mask A) (s : J → Bool) (act : x (D.mark j) = 0) :
    -1/3 + 5/6*(v j).available x s ≤ reimbursed v j true x s + reimbursed v j false x s := by
  unfold Reimbursement.available
  split
  next h => linarith only [reimbursed_cover v reg hh act h]
  next h =>
    by_cases lo : number (Z j).code ≤ 100
    · rw [reimbursed_change v act]
      have low (b) : -1/6 ≤ booked Z j b x s := by
        have hz := ((size_raw Z (fun _ _ => 0)).range j b x s).1
        simpa [rawPayment] using hz
      linarith only [low false,low true,(v j).obligation reg hh act h lo]
    · have he : (v j).request x s = 0 := by
        cases v j with
        | zero t => have hl := t.layout; omega
        | single t _ => have hl := t.layout; omega
        | child _ => rfl
        | plain _ => rfl
      rw [he]
      have hf := reimbursement_size v reg hh 0
      unfold reimbursed
      linarith only [(hf.range j true x s).1,(hf.range j false x s).1]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.reimbursed_available
