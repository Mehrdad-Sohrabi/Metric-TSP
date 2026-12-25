import Reservations.TransferTight
import Reservations.PaperSourceOverlap

/-!
# Floors of the interpolated union payments on both states

Overlap between the assigned tickets gives the 15/32 cap. When
there is only one owner among the tickets the cost is at most 1/4.
These give unconditional interpolation floors 1/17 and 1/3.
-/

noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j M t : J}
    {w : OwnerPlan Z} {a : Tickets D}

def TicketNeed (w : OwnerPlan Z) (a : Tickets D) : Prop :=
  ∀ k, unmarked D k → w.zeroNeed k = a.demand k

theorem Allocation.tickets {u : Allocation Z} {N : J → Totals} (reg : D.Regular) (hh : D.Distinct)
    (pay : u.Budget a N) : TicketNeed (u.plan a reg hh pay) a := by
  intro k un
  change u.due a k = _
  funext x s
  rw [due,ite_eq_left un]

variable (reg : D.Regular) (hh : D.Distinct) (hw : NeedsReadable w)
    (ha : AssignedSingletons w) (ht : TicketNeed w a)
    {k : J} (un : unmarked D k) (b C : Bool)

include reg hh ht un in
theorem ticket_stage :
    D.stageMean k b C false (w.zeroNeed k) = D.chargeMean k (a.demand k) := by
  rw [ht k un]
  exact stage_charge (early_of_readable ((a.read reg hh un).mono (top_le reg hh k))) b C

include reg hh ht un ha in
theorem ticket_cap : D.stageMean k b C false (w.zeroNeed k) ≤ 15/32 := by
  rw [ticket_stage reg hh ht un b C,← ticket_stage reg hh ht un b true]
  exact assigned_small reg hh Z w ha (D.height_top reg (hh.nz k)) un b

include reg hh ht un in
theorem unique_ticket_cap (low : D.ht M < D.ht k)
    (only : ∀ r ∈ a.picks k, r.1 = M) :
    D.stageMean k b C false (w.zeroNeed k) ≤ 1/4 := by
  rw [ticket_stage reg hh ht un b C]
  have price (x : Mask A) (s : J → Bool) :
      a.demand k x s ≤ D.singleCharge M true x s + D.singleCharge M false x s := by
    rw [Tickets.demand,ind]
    split
    next hit =>
      obtain ⟨_,⟨i,d⟩,mem,z,p,c⟩ := hit
      have eq : i = M := only (i,d) mem
      subst i
      change s M = d at c
      change x (D.mark M) = 0 at z
      change x (D.value M d) = 0 at p
      cases d <;> simp [singleCharge,miss,ind,z,p,c]
    exact add_nonneg (D.single_range _ _ _ _).1 (D.single_range _ _ _ _).1
  refine (D.charge_mono k price).trans ?_
  rw [D.charge_add,D.single_mean hh reg low,D.single_mean hh reg low]
  norm_num

include reg hh ht un hw in
theorem ticket_price (lt : D.ht k < D.ht j)
    {x : Mask A} {s : J → Bool} (act : x (D.mark k) = 0) (neg : s k ≠ b)
    (c : ℝ) (cap : ∀ C, D.stageMean k b C false (w.zeroNeed k) ≤ c)
    (small : c ≤ 1/2) :
    (1/2 - c)/(1 - c) ≤ w.src j k b x s ∧
    (∀ r ∈ a.picks k, D.PositiveC x s r.1 r.2 → 1 ≤ w.src j k b x s) := by
  let st := decide (x (D.value k b) = 0)
  have fe := src_ge_fee_zero reg hh Z w hw b st lt (empty_code reg hh un) act rfl neg
  unfold extendFee at fe
  rw [stage_one reg hh (Z k) b st] at fe
  dsimp only at fe
  constructor
  · have lo := cap st
    have ht' : (1/2-c)/(1-c) ≤ (1/2 - D.stageMean k b st false (w.zeroNeed k)) /
        (1 - D.stageMean k b st false (w.zeroNeed k)) := by
      rw [div_le_div_iff₀ (by linarith only [small]) (by linarith only [small,lo])]
      linarith only [lo]
    have a1 : (1/2-c)/(1-c) ≤ 1 := by
      rw [div_le_iff₀ (by linarith only [small])]
      linarith
    have hr := w.zeroRange k x s
    have h := mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr hr.2)
    have h' := mul_le_mul_of_nonneg_left a1 hr.1
    linarith only [h,h',fe]
  · intro r mem hit
    have eq : w.zeroNeed k x s = 1 := by
      rw [ht k un,Tickets.demand]
      exact ind_oneP ⟨act,r,mem,hit⟩
    simpa only [eq,sub_self,zero_mul,mul_zero,add_zero] using fe
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.ticket_price
