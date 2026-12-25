import Reservations.TransferDemands
import Reservations.TransferCategory

/-!
# Applying the event allocations to the slot reimbursement plan

The unmarked budget, the four types of shortened circuit, and the
orientation and deletion counts are proved here for the actual plan.
The numeric inputs are conditional means at marked vertices.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Signed.Table Classical
set_option maxHeartbeats 1500000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {x : Mask A} {s : J → Bool}
    {j : J} {b : Bool} {N : J → Totals}

namespace Allocation
variable (u : Allocation Z) (a : Tickets D)

theorem due_eligible (reg : D.Regular) (hh : D.Distinct) (h : number (Z j).code = 100) :
    u.due a j x s ≤ (Z j).eligible x s := by
  by_cases key : identical ((Z j).item x s).key = true
  · have mk : ¬unmarked D j := by
      intro v
      have z : number (Z j).code = 0 := empty_code reg hh v
      omega
    have paid := protected_of_identical (Z j) (.inl h) key
    rw [due,ite_eq_right mk,ite_eq_left paid]
    exact ind_nonneg _
  have one : (Z j).eligible x s = 1 := by simp [Profile.eligible,ind,key]
  rw [one]
  exact (u.due_limits a _ _ _).2

/-- Only positive shifts of marked owners require a mean proof. -/
structure Budget (N : J → Totals) : Prop where
  zero : ∀ j, ¬unmarked D j → ¬D.Represented (D.mark j) →
    ∀ b C, D.stageMean j b C false (u.due a j) ≤ 1/2
  one : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    ∀ b C, D.stageMean j b C false (u.due a j) ≤ (N j).refill C

variable {u a} (reg : D.Regular) (hh : D.Distinct) (budget : u.Budget a N)

def plan (u : Allocation Z) (a : Tickets D) (reg : D.Regular) (hh : D.Distinct)
    (budget : u.Budget a N) : OwnerPlan Z where
  zeroNeed := u.due a
  zeroRange := u.due_limits a
  zeroBudget j no _ b C := by
    by_cases un : unmarked D j
    · have eq : u.due a j = a.demand j := by funext x s; rw [due,ite_eq_left un]
      rw [eq]
      exact a.budget reg hh un b C
    exact budget.zero j un no b C
  numbers := N
  need j _ := u.due a j
  needRange j q hz hp _ x s := by
    rw [← hz]
    exact ⟨(u.due_limits a j x s).1,u.due_eligible a reg hh (hz ▸ code_single q hp)⟩
  budget j q hz hp := budget.one j q hz hp

theorem plan_request (j : J) (x : Mask A) (s : J → Bool) :
    (u.plan a reg hh budget).request j x s = u.due a j x s := by
  rw [OwnerPlan.request]
  split
  · rfl
  next h0 =>
    split
    · rfl
    next h1 => exact (u.clear_high a reg hh h0 h1).symm

theorem assigned_singletons : AssignedSingletons (u.plan a reg hh budget) := by
  intro j m _ ht nm
  have eq := D.unique_top ht (D.height_top reg (hh.nz j))
  have un : unmarked D j := by
    intro i e
    exact nm i (e.trans eq.symm)
  refine ⟨a.picks j,a.cap _ un,fun r hr => (a.below _ un r hr).trans_eq eq.symm,
    fun t hits => ind (t = 0 ∧ ∃ r, hits r),by simp [ind],?_⟩
  intro x s
  change u.due a j x s = _
  rw [due,ite_eq_left un,Tickets.demand]
  apply ind_iff
  constructor
  · rintro ⟨h,r,hr,hp⟩
    exact ⟨h,⟨r,hr⟩,hp⟩
  rintro ⟨h,⟨r,hr⟩,hp⟩
  exact ⟨h,r,hr,hp⟩

theorem full_demand : FullRegimeNeed (u.plan a reg hh budget) := by
  intro k M b x s h0 top active test hit
  exact (u.due_limits a k x s).2.antisymm
    (u.get_full a reg hh ⟨h0,.inl ⟨active,M,b,top,test,hit⟩⟩)

theorem charged {v : Reimbursements Z N}
    (eq : ∀ j x s, (v j).request x s = u.due a j x s)
    (h : funded Z j b x s) (g : D.Regular) (d : D.Distinct) :
    1 ≤ slotGift v j b x s := by
  rw [slotGift]
  rcases h with h|⟨neg,gift⟩
  · exact le_max_of_le_left h
  rw [ite_eq_left (show number (Z j).code = 0 ∧ s j ≠ b from ⟨gift.1,neg⟩),eq]
  exact le_max_of_le_right (u.get_full a g d gift)

/-- A paid triple may be witnessed by any one slot, including the
type-zero negative increase in rule 2. -/
theorem requests_paid {v : Reimbursements Z N}
    (eq : ∀ j x s, (v j).request x s = u.due a j x s) (g : D.Regular) (d : D.Distinct) :
    GiftSupport v where
  single x s j i b z act ha ns rel pc off := by
    have paid : 1 ≤ u.due a j x s := by
      by_cases un : unmarked D j
      · exact u.get_ticket a un act pc (a.single j un i b z ha ns rel)
      exact u.get_main a un off (.inr (.inl ⟨act,i,b,z,ha,ns,rel,pc⟩))
    rw [eq]
    linarith only [paid,slotGift_nn v i b x s]
  pair x s j k i b aj ak rel pc oj ok := by
    rw [eq,eq]
    exact (u.pair_cost a g d ⟨aj,ak,rel,pc⟩ oj ok).trans
      (le_add_of_nonneg_right (slotGift_nn _ _ _ _ _))
  triple x s j i k l b c e act ik il kl rel hi hk hl sign off := by
    have nn := (u.due_limits a j x s).1
    have ni := slotGift_nn v i b x s
    have nk := slotGift_nn v k c x s
    have nl := slotGift_nn v l e x s
    rw [eq]
    by_cases bi : funded Z i b x s
    · linarith only [nn,nk,nl,charged eq bi g d]
    by_cases bk : funded Z k c x s
    · linarith only [nn,ni,nl,charged eq bk g d]
    by_cases bl : funded Z l e x s
    · linarith only [nn,ni,nk,charged eq bl g d]
    have unpaid : outstanding Z j x s := ⟨act,i,k,l,b,c,e,ik,il,kl,rel,hi,hk,hl,sign,bi,bk,bl⟩
    have mk : ¬unmarked D j := fun un => unmarked_no_triple g d un x s unpaid.event
    linarith only [ni,nk,nl,u.get_main a mk off (.inr (.inr unpaid))]

variable (m : MeanBounds (u.plan a reg hh budget)) (e : EarlyBounds (u.plan a reg hh budget))

theorem gifts : GiftSupport (statements (u.plan a reg hh budget) m e hh) := by
  apply requests_paid (u:=u) (a:=a) _ reg hh
  intro j x s
  exact (stmtP_request _ _ _ _ _ _ rfl x s).trans (plan_request reg hh budget j x s)

def transfers (rest : D.ChildRestriction) : Transfers Z N :=
  paidTransfers (statements (u.plan a reg hh budget) m e hh) reg hh rest
    (gifts reg hh budget m e) (donors _ m e hh reg)

end Allocation
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.Allocation.transfers
