import Reservations.ProposalNextSolePaid
import Reservations.ProposalNextSelected
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Low-site funds with both kinds of omission already reserved -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount HeadSite.Access
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 3300000
set_option maxRecDepth 7300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {U : Piece (n+1)} {Z : SiteRequests L}
local notation "𝒵" => fundedRequests L p q t l w

variable {T : Finset (Label (n+1))}

def siteReserve (L : D.Schedules hx) (i : Fin L.m) := paidOmission L i + openOmission L i

theorem revised_rest (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x) (i : Fin L.m) :
    Discount.rest rx W (revisedPrice rx H E a (supplement L rx)) i +
       L.price i * siteReserve L i ≤ caseBill rx H a W i := by
  by_cases ho : lowOpen L i
  case neg =>
    rw [siteReserve,openOmission,ite_eq_right (fun h => ho h.1.1),add_zero,
      Discount.rest,revised_closed H E a rx (supplement L rx) ho]
    exact paid_rest H E W hc hT ha full hp hq ht hl hw secondary positive i
  have hn : i ∉ activeSpokes L rx := fun he =>
    ho.1.not_ge (Incidence.paperPolicy.ordered'.trans (mem_filter.mp he).2.1.1)
  have h₁ : ¬lowPairUsed L i := fun h => assigned_closed h.2.2.1 h.2.2.2 ho
  have h₂ : ¬singleAssigned L i := fun h => assigned_closed h.2.2.1 h.2.2.2 ho
  rw [Discount.rest,ite_eq_right hn,siteReserve,paidOmission,ite_eq_right (fun h => h.2 ho),zero_add,
    caseBill,ite_eq_left ho.1,ite_eq_right h₁,ite_eq_right h₂,sub_add_eq_add_sub,← mul_add]
  split
  next hi => exact sub_le_sub (mul_le_mul_of_nonneg_left
    (by linarith only [revised_open_selected_paid H E ha full hq hw hi]) (sitePrice_nonneg L i)) le_rfl
  next hi =>
    rw [openOmission,ite_eq_right (fun h => hi h.1),add_zero]
    split
    next h => exact sub_le_sub (mul_le_mul_of_nonneg_left
      (by linarith only [revised_sole_open_paid H E ha full hq hw h]) (sitePrice_nonneg L i)) le_rfl
    next h =>
      have he : (y:ℝ) < largeEx L i := lt_of_not_ge fun hl => hi ⟨ho,hl⟩
      have hb : largeAssigned L i = true := Bool.eq_true_of_not_eq_false (fun e => h ⟨ho.1,he,e⟩)
      have hr : soleReverse L i := ⟨ho.1,he,ho.2.resolve_right (fun e => Bool.false_ne_true (e.symm.trans hb)),hb⟩
      exact sub_le_sub (mul_le_mul_of_nonneg_left (revised_reverse_price H E ha full hq hw hr) (sitePrice_nonneg L i)) le_rfl

end Reservations.Assembly
#print axioms Reservations.Assembly.revised_rest
