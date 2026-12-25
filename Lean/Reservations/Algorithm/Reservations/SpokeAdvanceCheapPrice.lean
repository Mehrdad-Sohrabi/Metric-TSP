import Reservations.SpokeAdvanceCheapSupport
import Reservations.SpokeAdvanceEarlyPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! All positive diffuse rows have an available cheap contact. The extra
fixed credit covers the entire row, including removal of the previous
optional outgoing direction. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w
namespace Cheap
variable {T : Finset (Label (n+1))} {far : Fin L.m → ℝ}
open Discount.Cutoff

theorem cheapest_paid (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L far) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) (hw : WitnessDirections L w) (hi : CheapestSpread L i) :
    Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i +
        L.price i * siteReserve L i - 14.55 * shareAt W i + Cheap.due L i - take L i ≤
      18.55 * Early.funds L i := by
  have h := hi.primary
  have sh := cheapest_sharing h
  have hk : keepMate L i := ⟨L.U i,mem_insert_self ..,sh.2.1.1,sh.2.2.1 _⟩
  have hh := revised_primary_cheapest H E ha full hq hw h.1 h.2.1 hk h.2.2.1 h.2.2.2.1
  rw [cheapestDue,ite_eq_left h] at hh
  have hf : 0 ≤ componentFees L i := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hn : i ∉ activeSpokes L rx := fun hm =>
    h.1.1.1.not_ge (Incidence.paperPolicy.ordered'.trans (mem_filter.mp hm).2.1.1)
  have hr : siteReserve L i = 0 := by
    rw [siteReserve,paidOmission,ite_eq_right (fun g => g.2 h.1.1),
      openOmission,ite_eq_right (fun g => g.2.1 hk),zero_add]
  have hp := sitePrice_nonneg L i
  by_cases offered : support L i
  · rw [Cheap.due,ite_eq_left offered,take,ite_eq_left offered,hr,mul_zero,add_zero]
    have pay := fundedSupplement_rest rx H E far W i
    rw [Discount.rest,ite_eq_right hn,Discount.rest,ite_eq_right hn] at pay
    rw [Discount.rest,ite_eq_right hn]
    linarith only [pay,hp,mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right hf).trans hh) hp,spendable_nn W hc hT i,share_nn hc hT W i,
      Early.funds_nn L i]
  rw [Cheap.due,ite_eq_right offered,take,ite_eq_right offered,add_zero,sub_zero]
  by_contra! pos
  obtain ⟨_,high,small⟩ := Early.early_split W hc hT hi.primary.2.1.1 hi.primary.1.1.1 (by
    have h₁ := actual_cheapest_price H E W hc hT ha full hq hw hi
    have h₂ : (0.020:ℝ) ≤ 0.062563 - 0.519 * (L.localPlan (L.site i)).deficit (L.step i) :=
      by linarith only [hi.small]
    unfold shareAt spendable localFunds at h₁
    unfold shareAt at pos
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hp,pos,W.balance_nonneg hc hT i,
      W.unspent_nonneg i,mul_nonneg hp (fixedSurplus_nn W i),mul_nonneg hp (retained_nn W i)])
  exact offered (support_of_low W hc hT hi high small)

theorem remaining_far (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L far) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (secondary : SecondaryPaid L rx w) (positive : ∀ i, 0 < (L.trial i).x)
    (hz : (L.trial i).z < (k0:ℝ))
    (pos : 18.55 * Early.funds L i <
      Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i +
        L.price i * siteReserve L i - 14.55 * shareAt W i + Cheap.due L i - take L i) :
    L.Principal i ∧ farClass L i ∧ Early.Split L i ∧
      0.05 ≤ W.pairPrice i ∧ W.balance i < L.price i * 0.00319 := by
  obtain ⟨pr,classes,rem⟩ := actual_low_split H E W hc hT ha full hp hq ht hl hw secondary positive
    hz (pos.trans_le (by linarith only [due_le_take L i]))
  exact ⟨pr,classes.resolve_right (fun hh =>
    pos.not_ge (cheapest_paid H E W hc hT ha full hq hw hh)),rem⟩

end Cheap
end Reservations.Assembly
#print axioms Reservations.Assembly.Cheap.remaining_far
