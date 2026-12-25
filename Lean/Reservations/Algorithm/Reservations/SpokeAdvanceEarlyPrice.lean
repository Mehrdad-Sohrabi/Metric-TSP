import Reservations.SpokeAdvanceSideLocal
import Reservations.SpokeAdvanceFarPrice
import Reservations.SpokeAdvanceEarlySplit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Paying pairs whose contacts are joined below the spoke window

The strengthened far price is at most 0.062563 minus 0.519 times
the deficit. An early cluster has at least twice the threshold f
above two, less the same deficit. This pays both low primary cases.
-/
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
namespace Discount.Cutoff
variable {T : Finset (Label (n+1))} {far : Fin L.m → ℝ}

theorem far_remainder (hi : farClass L i) :
    farRemainder L i ≤ 0.062563 - 0.519 * (L.localPlan (L.site i)).deficit (L.step i) := by
  rw [farRemainder]
  linarith only [connector_lower L i (direct_off L hi.1.2.1).1,
    ((L.localPlan _).bounded hx (L.in_plan i)).2,(L.valid i).2.1,(L.valid i).2.2.2,
    ((L.localPlan _).high_bounds hx (L.in_plan i)).1,savingPair_nonneg L i,
    Paths.Global.improvement_nn L i]

theorem actual_cheapest_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L far) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) (hw : WitnessDirections L w) (hi : CheapestSpread L i) :
    Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i +
        L.price i * siteReserve L i - 14.55 * shareAt W i ≤
      L.price i * 0.020 - spendable W i - 14.55 * shareAt W i := by
  have h := hi.primary
  have sh := cheapest_sharing h
  have hk : keepMate L i := ⟨L.U i,mem_insert_self ..,sh.2.1.1,sh.2.2.1 _⟩
  have hh := revised_primary_cheapest H E ha full hq hw h.1 h.2.1 hk h.2.2.1 h.2.2.2.1
  rw [cheapestDue,ite_eq_left h] at hh
  have hf : 0 ≤ componentFees L i := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have he := (fundedSupplement_price rx H E far i).trans
    ((le_add_of_nonneg_right hf).trans hh)
  have hn : i ∉ activeSpokes L rx := fun hm =>
    h.1.1.1.not_ge (Incidence.paperPolicy.ordered'.trans (mem_filter.mp hm).2.1.1)
  rw [siteReserve,paidOmission,ite_eq_right (fun g => g.2 h.1.1),
    openOmission,ite_eq_right (fun g => g.2.1 hk),zero_add,Discount.rest,
    ite_eq_right hn,mul_zero,add_zero]
  exact sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left he (sitePrice_nonneg L i)) le_rfl) le_rfl

theorem actual_low_split (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L far) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (secondary : SecondaryPaid L rx w) (positive : ∀ i, 0 < (L.trial i).x)
    {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ))
    (pos : 18.55 * Early.funds L i <
      Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i +
        L.price i * siteReserve L i - 14.55 * shareAt W i) :
    L.Principal i ∧ (farClass L i ∨ CheapestSpread L i) ∧ Early.Split L i ∧
      0.05 ≤ W.pairPrice i ∧ W.balance i < L.price i * 0.00319 := by
  obtain ⟨hp',h⟩ := actual_low_spread H E W hc hT ha full hp hq ht hl hw secondary positive hz
    ((mul_nonneg (by norm_num) (Early.funds_nn L i)).trans_lt pos)
  refine ⟨hp',h,Early.early_split W hc hT hp' hz ?_⟩
  have hn := sitePrice_nonneg L i
  have hs := mul_nonneg hn (fixedSurplus_nn W i)
  unfold shareAt at pos
  rcases h with hf|hc'
  · have h₁ := actual_far_price H E W hc hT ha full hq ht hw hf
    have h₂ := mul_le_mul_of_nonneg_left (far_remainder hf) hn
    unfold shareAt localFunds at h₁
    linarith only [h₁,h₂,pos,W.unspent_nonneg i,hs]
  have h₁ := actual_cheapest_price H E W hc hT ha full hq hw hc'
  have h₂ : (0.020:ℝ) ≤ 0.062563 - 0.519 * (L.localPlan (L.site i)).deficit (L.step i) :=
    by linarith only [hc'.small]
  unfold shareAt spendable localFunds at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hn,pos,W.balance_nonneg hc hT i,
    W.unspent_nonneg i,hs,mul_nonneg hn (retained_nn W i)]

theorem actual_low_separate (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L far) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (secondary : SecondaryPaid L rx w) (positive : ∀ i, 0 < (L.trial i).x)
    {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ))
    (pos : 18.55 * Early.funds L i <
      Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i +
        L.price i * siteReserve L i - 14.55 * shareAt W i) :
    L.Principal i ∧ (farClass L i ∨ CheapestSpread L i) ∧ ¬Early.Together L i := by
  obtain ⟨h,k,g,_⟩ := actual_low_split H E W hc hT ha full hp hq ht hl hw secondary positive hz pos
  exact ⟨h,k,Early.apart g⟩

end Discount.Cutoff
end Reservations.Assembly
#print axioms Reservations.Assembly.Discount.Cutoff.actual_low_split
#print axioms Reservations.Assembly.Discount.Cutoff.actual_low_separate
