import Reservations.SiteNextReserve
import Reservations.ProposalNextRest
import Reservations.SpokeAdvanceSupplementPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Remaining charge on a far assigned pair

The ordinary low-pair margin contributes 0.00951. The full fixed
upgrade and the primary incidence formula leave additional savings
proportional to the outside, above-interval and rate excess terms.
We keep them in the bound on the physical revised site cost.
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
open Incidence
variable {T : Finset (Label (n+1))} {far : Fin L.m → ℝ}

def farRemainder (L : D.Schedules hx) (i : Fin L.m) :=
  0.062563 - connectorFund L i - 1.21 * (L.trial i).b -
    2.6 * Bands.Region.Schedule.high (L.site i) (L.step i) - 35.569 * ((L.trial i).z - (f:ℝ)) -
    savingPair L i - Paths.Global.improvement L i

theorem far_incidence (hi : farClass L i) :
    connectorFund L i + 1.21*(L.trial i).b + 2.6 * Bands.Region.Schedule.high (L.site i) (L.step i) +
      (Sites.σ:ℝ)*(L.trial i).b + omittedSite L i ≤ siteY L L.sideCredit i := by
  let Q := L.localPlan (L.site i)
  obtain ⟨hp,hd,_⟩ := direct_off L hi.1.2.1
  have hs : (L.step i).increase (L.site i) = 0 := hp
  have hy : siteY L L.sideCredit i = 2.6 * Bands.Region.Schedule.high (L.site i) (L.step i) +
      ((2*paperRates.b₀-paperRates.ω)*(L.trial i).b +
        ((Column.d:ℝ)*Q.deficit (L.step i) - (Column.share:ℝ)*Q.allocated (L.step i))) := by
    change Q.incidencePay hx (L.step i) = _
    rw [incidencePay,Site.Y,Bands.Region.Schedule.account,dite_eq_left (L.in_plan i)]
    dsimp only
    rw [ite_eq_left hs,ite_eq_left hd]
    rfl
  have ho : omittedSite L i ≤
      2.52*(gamma:ℝ)*(L.trial i).b + 1.26*(gamma:ℝ)*mateDifference x (L.step i) :=
    (omitted_le_exterior _ _).trans (exterior_pair L i)
  have hn : 1.21 + (Sites.σ:ℝ) + 2.52*(gamma:ℝ) ≤ 2*paperRates.b₀-paperRates.ω := by
    change _ ≤ 2*(Column.share:ℝ)-((Column.rho/Column.v:ℚ):ℝ)
    have ht := Grid.sc_le (by decide +kernel : 121/100+Sites.σ+252/100*Column.gamma ≤
      2*Column.share-Column.rho/Column.v)
    push_cast at ht ⊢
    linarith only [ht]
  rw [connectorFund,hy]
  linarith only [ho,mul_le_mul_of_nonneg_right hn (L.valid i).2.1]

theorem far_upgrade (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m) :
    0.019427 + 0.069 * ((L.trial i).z - (f:ℝ)) - (Sites.σ:ℝ)*(L.trial i).b ≤
      2*(Sites.σ:ℝ) - 0.0002 - 2*(Sites.chosen (exactRate L rx i):ℝ) + unusedFixed L i := by
  have hs := Grid.sc_le (by decide +kernel :
    19427/1000000 ≤ Sites.σ * (Sites.θ + 2*(1+Sites.q)*Sites.f) - 2/10000)
  have hp : 0.069 ≤ 2*(Sites.σ:ℝ)*(1+Sites.q) := by
    have h := Grid.sc_le (by decide +kernel : 69/1000 ≤ 2*Sites.σ*(1+Sites.q))
    push_cast at h
    linarith only [h]
  have hz := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (L.valid i).2.2.2)
  rw [Sites.chosen,unusedFixed]
  push_cast at hs ⊢
  rw [exactRate_cast]
  change _ ≤ (Sites.σ:ℝ)*((theta:ℝ)+2*(1+Sites.q)*f)-2/10000 at hs
  linarith only [hs,hz]

theorem far_assigned (rx : RationalData x) (full : ∀ R, (L.localPlan R).Full)
    (hi : farClass L i) :
    afterAssigned L rx i + 2*(Sites.chosen (exactRate L rx i):ℝ) - savingPair L i -
      (2*(Sites.σ:ℝ) - 0.0002) + omittedSite L i ≤ farRemainder L i := by
  have hp := (direct_off L hi.1.2.1).1
  have hz := hi.1.1.1
  have hs := (L.localPlan _).primary_no_surcharge hx (full _) (L.in_plan i) hz hp
  have he : exactLarge L rx i ≤ Sites.y := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactLarge_cast]
    exact hi.1.1.2.1
  rw [afterAssigned,hs,lowMargin,Sites.Low.slack,ite_eq_left he,Rat.cast_add,Rat.cast_mul,
    Rat.cast_sub,exactRate_cast,show ((0.00951:ℚ):ℝ) = 0.00951 by norm_num,
    show ((35.5:ℚ):ℝ) = 35.5 by norm_num,show Sites.f = f by rfl,farRemainder]
  linarith only [selectedColumn_upper L rx i,far_incidence hi,far_upgrade L rx i]

theorem actual_far_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L far) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hw : WitnessDirections L w)
    (hi : farClass L i) :
    Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i +
        L.price i * siteReserve L i - 14.55 * shareAt W i ≤
      L.price i * farRemainder L i - 0.70 * localFunds W i - L.price i * fixedSurplus W i -
        14.55 * shareAt W i := by
  have hu := hi.1.1
  have hp := (direct_off L hi.1.2.1).1
  have h₁ := actual_low_pair H E ha full hq hu
  have h₂ := far_assigned rx full hi
  have h₃ := fixed_two H E W hc hT hq hu hp
  have h : L.price i * (actualPrice rx H E far i + omittedSite L i - farRemainder L i) ≤
      0.30 * localFunds W i :=
    (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (sitePrice_nonneg L i)).trans h₃
  have hn : i ∉ activeSpokes L rx := fun h =>
    hu.1.not_ge (Incidence.paperPolicy.ordered'.trans (mem_filter.mp h).2.1.1)
  have closed := assigned_closed hu.2.2.1 hu.2.2.2
  rw [siteReserve,paidOmission,ite_eq_left ⟨hu.1,closed⟩,openOmission,
    ite_eq_right (fun h => closed h.1.1),add_zero]
  have ht' := extra_rest_le rx H E far (fundedSupplement_valid H hq hw) ht W closed
  rw [Discount.rest,Discount.rest,ite_eq_right hn,spendable] at ht'
  rw [Discount.rest,ite_eq_right hn,spendable,revised_closed H E far rx _ closed]
  linarith only [ht',h]

end Discount.Cutoff
end Reservations.Assembly
#print axioms Reservations.Assembly.Discount.Cutoff.actual_far_price
