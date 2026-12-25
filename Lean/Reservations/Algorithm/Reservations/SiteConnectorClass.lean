import Reservations.SiteFixedPair
import Reservations.SiteAnchorPremise
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The remaining connector class and the incidence funds (pair:c)
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Incidence Discount
set_option maxHeartbeats 1600000
set_option maxRecDepth 4300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def connectorClass (i : Fin L.m) : Prop :=
  lowPairUsed L i ∧ ¬lowDirect L i ∧ (L.localPlan (L.site i)).deficit (L.step i) < 0.145 ∧
  ((L.localPlan (L.site i)).allocated (L.step i) = 0 →
    (L.localPlan (L.site i)).deficit (L.step i) < 0.064) ∧
  L.outsideW i < 0.063 ∧ largeEx L i < 0.23 ∧ (L.outsideW i ≤ 0.05 ∨ largeEx L i < 0.10)

def connectorFund (i : Fin L.m) : ℝ :=
  (Column.d:ℝ)*(L.localPlan (L.site i)).deficit (L.step i) -
    (Column.share:ℝ)*(L.localPlan (L.site i)).allocated (L.step i) -
      1.26*(Column.gamma:ℝ)*mateDifference x (L.step i)

theorem outsideW_eq (i : Fin L.m) :
    L.outsideW i = (L.trial i).b + mateDifference x (L.step i) := by
  have h := L.principal_massW i
  rw [Bands.Region.Step.z,sum_betweenEdges x (L.UV_disjoint i),
    sum_betweenEdges x (L.principal_disjoint_V i)] at h
  rw [mateDifference]
  change L.outsideW i = ((L.step i).trial x).b + _
  change pairSum x (L.step i).V ((L.step i).C.biUnion id) = _ at h
  linarith only [h]

theorem direct_off {i : Fin L.m} (hn : ¬lowDirect L i) :
    L.Principal i ∧ 0 < (L.localPlan (L.site i)).D ∧ (L.trial i).z < (Sites.z₁:ℝ) :=
  ⟨by_contra fun h => hn (.inl h),lt_of_not_ge fun h => hn (.inr (.inl h)),
    lt_of_not_ge fun h => hn (.inr (.inr h))⟩

theorem connector_lower (i : Fin L.m) (hp : L.Principal i) :
    0.519 * (L.localPlan (L.site i)).allocated (L.step i) +
      1.15 * ((L.localPlan (L.site i)).deficit (L.step i) -
        (L.localPlan (L.site i)).allocated (L.step i)) ≤ connectorFund L i := by
  let Q := L.localPlan (L.site i)
  obtain ⟨h0,h⟩ := Q.bounded hx (L.in_plan i)
  have h1 := Grid.sc_le (by decide +kernel : 519/1000 ≤ Column.d - Column.share)
  have h2 := Grid.sc_le (by decide +kernel : 115/100 ≤ Column.d - (126/100)*Column.gamma)
  push_cast at h1 h2
  have h3 := Q.primary_deficit hx (L.in_plan i) hp
  have h4 := mul_le_mul_of_nonneg_left h3 gamma_nn
  rw [connectorFund]
  linarith only [mul_le_mul_of_nonneg_right h1 h0,mul_le_mul_of_nonneg_right h2
    (sub_nonneg.mpr h),h4]

theorem connector_paid (i : Fin L.m) (hp : L.Principal i) :
    0.145 ≤ (L.localPlan (L.site i)).deficit (L.step i) ∨
      ((L.localPlan (L.site i)).allocated (L.step i) = 0 ∧
        0.064 ≤ (L.localPlan (L.site i)).deficit (L.step i)) → 0.073 ≤ connectorFund L i := by
  have h := connector_lower L i hp
  rintro (h1|⟨ha,h1⟩)
  · linarith only [h,h1,((L.localPlan _).bounded hx (L.in_plan i)).2]
  linarith only [h,h1,ha]

theorem connector_earnings {i : Fin L.m} (hn : ¬lowDirect L i) :
    connectorFund L i + (Sites.σ:ℝ)*(L.trial i).b ≤ siteY L L.sideCredit i ∧
    1.48 * L.outsideW i + (Sites.σ:ℝ)*(L.trial i).b ≤ siteY L L.sideCredit i := by
  obtain ⟨hp,hd,_⟩ := direct_off L hn
  let Q := L.localPlan (L.site i)
  have hs : (L.step i).increase (L.site i) = 0 := hp
  have hy : siteY L L.sideCredit i = paperRates.b₁ * high (L.site i) (L.step i) +
      ((2*paperRates.b₀-paperRates.ω)*(L.trial i).b +
        ((Column.d:ℝ)*Q.deficit (L.step i) - (Column.share:ℝ)*Q.allocated (L.step i))) := by
    change Q.incidencePay hx (L.step i) = _
    rw [incidencePay,Site.Y,Bands.Region.Schedule.account,dite_eq_left (L.in_plan i)]
    dsimp only
    rw [ite_eq_left hs,ite_eq_left hd]
    rfl
  have hn₁ : 1.48 + (Sites.σ:ℝ) ≤ 2*paperRates.b₀-paperRates.ω := by
    change _ ≤ 2*(Column.share:ℝ)-((Column.rho/Column.v:ℚ):ℝ)
    have ht := Grid.sc_le (by decide +kernel : 148/100+Sites.σ ≤
      2*Column.share-Column.rho/Column.v)
    push_cast at ht ⊢
    linarith only [ht]
  have hβ := mul_le_mul_of_nonneg_right hn₁ (L.valid i).2.1
  have hH := mul_nonneg paperRates.b₁_nn (Q.high_bounds hx (L.in_plan i)).1
  have hD := Q.mateDifference_nn (L.in_plan i)
  have hdiff := Q.primary_deficit hx (L.in_plan i) hp
  have hd' := Grid.sc_le (by decide +kernel : 148/100 ≤ Column.d)
  push_cast at hd'
  have hb : (Column.share:ℝ) ≤ (Column.d:ℝ) :=
    Rat.cast_le.mpr (by decide +kernel : Column.share ≤ Column.d)
  have hh := mul_le_mul_of_nonneg_right hb (Q.bounded hx (L.in_plan i)).1
  have hd₀ := mul_le_mul_of_nonneg_left hdiff (le_trans (by norm_num : (0:ℝ) ≤ 148/100) hd')
  rw [hy,connectorFund,outsideW_eq]
  constructor
  · linarith only [hβ,hH,mul_nonneg gamma_nn hD,(L.valid i).2.1]
  linarith only [hβ,hH,hh,hd₀,mul_le_mul_of_nonneg_right hd' hD]

theorem upgrade_gain (i : Fin L.m) :
    0.0185 - (Sites.σ:ℝ)*(L.trial i).b ≤
      2*(Sites.σ:ℝ) - 0.0002 - 2*(Sites.chosen (exactRate L rx i):ℝ) + unusedFixed L i := by
  have hs := Grid.sc_le (by decide +kernel :
    185/10000 ≤ Sites.σ * (Sites.θ + 2*(1+Sites.q)*Sites.f) - 2/10000)
  have hp : 0 ≤ (Sites.σ:ℝ)*(1+Sites.q) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.σ*(1+Sites.q))
  have hz := mul_le_mul_of_nonneg_left (L.valid i).2.2.2 hp
  rw [Sites.chosen,unusedFixed]
  push_cast at hs ⊢
  rw [exactRate_cast]
  change _ ≤ (Sites.σ:ℝ)*((theta:ℝ)+2*(1+Sites.q)*f)-2/10000 at hs
  linarith only [hs,hz]
end Reservations.Assembly
