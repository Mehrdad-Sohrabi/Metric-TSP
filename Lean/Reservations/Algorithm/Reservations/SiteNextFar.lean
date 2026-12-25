import Reservations.ProposalTodayClearing
import Reservations.SiteNextLedger
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Far contacts after subtracting both omitted witness charges (§12.5)

The high mass is still available in the incidence inequality. Including
it in the test gives exactly the premises for the farthest-contact
argument, even when the outside mass alone is much smaller.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Incidence Discount
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {T : Finset (Label (n+1))} {W : Realized L T}
local notation "𝒵" => fundedRequests L p q t l w

variable (L rx)

def farClass (L : D.Schedules hx) (i : Fin L.m) : Prop :=
  connectorClass L i ∧ farLoss (L.site i) (L.step i) < 0.063 ∧
    (farLoss (L.site i) (L.step i) ≤ 0.05 ∨ largeEx L i < 0.10)

def farDue (L : D.Schedules hx) (i : Fin L.m) :=
  if farClass L i then 0.073 - connectorFund L i else min 0 (connectorDue L i)

theorem reduced_far {i : Fin L.m} (hp : L.Principal i)
    (hd : 0 < (L.localPlan (L.site i)).D) :
    connectorFund L i + (Sites.σ:ℝ)*(L.trial i).b + omittedSite L i ≤ siteY L L.sideCredit i ∧
    1.16 * farLoss (L.site i) (L.step i) + (Sites.σ:ℝ)*(L.trial i).b + omittedSite L i ≤ siteY L L.sideCredit i := by
  let Q := L.localPlan (L.site i)
  have hs : (L.step i).increase (L.site i) = 0 := hp
  have hy : siteY L L.sideCredit i = paperRates.b₁ * Bands.Region.Schedule.high (L.site i) (L.step i) +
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
  have hn₁ : 1.16 + (Sites.σ:ℝ) + 2.52*(gamma:ℝ) ≤ 2*paperRates.b₀-paperRates.ω := by
    change _ ≤ 2*(Column.share:ℝ)-((Column.rho/Column.v:ℚ):ℝ)
    have ht := Grid.sc_le (by decide +kernel : 116/100+Sites.σ+252/100*Column.gamma ≤
      2*Column.share-Column.rho/Column.v)
    push_cast at ht ⊢
    linarith only [ht]
  have hβ := mul_le_mul_of_nonneg_right hn₁ (L.valid i).2.1
  have hH := mul_le_mul_of_nonneg_right (show (1.16:ℝ) ≤ paperRates.b₁ by
    change (1.16:ℝ) ≤ 2.6
    norm_num) (Q.high_bounds hx (L.in_plan i)).1
  have hD := Q.mateDifference_nn (L.in_plan i)
  have hdiff := Q.primary_deficit hx (L.in_plan i) hp
  have hd' := Grid.sc_le (by decide +kernel : 116/100+126/100*Column.gamma ≤ Column.d)
  push_cast at hd'
  have hb : (Column.share:ℝ) ≤ (Column.d:ℝ) :=
    Rat.cast_le.mpr (by decide +kernel : Column.share ≤ Column.d)
  have hh := mul_le_mul_of_nonneg_right hb (Q.bounded hx (L.in_plan i)).1
  have hd₀ := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ (Column.d:ℝ) by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.d))
  rw [hy,connectorFund,farLoss]
  constructor
  · linarith only [hβ,hH,ho,(L.valid i).2.1,(Q.high_bounds hx (L.in_plan i)).1]
  rw [show ((L.step i).trial x).b = (L.trial i).b by rfl]
  linarith only [hβ,hH,hh,hd₀,ho,mul_le_mul_of_nonneg_right hd' hD]


theorem far_column (i : Fin L.m) (hi : lowPairUsed L i) (hn : ¬lowDirect L i) :
    selectedColumn L rx i - savingPair L i - 0.0185 +
      (Sites.σ:ℝ)*(L.trial i).b - siteY L L.sideCredit i + omittedSite L i ≤ farDue L i := by
  have hb := selectedColumn_upper L rx i
  have hs := savingPair_nonneg L i
  have h := column_omitted L rx i hi hn
  rw [farDue]
  split
  next he =>
    rwa [connectorDue,ite_eq_left he.1] at h
  next he =>
    refine le_min ?_ h
    by_cases act : connectorClass L i
    · obtain ⟨hp,hd,_⟩ := direct_off L hn
      have cap := (reduced_far L hp hd).2
      by_cases big : 0.063 ≤ farLoss (L.site i) (L.step i)
      · linarith only [hb,hs,cap,big]
      have ht := not_le.mp big
      have hl : 0.10 ≤ largeEx L i := le_of_not_gt fun lt => he ⟨act,ht,.inr lt⟩
      have hout : 0.05 < farLoss (L.site i) (L.step i) :=
        lt_of_not_ge fun low => he ⟨act,ht,.inl low⟩
      have le : L.outsideW i < 0.063 := act.2.2.2.2.1
      linarith only [hb,small_outside_stop L i le.le hl,cap,hout]
    rwa [connectorDue,ite_eq_right act] at h

theorem far_omitted (full : ∀ R, (L.localPlan R).Full)
    {i : Fin L.m} (hi : lowPairUsed L i) (hn : ¬lowDirect L i) :
    afterAssigned L rx i + 2*(Sites.chosen (exactRate L rx i):ℝ) - savingPair L i -
      (2*(Sites.σ:ℝ) - 0.0002) + omittedSite L i ≤ farDue L i := by
  have hp := (direct_off L hn).1
  have hg := low_margin_bound L rx i
  have hs := (L.localPlan _).primary_no_surcharge hx (full _) (L.in_plan i) hi.1 hp
  rw [afterAssigned,hs]
  linarith only [far_column L rx i hi hn,upgrade_gain L rx i,hg,
    (L.valid i).2.2.2,Paths.Global.improvement_nn L i]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.far_omitted
