import Reservations.SpokeAdvanceMergedDeficit
import Reservations.SpokeAdvanceEarlyPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Paying a row of actual split connectors at premium 0.025

Each row costs 2.51 units of the offer comparison. The 2.6 credit for
above-band mass pays the tested deficit. The two anchor prices together
cost at most 2.51 × 2/0.65 times the balance.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Bands.Region.Schedule Bypass
set_option maxHeartbeats 460000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {A B U V : Piece (n+1)} {t : ℝ} {e : Label (n+1)}
namespace Bypass
variable {pay : Fin L.m → ℝ}

structure Charge (W : Realized L T) (pay : Fin L.m → ℝ) (i : Fin L.m) : Prop where
  far : farClass L i
  high : 0.05 ≤ W.pairPrice i
  small : W.balance i < L.price i * 0.00319
  due : pay i ≤ L.price i * farRemainder L i - 14.55 * W.balance i

theorem anchor_credit (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Charge W pay i) (hu : U ∈ (L.step i).ends)
    (X : L.Anchor i U (anchorMass L i)) :
    L.adjustedUnit i * L.contactPremium i U X.A * 0.65 ≤ W.balance i := by
  have hp := (direct_off L pr.far.1.2.1).1
  have mass : 0.65 ≤ (L.site i).link U X.A :=
    (by norm_num : (0.65:ℝ) ≤ 0.68).trans ((mass_bound L i).trans X.heavy)
  have h := W.assignment_margin hc hT hp hu (L.final_rest (mem_filter.mp X.final).2)
    mass ((by norm_num : (0.020:ℝ) ≤ 0.05).trans pr.high)
  have lo : L.contactPremium i U X.A ≤ 0.020 := by
    by_contra! he
    rw [min_eq_left he.le] at h
    have fl : L.price i ≤ L.adjustedUnit i := Windows.floor_ge d _
    linarith only [h,pr.small,fl,sitePrice_nonneg L i]
  rwa [min_eq_right lo] at h

theorem adjusted_rate (hi : farClass L i) {δ : ℝ}
    (hd : δ ≤ Bands.Region.Schedule.high (L.site i) (L.step i))
    (price : L.adjustedUnit i * (1+0.025) ≤ Windows.clipped d e) :
    L.price i * farRemainder L i ≤
      2.51 * (L.adjustedUnit i * (premiumCap L i e - δ)) := by
  have cap := premiumCap_ge L i e (by norm_num [Bands.ratio,Column.u,Column.ds,Column.rho]) price
  have up : farRemainder L i ≤
      0.062563 - 2.6 * Bands.Region.Schedule.high (L.site i) (L.step i) := by
    rw [farRemainder]
    linarith only [fund_nn hi,(L.valid i).2.1,(L.valid i).2.2.2,
      savingPair_nonneg L i,Paths.Global.improvement_nn L i]
  have h : farRemainder L i ≤ 2.51 * (1+(Column.u:ℝ)) * (premiumCap L i e - δ) := by
    norm_num [Column.u]
    linarith only [up,hd,cap,((L.localPlan _).high_bounds hx (L.in_plan i)).1]
  refine (mul_le_mul_of_nonneg_left h (sitePrice_nonneg L i)).trans_eq ?_
  unfold adjustedUnit
  ring

theorem physical (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Charge W pay i) {δ : ℝ}
    (hd : δ ≤ Bands.Region.Schedule.high (L.site i) (L.step i))
    (price : L.adjustedUnit i * (1+0.025) ≤ Windows.clipped d e)
    (X : L.Anchor i (L.step i).U (anchorMass L i))
    (Y : L.Anchor i (L.step i).V (anchorMass L i)) :
    pay i ≤
      2.51 * (L.adjustedUnit i * (premiumCap L i e -
        (δ + anchorFee L i (L.anchorLink (L.final_sub _ _ Y.final)) +
             anchorFee L i (L.anchorLink (L.final_sub _ _ X.final))))) := by
  have px := anchor_credit hc hT pr (mem_insert_self ..) X
  have py := anchor_credit hc hT pr (mem_insert_of_mem (mem_singleton_self _)) Y
  rw [fee_at_anchor Y,fee_at_anchor X]
  linarith only [pr.due,adjusted_rate pr.far hd price,px,py,W.balance_nonneg hc hT i]

theorem selected (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pass : B.Passes full)
    (pr : ∀ i ∈ B.sites, Charge W pay i)
    (hd : ∀ i ∈ B.sites, L.memberDeficit i ≤ Bands.Region.Schedule.high (L.site i) (L.step i))
    (price : ∀ i ∈ B.sites, L.adjustedUnit i * (1+0.025) ≤ Windows.clipped d (B.edge i)) :
    (∑ i ∈ B.sites, pay i) ≤ 2.51 * offerGain W := by
  have eq : (∑ i ∈ B.sites, pay i) = ∑ j, pay (B.pick j) := by
    conv_lhs => rw [← B.image]
    exact sum_image B.reverse.injective.injOn
  have gain : (∑ j, (prices (B.family full)).gain j) ≤ offerGain W :=
    le_trans (le_add_of_nonneg_left (sum_nonneg (fun j _ => saved_nonneg (D:=B.family full) j)))
      (B.financed full pass)
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left gain (by norm_num : (0:ℝ) ≤ 2.51))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  exact physical hc hT (pr _ (B.mem j)) (hd _ (B.mem j)) (price _ (B.mem j))
    (B.first full j) (B.second full j)

theorem compatible (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) {S : Finset (Fin L.m)}
    {F : Fin L.m → Piece (n+1)} (p : Route.Compatible L S 0.025 F)
    (pr : ∀ i ∈ S, Charge W pay i) :
    (∑ i ∈ S, pay i) ≤ 2.51 * offerGain W := by
  have good : ∀ i ∈ S, farClass L i := fun _ hi => (pr _ hi).far
  let B := p.batch W hT full good (by constructor <;> norm_num)
  apply selected (B.select good) full hc hT (B.passes good full) pr
  · intro i hi
    exact ready_cost (good _ hi) (full _) (p.ready _ hi)
  intro i hi
  exact Route.eligible_price (i:=i) (Z:=F i) (B.chosen hi).1

end Bypass
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Bypass.compatible
