import Reservations.SiteNextRates
import Reservations.SiteNextAdmission
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Actual payments from selected displacements

Each site with a positive bill pays both anchor fees from its own
margin. The remaining rate test uses just the original final edge
and the tested member's deficit. The same family covers the sum.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
variable {i : Fin L.m} {rx : RationalData x}
  {a p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

private theorem anchor_units {r a b : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1.15)
    (hz : 0 ≤ b) (ha : a * 0.65 ≤ b) : r * a ≤ 2 * b := by
  have h : r * b ≤ 1.15 * b := mul_le_mul_of_nonneg_right hi hz
  linarith only [mul_le_mul_of_nonneg_left ha lo,h,hz]

theorem physical_cost {H : (𝒵).Selection}
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (hi : lowPairUsed L i) (pos : 0 < netBill rx H a W i)
    {e : Label (n+1)} {r : ℝ} (lo : 0 ≤ r) (up : r ≤ 1.15)
    (fund : Financed L i e r)
    (X : L.Anchor i (L.step i).U (anchorMass L i))
    (Y : L.Anchor i (L.step i).V (anchorMass L i)) :
    netBill rx H a W i ≤
      r * (L.adjustedUnit i * (premiumCap L i e -
        (L.memberDeficit i + anchorFee L i (L.anchorLink (L.final_sub _ _ Y.final)) +
          anchorFee L i (L.anchorLink (L.final_sub _ _ X.final))))) := by
  have live := needed_class (pair_positive hi hc hT pos)
  have px := (needed_anchor_bound hc hT hi pos (mem_insert_self ..) X).2
  have py := (needed_anchor_bound hc hT hi pos (mem_insert_of_mem (mem_singleton_self _)) Y).2
  have nb := W.balance_nonneg hc hT i
  have p := sitePrice_nonneg L i
  have hx := anchor_units lo up nb px
  have hy := anchor_units lo up nb py
  have core : L.price i * (0.073 - connectorFund L i) ≤
      r * (L.adjustedUnit i * (premiumCap L i e - L.memberDeficit i)) := by
    rw [Financed] at fund
    refine (mul_le_mul_of_nonneg_left fund p).trans ?_
    unfold adjustedUnit
    exact le_of_eq (by ring)
  have b := pair_price_bound hi hc hT rx H a W
  rw [farDue,ite_eq_left live] at b
  rw [fee_at_anchor Y, fee_at_anchor X]
  linarith only [core,hx,hy,nb,b,mul_nonneg p (Grid.retained_nn W i)]

namespace Selection
variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
    {H : (fundedRequests L p q t l w).Selection} {r : ℝ}

def Covers (B : Selection W) (rx : RationalData x) (H : (𝒵).Selection)
    (a : Fin L.m → ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ 1.15 ∧ ∀ i ∈ B.sites,
    lowPairUsed L i ∧ 0 < netBill rx H a W i ∧ Financed L i (B.edge i) r

theorem at_one (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (cover : B.Covers rx H a r) (j : Fin B.sites.card) :
    netBill rx H a W (B.pick j) ≤ r * (prices (B.family full)).gain j := by
  obtain ⟨hi,pos,fund⟩ := cover.2.2 _ (B.mem j)
  exact physical_cost hc hT hi pos cover.1 cover.2.1 fund (B.first full j) (B.second full j)

theorem paid (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pass : B.Passes full) (cover : B.Covers rx H a r) :
    (∑ i ∈ B.sites, netBill rx H a W i) ≤ r * offerGain W := by
  have eq : (∑ i ∈ B.sites, netBill rx H a W i) =
      ∑ j, netBill rx H a W (B.pick j) := by
    conv_lhs => rw [← B.image]
    exact sum_image B.reverse.injective.injOn
  rw [eq]
  have gain : (∑ j, (prices (B.family full)).gain j) ≤ offerGain W :=
    le_trans (le_add_of_nonneg_left (sum_nonneg (fun j _ => saved_nonneg (D:=B.family full) j)))
      (B.financed full pass)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left gain cover.1)
  rw [mul_sum]
  exact sum_le_sum fun j _ => B.at_one full hc hT cover j

end Selection
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Selection.paid
