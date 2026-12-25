import Reservations.SpokeAdvanceDiffuse
import Reservations.SpokeAdvanceSupplement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# A positive cheapest-link row requires two diffuse neighbourhoods

The optional direction is chosen with maximum final link. The shortfall
bounds in the two-needy table leave less than 0.01999 to cover both this
direction and the deficit of principal mass.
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

structure CheapestSpread (L : D.Schedules hx) (i : Fin L.m) : Prop where
  primary : cheapestClass L i
  small : (L.localPlan (L.site i)).deficit (L.step i) < 0.039
  light : ∀ U ∈ (L.step i).ends, ∀ V ∈ (L.localPlan (L.site i)).final,
    (L.site i).link U V < 0.041 - (L.localPlan (L.site i)).deficit (L.step i)
  left : 29 ≤ ((L.localPlan (L.site i)).activeFinal (L.U i)).card
  right : 29 ≤ ((L.localPlan (L.site i)).activeFinal (L.V i)).card
  size : 29 ≤ (L.localPlan (L.site i)).final.card

theorem cheapest_sharing (hi : cheapestClass L i) : sideSharing L i := by
  obtain ⟨hs,_,ht,hθ,hc,_⟩ := hi
  refine ⟨hs,ht,?_,?_⟩
  · intro U
    rw [freeOutput,ite_eq_right]
    intro h
    have hx₀ := h.1.2.2.2
    rw [missingAt] at hx₀
    split at hx₀
    · exact hθ.not_ge hx₀
    rw [farLoss_eq] at hx₀
    linarith only [hθ,hx₀,(L.localPlan _).mateDifference_nn (L.in_plan i)]
  exact lt_of_lt_of_le (show 0 < 1 - (L.trial i).z - shortLoss L i by
    linarith only [hs.1.1,hc,show (k0:ℝ) < 0.22 by norm_num [k0]]) (le_max_right ..)

theorem cheapest_budget (rx : RationalData x) (hi : cheapestClass L i) :
    openTotal L rx i + 1.48*(shortLoss L i - (theta:ℝ)) +
      0.524*(L.localPlan (L.site i)).deficit (L.step i) ≤ siteY L L.sideCredit i + 0.0295 := by
  have hs := cheapest_sharing hi
  have hk : keepMate L i := ⟨L.U i,mem_insert_self ..,hs.2.1.1,hs.2.2.1 _⟩
  have hθ := hi.2.2.2.1
  have hm : pairShort L i = shortLoss L i - (theta:ℝ) + 0.17 :=
    max_eq_right (by linarith only [hθ])
  have h₁ := both_kept_cost L rx i hi.1 hk
  rw [hm,hs.2.2.1,hs.2.2.1,add_zero,mul_zero,add_zero] at h₁
  have h₂ := Grid.sc_le (by decide +kernel :
    2*Sites.g₀+1155/10000+gamma*(Column.theta+17/100) ≤ Sites.β*Column.theta+295/10000)
  have h₃ : 2*(gamma:ℝ) + 1.48 ≤ (Sites.β:ℝ) := by
    linarith only [needy_rates.2.1,needy_rates.2.2.2.2.2.2.1]
  have h₄ : 0.524 ≤ (Column.d:ℝ) - Column.share := by
    have h := Grid.sc_le (by decide +kernel : 524/1000 ≤ Column.d-Column.share)
    push_cast at h
    linarith only [h]
  have h₅ : 0 ≤ (Column.share:ℝ) := Incidence.paperRates.b₀_nn
  have hb := (L.localPlan _).bounded hx (L.in_plan i)
  push_cast at h₂
  rw [openTotal]
  linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr hθ.le),
    primary_incidence L i hi.2.1,mul_le_mul_of_nonneg_left hb.2 h₅,
    mul_le_mul_of_nonneg_right h₄ (hb.1.trans hb.2)]

theorem cheapest_spread (rx : RationalData x) (hi : cheapestClass L i)
    (h : sideRefund L i + siteY L L.sideCredit i + 0.00951 < openTotal L rx i) :
    CheapestSpread L i := by
  let Q := L.localPlan (L.site i)
  let s := L.step i
  have hb := Q.bounded hx (L.in_plan i)
  have h0 : 0 ≤ Q.deficit s := hb.1.trans hb.2
  have h1 : sideRefund L i + 0.524 * Q.deficit s < 0.01999 :=
    by linarith only [h,cheapest_budget rx hi,hi.2.2.2.1]
  have h2 : Q.deficit s < 0.039 := by linarith only [h1,side_refund_nn L i]
  have h3 : ∀ U ∈ s.ends, ∀ V ∈ Q.final, (L.site i).link U V < 0.041 - Q.deficit s := by
    intro U hu V hv
    have hp : 0 ≤ min 1 ((L.site i).link U V) :=
      le_min zero_le_one ((L.site i).link_nn hx _ _)
    have hg : 0.488 ≤ (gamma:ℝ) := by
      have v := Grid.sc_le (by decide +kernel : 488/1000 ≤ gamma)
      push_cast at v
      linarith only [v]
    have hm := (mul_le_mul_of_nonneg_right hg hp).trans
      (side_refund_link (cheapest_sharing hi) hu hv)
    rw [min_def] at hm
    split at hm <;> linarith only [hm,h1,h0]
  obtain ⟨hu,hv,hf⟩ := Q.diffuse_contacts hx (L.in_plan i) hi.2.1.1
    (L.valid i).2.2.2 h2.le h3
  exact ⟨hi,h2,h3,hu,hv,hf⟩

end Reservations.Assembly
#print axioms Reservations.Assembly.cheapest_spread
