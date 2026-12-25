import Reservations.SiteNeedyLater
import Reservations.SiteConnectorInputs
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The farthest test on either low member and the payment if it is removed later
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount Incidence
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (i : Fin L.m)

theorem missingAt_le (U : Piece (n+1)) : missingAt L i U ≤ farLoss (L.site i) (L.step i) := by
  rw [missingAt]
  split
  · rw [farLoss_eq]; exact le_add_of_nonneg_right ((L.localPlan _).mateDifference_nn (L.in_plan i))
  exact le_rfl

theorem needy_heavy (full : (L.localPlan (L.site i)).Full)
    {U : Piece (n+1)} (h : eligibleEnd L i U) :
    ∃ v ∈ (L.step i).C, (L.site i).graph.Adj U v ∧
      1 - (fH:ℝ) - missingAt L i U ≤ (L.site i).link U v := by
  have hmax := (L.step_chosen full).maximal_of_not_preferred (fun he => h.1.1.not_ge he.2)
  have hz : max ((L.step i).trial x).z Incidence.paperPolicy.fH = (fH:ℝ) :=
    max_eq_right (h.1.1.le.trans Incidence.paperPolicy.ordered')
  have he := h.2.2.1.2.2
  have hx₀ := h.2.2.2
  rcases mem_insert.mp h.2.2.1.1 with hU|hV
  · rw [hU] at he hx₀ ⊢
    have hv := (L.localPlan (L.site i)).high_le hx (L.in_plan i)
      (show (L.step i).V ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _))
    have hs : (L.step i).xw (L.site i) ≤ missingAt L i (L.step i).U := by
      rw [missingAt,ite_eq_left (show (L.step i).U = L.U i from rfl),shortLoss,high]
      change _ ≤ ((L.step i).trial x).b + _
      linarith only [Bands.Region.Step.xw_le_up hx (L.avail i),hv]
    obtain ⟨v,hv,ha,hb⟩ := Bands.Region.Step.exists_heavy_contact hx (L.avail i) rfl hmax he (hs.trans hx₀)
    rw [hz] at hb
    exact ⟨v,hv,ha,by linarith only [hs,hb]⟩
  rw [mem_singleton.mp hV] at he hx₀ ⊢
  have hs : (L.step i).swapEnds.xw (L.site i) ≤ missingAt L i (L.step i).V := by
    rw [missingAt,ite_eq_right (show (L.step i).V ≠ L.U i from (L.avail i).adj.ne.symm)]
    exact ((L.localPlan _).xw_loss hx (L.in_plan i)).2
  obtain ⟨v,hv,ha,hb⟩ := Bands.Region.Step.exists_heavy_contact_partner hx (L.avail i) hmax he (hs.trans hx₀)
  rw [hz] at hb
  exact ⟨v,hv,ha,by linarith only [hs,hb]⟩

theorem primary_incidence (hn : openPrimary L i) :
    (Sites.β:ℝ)*shortLoss L i +
      ((Column.d:ℝ)*(L.localPlan (L.site i)).deficit (L.step i) -
        (Column.share:ℝ)*(L.localPlan (L.site i)).allocated (L.step i)) ≤ siteY L L.sideCredit i := by
  let Q := L.localPlan (L.site i)
  obtain ⟨hp,hd⟩ := hn
  have hs : (L.step i).increase (L.site i) = 0 := hp
  have hb : (Sites.β:ℝ) = 2*paperRates.b₀-paperRates.ω := by
    rw [Sites.β,Sites.ωb,Rat.cast_sub,Rat.cast_mul,show ((2:ℚ):ℝ) = 2 by norm_num]
    rfl
  have hβ : (Sites.β:ℝ) ≤ paperRates.b₁ := by
    have h := Grid.sc_le (by decide +kernel : Sites.β ≤ 26/10)
    push_cast at h
    change _ ≤ 2.6
    linarith only [h]
  change _ ≤ Q.incidencePay hx (L.step i)
  rw [incidencePay,Site.Y,Bands.Region.Schedule.account,dite_eq_left (L.in_plan i)]
  dsimp only
  rw [ite_eq_left hs,ite_eq_left hd,shortLoss]
  have he := mul_le_mul_of_nonneg_right hβ (Q.high_bounds hx (L.in_plan i)).1
  rw [hb] at he ⊢
  change _ ≤ paperRates.b₁ * high (L.site i) (L.step i) +
    ((2*paperRates.b₀-paperRates.ω)*(L.trial i).b +
      ((Column.d:ℝ)*Q.deficit (L.step i) - (Column.share:ℝ)*Q.allocated (L.step i)))
  linarith only [he]

theorem primary_direction_funds (hn : openPrimary L i) :
    (Sites.β:ℝ)*shortLoss L i + (Column.d:ℝ)*mateDifference x (L.step i) ≤
      siteY L L.sideCredit i := by
  let Q := L.localPlan (L.site i)
  have hp := hn.1
  have h1 : (Column.share:ℝ) ≤ (Column.d:ℝ) := Rat.cast_le.mpr (by decide +kernel : Column.share ≤ Column.d)
  have h2 : (0:ℝ) ≤ Column.d := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.d)
  have h3 := mul_le_mul_of_nonneg_left (Q.primary_deficit hx (L.in_plan i) hp) h2
  linarith only [primary_incidence L i hn,h3,
    mul_le_mul_of_nonneg_right h1 (Q.bounded hx (L.in_plan i)).1]

theorem needy_later_funds (full : (L.localPlan (L.site i)).Full)
    {U : Piece (n+1)} (h : eligibleEnd L i U) (hn : ¬offersFinal L i U) :
    (Sites.β:ℝ)*shortLoss L i + (Column.d:ℝ)*(1-(fH:ℝ)-shortLoss L i) -
      (Column.share:ℝ)*Column.theta ≤ siteY L L.sideCredit i := by
  obtain ⟨v,hv,he,hl⟩ := needy_heavy L i full h
  let Q := L.localPlan (L.site i)
  let s := L.step i
  have hnf : v ∉ Q.final := fun hf => hn ⟨v,hf,he,hl⟩
  have hp := h.2.1.1
  have h₁ := Q.later_mate_gap hx (L.in_plan i) hp h.2.2.1.1 hv hnf
  have h₂ := Q.later_unallocated hx (L.in_plan i) hp h.2.2.1.1 hv hnf
  have h₃ := missingAt_le L i U
  rw [farLoss_eq] at h₃
  have g : 1-(fH:ℝ)-shortLoss L i ≤ Q.deficit s := by
    dsimp only [s]; linarith only [h₁,hl,h₃]
  have g' : 1-(fH:ℝ)-shortLoss L i-(Column.theta:ℝ) ≤ Q.deficit s - Q.allocated s := by
    dsimp only [s]; linarith only [h₂,hl,h₃]
  have hs : (0:ℝ) ≤ Column.share := paperRates.b₀_nn
  have hd : (0:ℝ) ≤ (Column.d:ℝ)-Column.share := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.d-Column.share)
  linarith only [primary_incidence L i h.2.1,mul_le_mul_of_nonneg_left g hd,
    mul_le_mul_of_nonneg_left g' hs]
end Reservations.Assembly
