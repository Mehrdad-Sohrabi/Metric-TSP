import Reservations.SiteFarthest
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Incidence funds for the farthest contact, §12 -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Incidence
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

/-- Incident mass available for a later contact after paying D′. -/
def laterFund (i : Fin L.m) :=
  (L.localPlan (L.site i)).deficit (L.step i) - mateDifference x (L.step i)

theorem laterFund_nn (i : Fin L.m) (hp : (L.step i).increase (L.site i) = 0) :
    0 ≤ laterFund L i := by
  let q := L.localPlan (L.site i)
  unfold laterFund
  linarith only [q.primary_deficit hx (L.in_plan i) hp,(q.bounded hx (L.in_plan i)).1]

theorem farLoss_eq (i : Fin L.m) :
    farLoss (L.site i) (L.step i) = shortLoss L i + mateDifference x (L.step i) := by
  unfold farLoss shortLoss
  change (L.trial i).b + _ + _ = _
  ring

theorem shortLoss_nn (i : Fin L.m) : 0 ≤ shortLoss L i :=
  add_nonneg (L.valid i).2.1 ((L.localPlan (L.site i)).high_bounds hx (L.in_plan i)).1

theorem farLoss_nn (i : Fin L.m) : 0 ≤ farLoss (L.site i) (L.step i) := by
  rw [farLoss_eq]
  exact add_nonneg (shortLoss_nn L i) ((L.localPlan (L.site i)).mateDifference_nn (L.in_plan i))

theorem price_gamma : 0.845-(gamma:ℝ) ≤ (gamma:ℝ) ∧ (gamma:ℝ) ≤ 1 ∧
    (gamma:ℝ) ≤ 0.845 ∧ 1 ≤ (d:ℝ) := by
  have h₁ := Grid.sc_le (by decide +kernel : 845/1000-gamma ≤ gamma)
  have h₂ := Grid.sc_le (by decide +kernel : gamma ≤ 845/1000)
  have h₃ := Grid.sc_le (by decide +kernel : 1 ≤ d)
  push_cast at h₁ h₂ h₃
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₂],h₃⟩

theorem primary_spend (i : Fin L.m) (hs : highSecond L i = false)
    (hp : (L.step i).increase (L.site i) = 0) (hd : 0 < (L.localPlan (L.site i)).D) :
    (d:ℝ)*farLoss (L.site i) (L.step i) +
      (gamma:ℝ)*laterFund L i ≤ highSurplus L rx i - highOutstanding L rx i := by
  let q := L.localPlan (L.site i)
  have hin := L.in_plan i
  have h := q.primary_pay hx hin hp
  have he : q.incidencePay hx (L.step i) = siteY L L.sideCredit i := rfl
  rw [he,ite_eq_left hd] at h
  have hm : (d:ℝ) ≤ paperRates.b₁ := by
    change (d:ℝ) ≤ 2.6
    have he := Grid.sc_le (by decide +kernel : d ≤ 26/10)
    push_cast at he
    linarith only [he]
  have hb : (d:ℝ)+(Sites.ω:ℝ) ≤ 2*paperRates.b₀-paperRates.ω := by
    change _ ≤ 2*(Column.share:ℝ)-((Column.rho/Column.v:ℚ):ℝ)
    exact_mod_cast (by decide +kernel : d+Sites.ω ≤ 2*Column.share-Column.rho/Column.v)
  have hf : (gamma:ℝ) ≤ paperRates.d-paperRates.b₀ := by
    change _ ≤ (d:ℝ)-(Column.share:ℝ)
    exact_mod_cast (by decide +kernel : gamma ≤ d-Column.share)
  have fh := mul_le_mul_of_nonneg_right hf (laterFund_nn L i hp)
  have mh := mul_le_mul_of_nonneg_right hm (q.high_bounds hx hin).1
  have bh := mul_le_mul_of_nonneg_right hb (L.valid i).2.1
  have hh : highCommon L rx i = highJ L i := by simp [high_common_eq,hs]
  have hc : componentFees L i = 0 := by simp [componentFees,hp]
  rw [highSurplus,hc,hh,farLoss_eq]
  change paperRates.b₁ * high (L.site i) (L.step i) +
    (2*paperRates.b₀-paperRates.ω)*(L.trial i).b +
      ((d:ℝ)*mateDifference x (L.step i) + (paperRates.d-paperRates.b₀)*laterFund L i) ≤ _ at h
  unfold shortLoss
  linarith only [fh,mh,bh,h,(high_J_bound L i).1]

theorem primary_far_spend (i : Fin L.m) (hs : highSecond L i = false)
    (hp : (L.step i).increase (L.site i) = 0) (hd : 0 < (L.localPlan (L.site i)).D) :
    (gamma:ℝ)*shortLoss L i + farLoss (L.site i) (L.step i) + (gamma:ℝ)*laterFund L i ≤
      highSurplus L rx i - highOutstanding L rx i := by
  have hh : 1+(gamma:ℝ) ≤ (d:ℝ) := by exact_mod_cast (by decide +kernel : 1+gamma ≤ d)
  have hf := mul_le_mul_of_nonneg_right hh (farLoss_nn L i)
  have he := mul_nonneg gamma_nn ((L.localPlan (L.site i)).mateDifference_nn (L.in_plan i))
  have hm := primary_spend L rx i hs hp hd
  rw [farLoss_eq] at hf hm ⊢
  linarith only [hf,he,hm]

end Reservations.Assembly
