import Reservations.SiteNeedyCosts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Primary funds when the pair is retained
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount Incidence
set_option maxHeartbeats 1450000
set_option maxRecDepth 3600
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m)

theorem needy_rates : 0.48 ≤ (gamma:ℝ) ∧ (gamma:ℝ) ≤ 0.49 ∧
    0.365 ≤ (Column.theta:ℝ) ∧ (Column.theta:ℝ) ≤ 0.366 ∧
    0.276 ≤ (Sites.g₀:ℝ) ∧ (Sites.g₀:ℝ) ≤ 0.277 ∧
    2.46 ≤ (Sites.β:ℝ) ∧ 1.88 ≤ (Column.d:ℝ) := by
  have h := Grid.sc_le (by decide +kernel : 276/1000 ≤ Sites.g₀)
  have h' := Grid.sc_le (by decide +kernel : Sites.g₀ ≤ 277/1000)
  have hβ := Grid.sc_le (by decide +kernel : 246/100 ≤ Sites.β)
  have hd := Grid.sc_le (by decide +kernel : 188/100 ≤ Column.d)
  push_cast at h h' hβ hd
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [gamma,Column.t,Column.p,Column.J,mu,rho]
  · norm_num [gamma,Column.t,Column.p,Column.J,mu,rho]
  · norm_num [Column.theta]
  · norm_num [Column.theta]
  all_goals linarith only [h,h',hβ,hd]

theorem primary_simple (hn : openPrimary L i) :
    2.46*shortLoss L i + 1.88*mateDifference x (L.step i) ≤ siteY L L.sideCredit i := by
  obtain ⟨_,_,_,_,_,_,hβ,hd⟩ := needy_rates
  exact (add_le_add (mul_le_mul_of_nonneg_right hβ (shortLoss_nn L i))
      (mul_le_mul_of_nonneg_right hd ((L.localPlan _).mateDifference_nn (L.in_plan i)))).trans
    (primary_direction_funds L i hn)

theorem later_simple (full : (L.localPlan (L.site i)).Full)
    {U : Piece (n+1)} (h : eligibleEnd L i U) (hn : ¬offersFinal L i U) :
    0.91 + 0.56 * shortLoss L i ≤ siteY L L.sideCredit i := by
  have hb := Grid.sc_le (by decide +kernel : 56/100 ≤ Sites.β-Column.d)
  have hd := Grid.sc_le (by decide +kernel : 91/100 ≤ Column.d*(1-fH)-Column.share*Column.theta)
  push_cast at hb hd
  linarith only [hd,mul_le_mul_of_nonneg_right hb (shortLoss_nn L i),needy_later_funds L i full h hn]

theorem zero_simple (hp : L.Principal i) (hd : (L.localPlan (L.site i)).D ≤ 0) :
    1 + 2.46*shortLoss L i ≤ siteY L L.sideCredit i := by
  let Q := L.localPlan (L.site i)
  have hb := Q.primary_pay hx (L.in_plan i) hp
  rw [ite_eq_right hd.not_gt] at hb
  have hbp : 1 ≤ paperRates.Bp := by
    have h := Grid.sc_le (by decide +kernel : 1 ≤ Sites.Bp)
    simp only [Sites.Bp,Sites.ωb,Rates.Bp,paperRates] at h ⊢
    push_cast at h ⊢
    rw [mul_assoc 2] at h
    exact h
  have hb' : 2.46 ≤ 2*paperRates.b₀-paperRates.ω := by
    have hβ := needy_rates.2.2.2.2.2.2.1
    rw [Sites.β,Sites.ωb,Rat.cast_sub,Rat.cast_mul,show ((2:ℚ):ℝ) = 2 by norm_num] at hβ
    exact hβ
  have hn : 2.46 ≤ paperRates.b₁ := by change (2.46:ℝ) ≤ 2.6; norm_num
  change _ ≤ Q.incidencePay hx (L.step i)
  rw [shortLoss]
  change 1+2.46*(((L.step i).trial x).b+_) ≤ _
  have hv : 0 ≤ ((L.step i).trial x).b := (L.valid i).2.1
  linarith only [hb,hbp,mul_le_mul_of_nonneg_right hb' hv,
    mul_le_mul_of_nonneg_right hn (Q.high_bounds hx (L.in_plan i)).1]

theorem pair_short_le : pairShort L i ≤ shortLoss L i := by
  refine max_le (shortLoss_nn L i) ?_
  linarith only [needy_rates.2.2.1]

theorem pair_short_cut (hs : shortLoss L i ≤ (Column.theta:ℝ)) :
    pairShort L i ≤ 0.17 := max_le (by norm_num) (by linarith only [hs])

def openTotal (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m) :=
  openDemand L rx i (L.U i) + openDemand L rx i (L.V i)

theorem kept_simple (hi : selectedOpen L i) (hk : keepMate L i) :
    openTotal L rx i + 0.72*(freeOutput L i (L.U i) + freeOutput L i (L.V i)) ≤
      0.6695 + 0.49*shortLoss L i + 0.49*pairShort L i := by
  obtain ⟨hg,hg',_,_,_,hc,_,_⟩ := needy_rates
  have h0 : 0 ≤ pairShort L i := le_max_left ..
  have ht := add_nonneg (freeOutput_bounds L i (L.U i)).1 (freeOutput_bounds L i (L.V i)).1
  rw [openTotal]
  linarith only [both_kept_cost L rx i hi hk,hc,mul_le_mul_of_nonneg_right hg ht,
    mul_le_mul_of_nonneg_right hg' (shortLoss_nn L i),mul_le_mul_of_nonneg_right hg' h0]

theorem kept_later (hi : selectedOpen L i) (hk : keepMate L i)
    (full : (L.localPlan (L.site i)).Full) {U : Piece (n+1)}
    (he : eligibleEnd L i U) (hn : ¬offersFinal L i U) :
    openTotal L rx i ≤ siteY L L.sideCredit i := by
  have hs : shortLoss L i ≤ (Column.theta:ℝ) := by
    have h := he.2.2.2
    rw [missingAt] at h
    split at h
    · exact h
    rw [farLoss_eq] at h
    linarith only [h,(L.localPlan _).mateDifference_nn (L.in_plan i)]
  linarith only [kept_simple L rx i hi hk,later_simple L i full he hn,pair_short_cut L i hs,
    shortLoss_nn L i,(freeOutput_bounds L i (L.U i)).1,(freeOutput_bounds L i (L.V i)).1]

theorem kept_zero (hi : selectedOpen L i) (hk : keepMate L i)
    (hp : L.Principal i) (hd : (L.localPlan (L.site i)).D ≤ 0) :
    openTotal L rx i ≤ siteY L L.sideCredit i := by
  linarith only [kept_simple L rx i hi hk,zero_simple L i hp hd,pair_short_le L i,
    shortLoss_nn L i,(freeOutput_bounds L i (L.U i)).1,(freeOutput_bounds L i (L.V i)).1]

theorem kept_large (hi : selectedOpen L i) (hk : keepMate L i)
    (hn : openPrimary L i) (hs : (Column.theta:ℝ) ≤ shortLoss L i) :
    openTotal L rx i ≤ siteY L L.sideCredit i + 0.0295 := by
  have hm : pairShort L i = shortLoss L i - (Column.theta:ℝ) + 0.17 :=
    max_eq_right (by linarith only [hs])
  have h₁ := both_kept_cost L rx i hi hk
  rw [hm] at h₁
  have h₂ := Grid.sc_le (by decide +kernel :
    2*Sites.g₀+1155/10000+gamma*(Column.theta+17/100) ≤ Sites.β*Column.theta+295/10000)
  have h₃ : 2*(gamma:ℝ) ≤ (Sites.β:ℝ) :=
    by exact_mod_cast (by decide +kernel : 2*gamma ≤ Sites.β)
  have h₄ : 0 ≤ (Column.d:ℝ) := by linarith only [needy_rates.2.2.2.2.2.2.2]
  push_cast at h₂
  rw [openTotal]
  linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr hs),
    primary_direction_funds L i hn,mul_nonneg h₄ ((L.localPlan _).mateDifference_nn (L.in_plan i)),
    mul_nonneg gamma_nn (freeOutput_bounds L i (L.U i)).1,
    mul_nonneg gamma_nn (freeOutput_bounds L i (L.V i)).1]
end Reservations.Assembly
