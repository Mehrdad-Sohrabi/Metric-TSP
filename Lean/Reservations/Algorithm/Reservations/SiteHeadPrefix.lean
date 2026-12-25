import Reservations.SiteHeadShadow
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The whole-chain loss estimate for the supplementary pools
Both orientations are evaluated on the same schedule. The attachment
volume is subtracted once, before the clearing and the reached losses.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins
set_option maxHeartbeats 4700000
set_option maxRecDepth 5400

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
local notation "𝔼" => everyEdge d hx
local notation "𝔸" => attachmentTotal C L hc hK (T := T)

theorem site_reached (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    SiteNeedBound hn C L hc hK hn2 hT root
      (clearedTotal C 𝔼 hc hK (T := T) root +
      reachedLoss hn C 𝔼 hc hK (T := T) W root +
      (∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C 𝔼 hc hK root (portionAt (T := T) C 𝔼 hc hK) U *
          HeadT1.restore (cutSum (splitPoint x root) U - 2)) - 𝔸) := by
  let f z := siteNeedOf hn C L hc hK hn2 hT root (initKeep x root (Retention.eta z))
      (initKeep_top x root _) (initKeep_single x root _) z
  let a := prefixTotal hn C 𝔼 hc hK (T := T) W root
  have ha := prefixTotal_integrable hn C 𝔼 hc hK (T := T) W root
  have he := intervalIntegrable_const (a := (0:ℝ)) (b := (1:ℝ))
    (μ := MeasureTheory.volume) (c := 𝔸)
  have h := needBound_core_tight x root f (fun z => a z - 𝔸) (ha.sub he)
    (univ.image (paperTail C (T := T))) _
    (sigmaPos_nonneg C 𝔼 hc hK root (portionAt (T := T) C 𝔼 hc hK))
  have hh : ∀ z ∈ Set.Ioo (0:ℝ) 1,
      f z ≤ (a z - 𝔸) + ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C 𝔼 hc hK root (portionAt (T := T) C 𝔼 hc hK) U *
          max 0 (PrimaryFlow.Program.volumeCap x root z U) := by
    intro z _
    refine (siteNeedOf_le hn C L hc hK hn2 hT root _ _ _ z).trans ?_
    rw [site_loss,site_sigma]
    refine add_le_add (sub_le_sub ?_ le_rfl) le_rfl
    exact (paperPool_loss_le_chainLoss hn C 𝔼 hc hK hT root W).trans
      (chainLoss_le_prefixTotal hn C 𝔼 hc hK (T := T) W root z)
  obtain ⟨g,hg,hdom,hint⟩ := h hh
  refine ⟨g,hg,hdom,hint.trans ?_⟩
  rw [intervalIntegral.integral_sub ha he,intervalIntegral.integral_const,smul_eq_mul,
    sub_zero,one_mul]
  have hp := prefixTotal_integral_le hn C 𝔼 hc hK (T := T) W root
  rw [prefixCost_eq] at hp
  linarith only [hp]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.site_reached
