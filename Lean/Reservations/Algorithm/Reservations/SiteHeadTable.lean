import Reservations.MixedHeadExact
import Reservations.NeedSite
import Reservations.CloudProvider
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Retention table for the physical supplementary directions
The paid edges use the whole scaled pool of low labels, including
the site attachments. The choice of score in the head ledger may
then be made independently of the retention table.
-/
noncomputable section
namespace Reservations.Assembly
open TSPGap RecursiveTSP Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Review
set_option maxHeartbeats 4600000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕟" => Nat.succ_pos n

def SiteNeedOpen (tab : Retention.Table) : Prop :=
  ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    siteNeedOf 𝕟 C 𝕃 hc ht hn2 ht 𝕣 (initKeep x 𝕣 (Retention.eta z))
      (initKeep_top x 𝕣 _) (initKeep_single x 𝕣 _) z ≤ tab.value z

def siteHeadCharge (q X β : ℝ) : ℝ :=
    (gamma:ℝ)*X + ((cQ:ℝ)*(𝕃).candidateFee - (extCost:ℝ)*q) -
    ((mu:ℝ)*gamma*(𝕃).exterior + 2*((cQ:ℝ)+gamma)*chargeTotal hc (𝔇).u (roots c 𝕣) +
      (poleCost:ℝ)*(3/2-β+precision) +
      (Ggap:ℝ)*skippedExcess hc x (𝔇).u +
      bill hc (𝔇).u (𝕃).removals (fun U => Child.head (Child.coeff (Grid.excess x U)) (Grid.excess x U)))

theorem site_head_rows {X : ℝ} (bound : SiteNeedBound 𝕟 C 𝕃 hc ht hn2 ht 𝕣 X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ tab, SiteNeedOpen hc hx C ht hn2 tab ∧ ∀ q β,
      headAt hc 𝕃 tab q β ≤ siteHeadCharge (s := s) (hs := hs) hc hx q X β + (gamma:ℝ)*ε := by
  obtain ⟨tab,dom,havg⟩ := siteNeed_table_of_bound 𝕟 C 𝕃 hc ht hn2 ht 𝕣 bound hε
  refine ⟨tab,?_,?_⟩
  · intro z hz _
    unfold siteNeedOf
    rw [div_le_iff₀ J_pos',mul_comm (tab.value _)]
    exact dom z ⟨hz.1,hz.2.le⟩
  intro q β
  unfold headAt siteHeadCharge
  linarith only [mul_le_mul_of_nonneg_left havg HeadPole.gamma_nn]

end Reservations.Assembly
#print axioms Reservations.Assembly.site_head_rows
