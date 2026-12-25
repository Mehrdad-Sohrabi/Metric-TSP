import Reservations.SiteHeadTable
import Reservations.PaperIssued
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Purchasing on the diagram with directed attachment portions (§§7–8, 13)

All links use the same prescribed tree. Before selecting their retained
heads, the two orientations at an attachment are given the supplementary
interval portions. The charged threshold table is the one for these pools.
-/
noncomputable section
namespace Reservations.Assembly
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules Laminar
set_option maxHeartbeats 4300000
set_option maxRecDepth 10000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c)
    {hx : x ∈ subtourLP (n+1)} {s : ℚ}
    {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)

local notation "𝕃" => provided (ProjectionBound.band c x s hs) hx
local notation "𝕣" => Fin.last n

abbrev assignedDiagram (z : ℝ) :=
  diagramWith (Nat.succ_pos n) 𝕣 (fullLabels _ C (T := K₀))
    (paperHeadsWith_spec (Nat.succ_pos n) (keep := initKeep x 𝕣 (Retention.eta z))
      (htop := initKeep_top x 𝕣 _) (hsingle := initKeep_single x 𝕣 _)
      C (sitePortion (T := K₀) C) ht 𝕣)
    hn2 ht hc

theorem buy_at_sites {tab : Retention.Table} (need : SiteNeedOpen hc hx C ht hn2 tab)
    (signed : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      (assignedDiagram hc C ht hn2 z).SelectiveAt c) :
    BuyOpen hc 𝕃 ht C tab := by
  intro z hz cut
  apply siteFlows (Nat.succ_pos n) C 𝕃 hc ht hz hn2 ht 𝕣
  · exact Purchase.Offer.Diagram.projAt_of_selective _
      (diagramWith_nested (Nat.succ_pos n) 𝕣 _ _ hn2 ht hc) (signed z hz cut)
  · have h := need z hz cut
    unfold siteNeedOf at h
    rw [div_le_iff₀ J_pos',mul_comm (tab.value _)] at h
    exact h

end Reservations.Assembly
#print axioms Reservations.Assembly.buy_at_sites
