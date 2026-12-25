import Reservations.SiteHeadSkipped
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Physical loss and restoration after summing the head chains
Clearing is counted before any traffic. The free terms for removed
members include the original incoming and outgoing volumes with a
negative sign. No target assignment or proposal score is assumed.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadT1 Cover Twins
open scoped Classical
set_option maxHeartbeats 4600000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "Q" => traffic hn C 𝔼 hc hK (T := T) W root
local notation "Y" => localMass hn C 𝔼 hc hK (T := T) W root
local notation "𝔻" => site_secondCost hn C L hc hK (T := T) W root
local notation "𝔾" => reachedLoss hn C 𝔼 hc hK (T := T) W root

def opened (U : Piece n) :=
  arrival hc d.u U * (rootOrRestore x root U - (inbound C U + outbound C L U))

def totalNeed : ℝ :=
  2 * chargeTotal hc d.u (roots c root) + 𝔾 +
    Grid.bill hc d.u L.removals (rootOrRestore x root) +
    ∑ U ∈ members c ∩ L.removals, opened C L hc root U

theorem total_bound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) :
    SiteNeedBound hn C L hc hK hn2 hT root (totalNeed hn C L hc hK (T := T) root) := by
  obtain ⟨g,hg,hdom,h⟩ := site_reached hn C L hc hK hn2 hT root W
  refine ⟨g,hg,hdom,h.trans ?_⟩
  have he : Grid.bill hc d.u (𝔼).removals (rootOrRestore x root) =
      Grid.bill hc d.u L.removals (rootOrRestore x root) +
      ∑ U ∈ members c ∩ L.removals, arrival hc d.u U * rootOrRestore x root U := by
    have h0 := active_sum hc (shift_ok d) (𝔼).removals (rootOrRestore x root)
    rw [empty_removals,inter_empty,sum_empty,add_zero] at h0
    unfold Grid.bill
    rw [empty_removals,h0,active_sum hc (shift_ok d) L.removals]
  have hh := clear_all C 𝔼 hc hK (T := T) root
  rw [he] at hh
  rw [attachment_members,totalNeed]
  simp only [opened,mul_sub,sum_sub_distrib]
  linarith only [hh]

theorem drop_paid :
    (∑ P : d.Region, P.price * Y (regionNode hn P)) ≤
      L.exterior + ∑ P : d.Region, P.price * 𝔻 P := by
  simp_rw [site_local_split hn C L hc hK (T := T) W root,mul_add,sum_add_distrib]
  exact add_le_add (site_first_paid hn C L hc hK W root) le_rfl

theorem reached_payment :
    (gamma:ℝ)*𝔾 ≤
      headCoeff * (L.exterior + ∑ P : d.Region, P.price * 𝔻 P) +
      (∑ U ∈ members c, (gamma:ℝ)*rho*(skipped hc d.u U * capQ L root U)) +
      (∑ U ∈ members c ∩ L.removals, skipReturn C hc U) +
      contCoeff * L.sumFinal (fun P U => P.outer U *
        Child.distribution (min (Grid.excess x P.P) (Grid.excess x U))) := by
  have hw := site_prefers C L hc hK (T := T) root
  have h₁ := mul_le_mul_of_nonneg_left (site_flow_paid hn C L hc hK (T := T) W root hw) cont_nn
  have h₂ := skipped_sum hn C L hc hK (T := T) W root hw
  have h₃ := mul_le_mul_of_nonneg_left (drop_paid hn C L hc hK (T := T) root) head_nn
  rw [reachedLoss_nodes]
  unfold three Bands.Schedules.sumFinal
  simp only [sum_add_distrib,mul_assoc (Column.mu:ℝ),mul_assoc (rho:ℝ),← mul_sum,HeadT1.sum_local]
  unfold headCoeff at h₃
  unfold contCoeff at h₁
  simp only [← mul_sum] at h₂
  linarith only [h₁,h₂,h₃]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.total_bound
#print axioms Reservations.Laminar.HeadSite.reached_payment
