import Reservations.CloudRestoreSiteBase
import Reservations.CloudAcyclicFee
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The geometric test makes the first capped tail free. At the mate
only a nongeometric muted endpoint may need additional payment. -/
noncomputable section
namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar
open Laminar.HeadSite.Access Bands.Region.Schedule
set_option maxHeartbeats 2000000
set_option maxRecDepth 8200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {Z : SiteRequests L} (H : Z.Selection) (C : ChildTrees d)
  (far : Fin L.m → Piece (n+1) → ℝ) (en : Fin L.m → Piece (n+1) → Prop)
local notation "𝕣" => Fin.last n
local notation "𝔼" => extraEnabled L en
local notation "𝕊" => H.stopAt far
local notation "δ" => paidDelta C L (𝕣) (𝔼) (𝕊)

theorem paid_geometric (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends)
    (hg : geometricStop L U) :
    (gamma:ℝ) * δ U + H.lowAt far en i U ≤ 0 := by
  by_cases hr : 𝕣 ∈ U
  · rw [paidDelta_root C L (𝕣) (𝔼) (𝕊) hr,lowAt,ite_eq_right (fun h => h.1 hr)]
    simp
  have zero : principalExcess L i U = 0 := by
    obtain ⟨j,hj,h⟩ := hg
    rw [L.no_repeat hj hu] at h
    exact max_eq_left (sub_nonpos.mpr h)
  by_cases hm : muted L (𝕣) (𝔼) (𝕊) U
  · have hb : δ U ≤ 0 := (paidDelta_muted C L (𝕣) (𝔼) (𝕊) i hu hm).trans
      ((min_le_right ..).trans ((min_le_left ..).trans_eq zero))
    have off := hm.2.2.2
    have stop := hm.2.2.1
    rw [extra_enabled en i hu] at off
    rw [H.stop_eq i hu] at stop
    rw [lowAt,ite_eq_right (fun h => h.2.2.elim off (fun h' => h' stop)),add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos gamma_nn hb
  have hb : δ U + HeadT1.restore (Grid.excess x U) ≤ 0 :=
    (paidDelta_live C L (𝕣) (𝔼) (𝕊) i hu hr hm).trans_le
      ((min_le_right ..).trans ((min_le_left ..).trans_eq zero))
  have hn := mul_le_mul_of_nonneg_left hb gamma_nn
  rw [lowAt]
  split <;> linarith only [hn,mul_nonneg gamma_nn (HeadT1.restore_nn (Grid.excess x U))]

theorem paid_mate (i : Fin L.m) :
    (gamma:ℝ) * δ (L.V i) + H.lowAt far en i (L.V i) ≤ H.mateFee C far en i := by
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  rw [H.mateFee_eq C far en i]
  by_cases hg : geometricStop L (L.V i)
  · rw [ite_eq_right (fun h => h.2.1 hg)]
    exact H.paid_geometric C far en i hv hg
  rw [lowAt,ite_eq_right (fun h => hg h.2.1),add_zero]
  by_cases hr : 𝕣 ∈ L.V i
  · rw [paidDelta_root C L (𝕣) (𝔼) (𝕊) hr,ite_eq_right (fun h => h.1 hr),mul_zero]
  by_cases hm : muted L (𝕣) (𝔼) (𝕊) (L.V i)
  · have he : principalExcess L i (L.V i) =
        max 0 (mateDifference x (L.step i) - (L.trial i).z) := by
      rw [principalExcess,mateDifference]
      change max 0 (cutSum x (L.step i).V - pairSum x (L.step i).V ((L.step i).C.biUnion id) - 1) =
        max 0 (_ - (1 - pairSum x (L.step i).U (L.step i).V - ((L.step i).trial x).b))
      congr 1
      ring
    rw [ite_eq_left ⟨hr,hg,hm.2.2.2,hm.2.2.1⟩,← he]
    exact mul_le_mul_of_nonneg_left (paidDelta_muted C L (𝕣) (𝔼) (𝕊) i hv hm) gamma_nn
  have hrem : L.V i ∈ L.removals := mem_biUnion.mpr ⟨i,mem_univ _,hv⟩
  rw [ite_eq_right (fun h => hm ⟨hrem,hr,h.2.2.2,h.2.2.1⟩)]
  have hb := (paidDelta_live C L (𝕣) (𝔼) (𝕊) i hv hr hm).trans_le (min_le_left ..)
  exact mul_nonpos_of_nonneg_of_nonpos gamma_nn (by linarith only [hb])

theorem paid_site_sum (hc : IsMetric c) :
    (gamma:ℝ) * (∑ U ∈ members c ∩ L.removals, arrival hc d.u U * δ U) +
      atSites L (H.lowRefund far en) ≤ atSites L (H.mateFee C far en) := by
  rw [L.sum_removed hc,mul_sum,atSites,atSites,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have h := add_le_add (H.paid_geometric C far en i hu (tested_stops L i))
    (H.paid_mate C far en i)
  rw [lowRefund]
  linarith only [mul_le_mul_of_nonneg_left h (sitePrice_nonneg L i)]

end Reservations.Assembly.SiteRequests.Selection
#print axioms Reservations.Assembly.SiteRequests.Selection.paid_site_sum
