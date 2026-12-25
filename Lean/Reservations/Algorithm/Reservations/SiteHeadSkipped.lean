import Reservations.SiteHeadTraffic
import Reservations.SiteHeadChildren
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Skipped levels during a supplementary arrival
At a removed member the traffic is at most both its incident volume
and the threshold-weighted cut. Half the initial volume at the skipped
rates is already reserved by the ordinary loss estimate. The remaining
part fits the removed-member gap at the published constants.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadT1
open scoped Classical
set_option maxHeartbeats 4300000
set_option maxRecDepth 5200

theorem removed_skip {k e I Q : ℝ} (hk : 0 ≤ k) (he : 0 ≤ e)
    (hcut : Q ≤ (2+e)*Child.distribution e) (hI : Q ≤ I) :
    (gamma:ℝ)*rho*(k*Q) ≤ removedGap k e + (gamma:ℝ)*rho*k*(I/2) := by
  have hn : 0 ≤ (gamma:ℝ)*rho*k :=
    mul_nonneg (mul_nonneg gamma_nn (by norm_num [rho])) hk
  unfold removedGap
  split
  · rename_i hy
    have h : Q ≤ 613*e := by
      have h1 : Child.distribution e ≤ 154*e := min_le_right _ _
      have h2 : 2+e ≤ 3 := by norm_num [y0] at hy; linarith only [hy]
      linarith only [he,hcut,mul_le_mul h2 h1 (F_nn he) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left h hn,mul_le_mul_of_nonneg_left hI hn]
  have h : Q ≤ 2+e := hcut.trans (mul_le_of_le_one_right (add_nonneg zero_le_two he) (F_le _))
  linarith only [mul_le_mul_of_nonneg_left h hn,mul_le_mul_of_nonneg_left hI hn,
    mul_nonneg hn (add_nonneg zero_le_two he)]

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Piece n → ℝ) (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "Q" => traffic hn C 𝔼 hc hK (T := T) W root
local notation "k" => skipped hc d.u

theorem empty_prefers : PrefersRemaining C 𝔼 W := by
  intro i b U V h
  rw [empty_removals] at h
  exact (notMem_empty U h).elim

def skipReturn (U : Piece n) :=
  removedGap (k U) (Grid.excess x U) + (gamma:ℝ)*rho*(k U)*(inbound C U/2)

include hx in
theorem skipReturn_nn {U : Piece n} (hU : U ∈ members c) :
    0 ≤ skipReturn (d := d) C hc U := by
  have hk := (prices_nn hc (shift_ok d) hU).2.2.1
  exact add_nonneg (removed_gap_nn hk (Grid.excess_nn hx hU))
    (mul_nonneg (mul_nonneg (mul_nonneg gamma_nn (by norm_num [rho])) hk)
      (div_nonneg (inbound_nn C hx U) zero_le_two))

theorem skipped_node (hw : PrefersRemaining C L W) {U : Piece n} (hU : U ∈ members c) :
    (gamma:ℝ)*rho*(k U * onGrid d hn Q U) ≤ (gamma:ℝ)*rho*(k U * capQ L root U) +
      if U ∈ L.removals then skipReturn C hc U else 0 := by
  have hk := (prices_nn hc (shift_ok d) hU).2.2.1
  have he := Grid.excess_nn hx hU
  have hg : 0 ≤ (gamma:ℝ)*rho := mul_nonneg gamma_nn (by norm_num [rho])
  unfold onGrid
  split
  · rename_i hu
    let A : (𝔽).Node := ⟨U,hu⟩
    have hcap := traffic_cap hn C 𝔼 hc hK (T := T) W root A (empty_prefers C W)
    change Q A ≤ capQ 𝔼 root U at hcap
    simp only [capQ,empty_removals,notMem_empty,or_false] at hcap
    by_cases hm : U ∈ L.removals
    · have hcut : Q A ≤ (2+Grid.excess x U)*Child.distribution (Grid.excess x U) := by
        refine hcap.trans ?_
        split
        · exact mul_nonneg (add_nonneg zero_le_two he) (F_nn he)
        exact le_rfl
      have hI := (removed_traffic hn C L hc hK (T := T) W root (A := A) hw hm).trans
        (mul_le_of_le_one_right (inbound_nn C hx U) (F_le _))
      rw [capQ,ite_eq_left (.inr hm),mul_zero,mul_zero,zero_add,ite_eq_left hm]
      exact removed_skip hk he hcut hI
    simp only [hm,↓reduceIte,add_zero,capQ,or_false]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap hk) hg
  rw [mul_zero,mul_zero]
  exact add_nonneg (mul_nonneg hg (mul_nonneg hk (capQ_nn L root (member_info hU).1)))
    (by split; exacts [skipReturn_nn (hx := hx) C hc hU,le_rfl])

theorem skipped_sum (hw : PrefersRemaining C L W) :
    (gamma:ℝ)*rho*(∑ A : (𝔽).Node, k A.val * Q A) ≤
    (∑ U ∈ members c, (gamma:ℝ)*rho*(k U * capQ L root U)) +
    (∑ U ∈ members c ∩ L.removals, skipReturn C hc U) := by
  have hz : ∀ B : (𝔽).Node, B.val = univ ∨ (∃ v, B.val = {v}) → Q B = 0 := by
    intro B h
    exact (zero_node hn C 𝔼 hc hK W root B
      (Or.imp (fun he : B.val = univ => he.symm ▸ mem_univ root) id h)).1
  rw [sum_grid hn hc _ _ hz,mul_sum,← filter_mem_eq_inter,sum_filter,← sum_add_distrib]
  exact sum_le_sum fun U hU => skipped_node hn C L hc hK W root hw hU

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.skipped_sum
