import Reservations.SpokeAdvanceOrientRows
import Reservations.SpokeAdvanceMateStrong
import Reservations.SpokeAdvanceSlotColor
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Each site pays only for its own color positions. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Orient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}


open Route Bypass Matching Bands.Region.Schedule
variable {a b : Fin L.m → Fin (n+1)} {edge : Fin L.m → Label (n+1)}
  {S : Finset (Fin L.m)} {pay : Fin L.m → ℝ}


theorem weighted_retained (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (pay : Fin L.m → ℝ) :
    (∑ i ∈ liveSites W pay, (pay i - boost L i)) ≤ 10.04 * tourRoom W := by
  let S := liveSites W pay
  have row (i) (hi : i ∈ S) : 0 < pay i ∧ Mate.Tight W pay i ∧ possible L i :=
    (mem_filter.mp (mem_filter.mp hi).1).2
  have A : Active L S 0.025 := ⟨by constructor <;> norm_num,fun i h => (row i h).2.1.1.far,
    fun i h => scene (row i h).2.2⟩
  have X (i) (hi : i ∈ S) : AnchorSets L i :=
    scene_anchors W hc hT full (row _ hi).2.1.1 (A.ready _ hi)
  have R : Light L S :=
    ⟨A,X,fun _ h => levy_of_split W hc hT (row _ h).2.1.1 (X _ h).split (mem_filter.mp h).2⟩
  have big (i) (hi : i ∈ S) : Strong L i := by
    rcases (row _ hi).2.2 with le|ri
    · exact strong_left W hc hT full (row _ hi).2.1.1 (X _ hi).split (mem_filter.mp hi).2 le
    exact strong_reversed W hc hT full (row _ hi).2.1 (X _ hi).split (mem_filter.mp hi).2 ri
  obtain ⟨col,size,ok⟩ := Light.assign R big
  have h (j : Fin 40) : (∑ i ∈ S.filter (fun i => j ∈ col i), pay i) ≤ 2.51 * tourRoom W := by
    refine paid W hc hT full hn unit ?_ ?_ ?_
    · exact fun i hi => (row i (mem_filter.mp hi).1).2.1
    · exact fun i hi => (row i (mem_filter.mp hi).1).2.2
    intro i hi k hk ne
    exact ok i (mem_filter.mp hi).1 k (mem_filter.mp hk).1 ne j
      (mem_filter.mp hi).2 (mem_filter.mp hk).2
  have bound := sum_le_sum (s:=univ) (fun j _ => h j)
  rw [Light.count_colors col size pay,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  have total := sum_le_sum (s:=S) fun i hi =>
    Light.debit hc hT (row i hi).2.1.1 (X i hi).split
  rw [sum_add_distrib,←mul_sum,←mul_sum] at total
  change (∑ i ∈ S, (pay i - boost L i)) ≤ _
  rw [sum_sub_distrib]
  push_cast at bound
  linarith only [bound,total]

theorem weighted_payment (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (pay : Fin L.m → ℝ) :
    (∑ i ∈ allSites W pay, max 0 (pay i)) ≤ 10.04 * tourRoom W +
      18.55 * (Early.Concentration.credit L - Early.credit L) := by
  have budget : (∑ i ∈ allSites W pay, boost L i) ≤
      18.55 * (Early.Concentration.credit L - Early.credit L) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => boost_nn L _)).trans_eq ?_
    rw [Early.Concentration.credit,Early.credit,← sum_sub_distrib,mul_sum]
    rfl
  refine le_trans ?_ (add_le_add (weighted_retained W hc hT full hn unit pay) budget)
  rw [liveSites,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [max_eq_right (mem_filter.mp hi).2.1.le]
  split
  · exact (sub_add_cancel _ _).symm.le
  next low => rw [zero_add]; exact not_lt.mp low

theorem weighted_unpaid (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (pay : Fin L.m → ℝ) (A : Finset (Fin L.m)) :
    (∑ i ∈ A, max 0 (pay i)) ≤ (∑ i ∈ A \ allSites W pay, max 0 (pay i)) +
      10.04 * tourRoom W + 18.55 * (Early.Concentration.credit L - Early.credit L) := by
  have h := sum_le_sum_of_subset_of_nonneg
    (show A ∩ allSites W pay ⊆ allSites W pay from inter_subset_right)
    (f:=fun i => max 0 (pay i)) (fun _ _ _ => le_max_left ..)
  rw [← sum_inter_add_sum_sdiff A (allSites W pay) (fun i => max 0 (pay i)),add_comm,add_assoc]
  exact add_le_add le_rfl (h.trans (weighted_payment W hc hT full hn unit pay))


end Reservations.Assembly.Discount.Cutoff.Orient
#print axioms Reservations.Assembly.Discount.Cutoff.Orient.weighted_unpaid


