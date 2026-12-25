import Reservations.SpokeAdvanceMatchedPeel
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Five matchings suffice for every ready U row. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Matching
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 850000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
variable {pay : Fin L.m → ℝ}
local notation "amt" => Early.Concentration.amount
local notation "raw" => Early.Concentration.totalAt
local notation "levy" => Early.Concentration.levy

open Bands.Region.Schedule

theorem five (R : Light L S) (big : ∀ i ∈ S, Strong L i) :
    ∃ col : Fin L.m → Fin 5, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → col i = col j →
      Disjoint (sockets L 0.025 i) (sockets L 0.025 j) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with empty|ne
    · subst S; exact ⟨fun _ => 0,by simp⟩
    obtain ⟨i,hi,deg⟩ := R.peel big ne
    have sub := erase_subset i S
    have light : Light L (S.erase i) :=
      ⟨⟨R.active.band,fun _ h => R.active.good _ (sub h),fun _ h => R.active.ready _ (sub h)⟩,
        fun _ h => R.anchor _ (sub h),fun _ h => R.small _ (sub h)⟩
    obtain ⟨c,ok⟩ := ih (S.erase i) (erase_ssubset hi) light (fun _ hj => big _ (sub hj))
    have lt : ((Light.adjacent L S i).image c).card < (univ : Finset (Fin 5)).card :=
      lt_of_le_of_lt (card_image_le.trans deg) (by simp)
    obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card lt
    have safe (j) (hj : j ∈ S) (ne : j ≠ i) (same : c j = t) :
        Disjoint (sockets L 0.025 i) (sockets L 0.025 j) := by
      by_contra conflict
      exact ht (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hj⟩,conflict⟩,same⟩)
    refine ⟨fun j => if j = i then t else c j,?_⟩
    intro j hj k hk ne eq
    by_cases ji : j = i
    · subst j
      simp only [eq_self,ite_true,if_neg ne.symm] at eq
      exact safe k hk ne.symm eq.symm
    by_cases ki : k = i
    · subst k
      simp only [eq_self,ite_true,if_neg ji] at eq
      exact (safe j hj ji eq).symm
    simp only [if_neg ji,if_neg ki] at eq
    exact ok j (mem_erase.mpr ⟨ji,hj⟩) k (mem_erase.mpr ⟨ki,hk⟩) ne eq

theorem five_retained (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (pay : Fin L.m → ℝ) :
    (∑ i ∈ retainedSites W pay, pay i) ≤ 12.55 * offerGain W := by
  let S := retainedSites W pay
  have R : Light L S :=
    ⟨retained_active W pay,fun i h => anchors W hc hT full (mem_filter.mp h).1,
      fun i h => small_levy W hc hT full h⟩
  have strong (i) (hi : i ∈ S) : Strong L i := by
    obtain ⟨mem,pos⟩ := mem_filter.mp hi
    obtain ⟨_,_,pr,ready⟩ := mem_filter.mp mem
    exact strong_left W hc hT full pr (R.anchor _ hi).split pos ready
  obtain ⟨col,ok⟩ := five R strong
  have h (j : Fin 5) : (∑ i ∈ S.filter (fun i => col i = j), pay i) ≤ 2.51 * offerGain W := by
    refine paid W hc hT full ?_ ?_ ?_
    · exact fun _ hi => (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2.2.1
    · exact fun _ hi => (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2.2.2
    intro i hi k hk ne
    exact ok i (mem_filter.mp hi).1 k (mem_filter.mp hk).1 ne
      ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
  have sum := sum_le_sum (s:=univ) (fun j _ => h j)
  rw [sum_fiberwise,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  refine sum.trans_eq ?_
  norm_num <;> ring

theorem five_payment (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (pay : Fin L.m → ℝ) :
    (∑ i ∈ quickSet W pay, max 0 (pay i)) ≤ 12.55 * offerGain W +
      18.55 * (Early.Concentration.credit L - Early.credit L) := by
  have budget : (∑ i ∈ quickSet W pay, boost L i) ≤
      18.55 * (Early.Concentration.credit L - Early.credit L) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => boost_nn L _)).trans_eq ?_
    rw [Early.Concentration.credit,Early.credit,← sum_sub_distrib,mul_sum]
    rfl
  refine le_trans ?_ (add_le_add (five_retained W hc hT full pay) budget)
  rw [retainedSites,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [max_eq_right (mem_filter.mp hi).2.1.le]
  split
  · exact le_add_of_nonneg_right (boost_nn L i)
  next low => rw [zero_add]; exact not_lt.mp low

theorem five_unpaid (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (pay : Fin L.m → ℝ) (A : Finset (Fin L.m)) :
    (∑ i ∈ A, max 0 (pay i)) ≤ (∑ i ∈ A \ quickSet W pay, max 0 (pay i)) +
      12.55 * offerGain W + 18.55 * (Early.Concentration.credit L - Early.credit L) := by
  have h := sum_le_sum_of_subset_of_nonneg
    (show A ∩ quickSet W pay ⊆ quickSet W pay from inter_subset_right)
    (f:=fun i => max 0 (pay i)) (fun _ _ _ => le_max_left ..)
  rw [← sum_inter_add_sum_sdiff A (quickSet W pay) (fun i => max 0 (pay i)),add_comm,add_assoc]
  exact add_le_add le_rfl (h.trans (five_payment W hc hT full pay))

end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.five_payment
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.five_unpaid

