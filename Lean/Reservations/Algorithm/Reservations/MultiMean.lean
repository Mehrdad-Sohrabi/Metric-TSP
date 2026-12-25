import Reservations.SingleExit

/-!
# Simultaneously averaging single-exit exchanges

All candidates refer to the same sampled tree and the same two root
labels. A simultaneous exchange theorem supplies one tour per sample.
Linearity of the finite average then allows us to add the expected
savings even if the candidate events are dependent. In particular
we never add bounds proved for different tours.

The last result uses a nonnegative lower bound even when a proposed
discount or the singleton probability estimate is negative.
-/

noncomputable section
namespace Reservations.Exterior.Trees
open Finset TSPGap Exchange

variable {n : ℕ} {c x : Vec (n+1)} {I : Type*}

/-- Interchange the sum of scores with all three draws. -/
theorem splitMean_sum (hx : x ∈ subtourLP (n+1)) (q : Law (Sample n))
    (S : Finset I) (f : I → Sample n → RootLabel n → RootLabel n → ℝ) :
    splitMean hx q (fun T i j => ∑ k ∈ S, f k T i j) =
      ∑ k ∈ S, splitMean hx q (f k) := by
  let r := rootLaw hx
  have inner (T : Sample n) (i : RootLabel n) :
      r.avg (fun j => ∑ k ∈ S, f k T i j) = ∑ k ∈ S, r.avg (f k T i) :=
    r.avg_sum S (fun k => f k T i)
  have middle (T : Sample n) :
      r.avg (fun i => r.avg (fun j => ∑ k ∈ S, f k T i j)) =
        ∑ k ∈ S, r.avg (fun i => r.avg (f k T i)) := by
    simp_rw [inner]
    exact r.avg_sum S (fun k i => r.avg (f k T i))
  unfold splitMean
  change q.avg (fun T => r.avg (fun i => r.avg (fun j => ∑ k ∈ S, f k T i j))) = _
  simp_rw [middle]
  exact q.avg_sum S (fun k T => r.avg (fun i => r.avg (f k T i)))

theorem splitMean_mono (hx : x ∈ subtourLP (n+1)) (q : Law (Sample n))
    {f g : Sample n → RootLabel n → RootLabel n → ℝ}
    (h : ∀ T i j, f T i j ≤ g T i j) :
    splitMean hx q f ≤ splitMean hx q g :=
  q.avg_mono (fun T => (rootLaw hx).avg_mono fun i => (rootLaw hx).avg_mono (h T i))

/-- Average the score of a simultaneous exchange over an arbitrary
    finite selection of regions. The distribution must have the
    prescribed marginals but need not be a maximum-entropy limit. -/
theorem simultaneous_mean (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (S : Finset I) (f : I → Sample n → RootLabel n → RootLabel n → ℝ)
    (hsample : ∀ T i j, TourAt c
      (sampleCost c T i j + lpCost c x / 2 - ∑ k ∈ S, f k T i j)) :
    TourAt c (3/2 * lpCost c x - ∑ k ∈ S, splitMean hx (asLaw μ) (f k)) := by
  rw [← splitMean_sum]
  exact tour_from_sample_score hx μ _ hsample

namespace Candidate
variable (d : Candidate c x)

/-- The part of the reward that can actually be collected. -/
def positiveReward (T : Sample n) (i j : RootLabel n) := max 0 (d.reward T i j)

theorem positive_mean_nonneg (hx : x ∈ subtourLP (n+1)) (q : Law (Sample n)) :
    0 ≤ splitMean hx q d.positiveReward := by
  have h := splitMean_mono hx q (f := fun _ _ _ => 0) (g := d.positiveReward)
    (fun _ _ _ => le_max_left _ _)
  simpa only [splitMean,Law.avg_const] using h

theorem probability_le_mean (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (he : excess x d.P < 2) :
    d.s * (1 - d.b - d.ρ * repairs μ d.P d.U) * d.probability hx μ ≤
      splitMean hx (asLaw μ) d.positiveReward := by
  have hp := tree_probability_pos hx μ d.P (d.left.mono d.sub) he
  rw [← d.reward_factor hx μ hμ hp]
  exact splitMean_mono hx _ (fun _ _ _ => le_max_right _ _)

theorem discount_le_mean (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (he : excess x d.P < 2) :
    d.s * d.discount * d.probability hx μ ≤ splitMean hx (asLaw μ) d.positiveReward := by
  obtain ⟨_,hgain,heq⟩ := repair_mean hx μ hμ d.P d.U d.sub d.right he
  have hrep : repairs μ d.P d.U ≤ 1 - d.b + (excess x d.P + excess x d.U)/2 := by
    unfold Candidate.b
    linarith only [hgain,heq]
  apply le_trans _ (d.probability_le_mean hx μ hμ he)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hrep d.extra) _) d.base)
    (d.probability_nonneg hx μ)

theorem saving_le_mean (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (he : excess x d.P < 2) (hd : 0 ≤ d.discount) :
    d.saving ≤ splitMean hx (asLaw μ) d.positiveReward :=
  le_trans (mul_le_mul_of_nonneg_left (d.sole_bound hx μ hμ) (mul_nonneg d.base hd))
    (d.discount_le_mean hx μ hμ he)

/-- Eliminate spurious positive products of two negative lower bounds. -/
def clippedSaving := d.s * max 0 d.discount * max 0 (d.b*(1-d.b)-excess x d.P/2)

theorem clipped_le_mean (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) :
    d.clippedSaving ≤ splitMean hx (asLaw μ) d.positiveReward := by
  unfold clippedSaving
  have h0 := d.positive_mean_nonneg hx (asLaw μ)
  rcases le_total d.discount 0 with h | h
  · simpa only [max_eq_left h,mul_zero,zero_mul] using h0
  rw [max_eq_right h]
  rcases le_total (d.b*(1-d.b)-excess x d.P/2) 0 with hb | hb
  · simpa only [max_eq_left hb,mul_zero] using h0
  rw [max_eq_right hb]
  have he : excess x d.P < 2 := by nlinarith only [hb,sq_nonneg (d.b-1/2)]
  exact d.saving_le_mean hx μ hμ he h

end Candidate

variable [Fintype I] (d : I → Candidate c x)

/-- Exact mean of the signed rewards. Retaining only positive proposals
    gives at least this much expected saving on the same sample. -/
theorem multi_factor (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (he : ∀ k, excess x (d k).P < 2) :
    splitMean hx (asLaw μ) (fun T i j => ∑ k, (d k).reward T i j) =
      ∑ k, (d k).s * (1 - (d k).b - (d k).ρ * repairs μ (d k).P (d k).U) *
        (d k).probability hx μ := by
  rw [splitMean_sum hx (asLaw μ) univ (fun k => (d k).reward)]
  refine sum_congr rfl fun k _ => (d k).reward_factor hx μ hμ ?_
  exact tree_probability_pos hx μ _ ((d k).left.mono (d k).sub) (he k)

/-- Probability formula with the exact conditional cost of each repair. -/
theorem multi_probability (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (he : ∀ k, excess x (d k).P < 2)
    (hsample : ∀ (T : Sample n) (i j : RootLabel n), TourAt c
      (sampleCost c T i j + lpCost c x / 2 - ∑ k, max 0 ((d k).reward T i j))) :
    TourAt c (3/2 * lpCost c x -
      ∑ k, (d k).s * (1 - (d k).b - (d k).ρ * repairs μ (d k).P (d k).U) *
        (d k).probability hx μ) := by
  rw [← multi_factor d hx μ hμ he]
  refine tour_from_sample_score hx μ _ fun T i j => (hsample T i j).mono ?_
  exact sub_le_sub_left (sum_le_sum fun k _ => le_max_right _ _) _

/-- Probability formula with the repair cost bounded by LP excesses. -/
theorem multi_discount (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (he : ∀ k, excess x (d k).P < 2)
    (hsample : ∀ (T : Sample n) (i j : RootLabel n), TourAt c
      (sampleCost c T i j + lpCost c x / 2 - ∑ k, max 0 ((d k).reward T i j))) :
    TourAt c (3/2 * lpCost c x - ∑ k, (d k).s * (d k).discount * (d k).probability hx μ) := by
  refine (simultaneous_mean hx μ univ (fun k => (d k).positiveReward) hsample).mono ?_
  exact sub_le_sub_left (sum_le_sum fun k _ => (d k).discount_le_mean hx μ hμ (he k)) _

/-- Only samples with a strictly positive total saving require edits.
    On other samples the connected unedited graph suffices. -/
theorem active_samples (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (hactive : ∀ (T : Sample n) (i j : RootLabel n),
      0 < ∑ k, max 0 ((d k).reward T i j) → TourAt c
        (sampleCost c T i j + lpCost c x / 2 - ∑ k, max 0 ((d k).reward T i j)))
    (T : Sample n) (i j : RootLabel n) :
    TourAt c (sampleCost c T i j + lpCost c x / 2 - ∑ k, max 0 ((d k).reward T i j)) := by
  rcases lt_or_ge 0 (∑ k, max 0 ((d k).reward T i j)) with h | h
  · exact hactive T i j h
  rw [← sampled_cost]
  exact (no_reservation (by omega) hc hx _ (sampled_connected T i j)
    (sampled_loopless T i j)).mono (by linarith only [h])

/-- A version with no excess or discount assumptions. Each term whose
    probability or discount estimate is negative contributes zero. -/
theorem multi_clipped (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (hactive : ∀ (T : Sample n) (i j : RootLabel n),
      0 < ∑ k, max 0 ((d k).reward T i j) → TourAt c
        (sampleCost c T i j + lpCost c x / 2 - ∑ k, max 0 ((d k).reward T i j))) :
    TourAt c (3/2 * lpCost c x - ∑ k, (d k).clippedSaving) := by
  obtain ⟨μ₀⟩ := exists_treeDist_of_inTreePolytope hn (internal_polytope hx)
  obtain ⟨μ,hμ⟩ := exists_maxEntropyLimit hn μ₀
  refine (simultaneous_mean hx μ univ (fun k => (d k).positiveReward)
    (active_samples d hn hc hx hactive)).mono ?_
  exact sub_le_sub_left (sum_le_sum fun k _ => (d k).clipped_le_mean hx μ hμ) _

/-- Sum the LP savings for a family of simultaneous single-exit exchanges.
    Disjointness enters through the construction of the sample tours. -/
theorem multi_mean (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (he : ∀ k, excess x (d k).P < 2) (hd : ∀ k, 0 ≤ (d k).discount)
    (hsample : ∀ (T : Sample n) (i j : RootLabel n), TourAt c
      (sampleCost c T i j + lpCost c x / 2 - ∑ k, max 0 ((d k).reward T i j))) :
    TourAt c (3/2 * lpCost c x - ∑ k, (d k).saving) := by
  obtain ⟨μ₀⟩ := exists_treeDist_of_inTreePolytope hn (internal_polytope hx)
  obtain ⟨μ,hμ⟩ := exists_maxEntropyLimit hn μ₀
  have all := active_samples d hn hc hx (fun T i j _ => hsample T i j)
  refine (multi_discount d hx μ hμ he all).mono (sub_le_sub_left ?_ _)
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((d k).sole_bound hx μ hμ)
    (mul_nonneg (d k).base (hd k))

/-- The checked single-exit estimates imply the target ratio as soon as
    the sum of the guaranteed LP savings reaches the required margin. -/
theorem multi_target_of_samples (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (he : ∀ k, excess x (d k).P < 2) (hd : ∀ k, 0 ≤ (d k).discount)
    (hsample : ∀ (T : Sample n) (i j : RootLabel n), TourAt c
      (sampleCost c T i j + lpCost c x / 2 - ∑ k, max 0 ((d k).reward T i j)))
    (h : (Column.margin:ℝ) * lpCost c x ≤ ∑ k, (d k).saving) :
    DraftTour c x := by
  apply strict_of_uniform hc hx
  refine (multi_mean d hn hc hx he hd hsample).mono ?_
  unfold uniform
  linarith only [h]

/-- The same criterion after clipping, valid for every family of
    candidates and needing exchanges only on positive samples. -/
theorem multi_clipped_target_of_samples (hn : 2 ≤ n) (hc : IsMetric c)
    (hx : x ∈ subtourLP (n+1))
    (hactive : ∀ (T : Sample n) (i j : RootLabel n),
      0 < ∑ k, max 0 ((d k).reward T i j) → TourAt c
        (sampleCost c T i j + lpCost c x / 2 - ∑ k, max 0 ((d k).reward T i j)))
    (h : (Column.margin:ℝ) * lpCost c x ≤ ∑ k, (d k).clippedSaving) :
    DraftTour c x := by
  apply strict_of_uniform hc hx
  refine (multi_clipped d hn hc hx hactive).mono ?_
  unfold uniform
  linarith only [h]

end Reservations.Exterior.Trees
