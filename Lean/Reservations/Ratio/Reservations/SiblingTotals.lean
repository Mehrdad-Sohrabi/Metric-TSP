import Reservations.RegionPrices
import Reservations.Counts

/-!
# From exit-count moments to a tour

The truncation deduction is charged per child at its actual exterior mass.
This supplies a direct LP-only price for all the sibling blocks. The factor
1/21 is the elementary bound from choosing a single maximum at each region.
-/
noncomputable section
namespace Reservations.Exterior.Trees
open Finset TSPGap Exchange
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec (n+1)}

namespace Candidate
variable (d : Candidate c x)

theorem pairs_mean (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) :
    splitMean hx (asLaw μ) d.pairs ≤ d.b*(2+excess x d.P) := by
  have h := hits_bound hx μ hμ d.labels _ d.labels_sub
  rw [d.lp_indicator,cut_lp] at h
  exact h

theorem tail (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (he : excess x d.P < 2) :
    d.probability hx μ - d.truncProb hx μ ≤ d.b*4^21/(Nat.factorial 21:ℝ) := by
  have h := hits_tail hx μ hμ d.labels (cutEdges (d.P.image Fin.castSucc)) 21
  rw [d.lp_indicator,cut_lp] at h
  have hpos : 0 ≤ d.b := by
    rw [← d.lp_indicator]
    exact sum_nonneg fun e _ => mul_nonneg
      (by unfold indicator; split <;> norm_num) (hx.1 _)
  have hp : 0 ≤ 2 + excess x d.P := by
    rw [← cut_lp]
    exact sum_nonneg fun e _ => mul_nonneg
      (by unfold indicator; split <;> norm_num) (hx.1 _)
  rw [← d.original_prob]
  change _ - splitMean hx (asLaw μ) d.truncated ≤ _
  rw [← splitMean_sub]
  refine le_trans (splitMean_mono hx (asLaw μ) ?_) (le_trans h ?_)
  · intro T i j
    change d.original T i j - d.truncated T i j ≤
      if 21 < d.totalExits T i j then (d.exits T i j:ℝ) else 0
    by_cases hbig : 21 < d.totalExits T i j
    · have hno := not_le.mpr hbig
      by_cases h1 : d.exits T i j = 1
      · simp [original,truncated,hbig,hno,h1]; split <;> norm_num
      · simp [original,truncated,hbig,h1]
    · have hsmall := le_of_not_gt hbig
      simp [original,truncated,hsmall,hbig]
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (by linarith) 21) hpos)
      (Nat.cast_nonneg _)

end Candidate

namespace Siblings
variable {I K : Type} [Fintype K] {d : I → Candidate c x} (B : Siblings d K)

theorem regional_tour (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) :
    TourAt c (3/2*lpCost c x - ∑ k, (1/21:ℝ) * ∑ i ∈ B.block k, (d i).tailCredit) := by
  obtain ⟨μ₀⟩ := exists_treeDist_of_inTreePolytope hn (internal_polytope hx)
  obtain ⟨μ,hμ⟩ := exists_maxEntropyLimit hn μ₀
  exact B.mean_tour hn hc hx μ (fun i => (d i).truncReward)
    (fun i => (d i).trunc_nn) (fun i => (d i).trunc_eligible)
    (fun i => (d i).trunc_bound) (fun i => (d i).tailCredit)
    (fun i => (d i).tail_credited hx μ hμ ((d i).tail hx μ hμ))

theorem regional_target (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (paid : (Column.margin:ℝ)*lpCost c x ≤ ∑ k, (1/21:ℝ) * ∑ i ∈ B.block k, (d i).tailCredit) :
    DraftTour c x := by
  apply strict_of_uniform hc hx
  refine (B.regional_tour hn hc hx).mono ?_
  unfold uniform
  linarith

end Siblings
end Reservations.Exterior.Trees
