import Reservations.Siblings
import Reservations.Truncate

/-!
# LP bounds for competition between proposals

One common spanning tree and two root links produce all the proposals.
A child is eligible only in a sampled tree inducing connectivity in its
region and having at most 21 exits there. The estimates below concern
disjoint regions with disjoint candidate children in each region.
-/
noncomputable section
namespace Reservations.Exterior.Trees
open Finset TSPGap Exchange
open scoped Classical
set_option maxHeartbeats 1500000

variable {n : ℕ} {c x : Vec (n+1)}
namespace Candidate
variable (d : Candidate c x)

theorem trunc_nn (T : Sample n) (i j : RootLabel n) :
    0 ≤ d.truncReward T i j := by
  unfold truncReward
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem trunc_eligible (T : Sample n) (i j : RootLabel n)
    (h : 0 < d.truncReward T i j) :
    d.exits T i j = 1 ∧ d.totalExits T i j ≤ 21 := by
  unfold truncReward positiveReward reward at h
  by_cases ha : d.totalExits T i j ≤ 21
  · refine ⟨?_,ha⟩
    by_contra hne
    simp [ha,hne] at h
  · simp [ha] at h

theorem trunc_bound (T : Sample n) (i j : RootLabel n) :
    d.truncReward T i j ≤ max 0 (d.reward T i j) := by
  unfold truncReward
  split
  · exact le_rfl
  · exact le_max_left _ _

def truncated (T : Sample n) (i j : RootLabel n) : ℝ :=
  if InducesTreeOn d.P T.val ∧ d.exits T i j = 1 ∧ d.totalExits T i j ≤ 21
    then 1 else 0

def pairs (T : Sample n) (i j : RootLabel n) : ℝ :=
  (d.exits T i j:ℝ) * ((d.totalExits T i j:ℝ)-1)

theorem loss (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x)) :
    21*(d.probability hx μ - d.truncProb hx μ) ≤ splitMean hx (asLaw μ) d.pairs := by
  let q := asLaw μ
  rw [← d.original_prob]
  have ht : d.truncProb hx μ = splitMean hx q d.truncated := rfl
  rw [ht,← splitMean_sub hx q d.original d.truncated,← scale_split]
  exact splitMean_mono hx q fun T i j =>
    cutoff (d.exits T i j) (d.totalExits T i j) (d.count_le_all T i j) (InducesTreeOn d.P T.val)

def chance := d.b*(1-d.b) - excess x d.P/2 - d.b*(2+excess x d.P)/21

def credit := d.s*max 0 d.discount*max 0 d.chance

theorem credited (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ)
    (moment : splitMean hx (asLaw μ) d.pairs ≤ d.b*(2+excess x d.P)) :
    d.credit ≤ splitMean hx (asLaw μ) d.truncReward := by
  have z : 0 ≤ splitMean hx (asLaw μ) d.truncReward := by
    have h := splitMean_mono hx (asLaw μ) (f := fun _ _ _ => 0) d.trunc_nn
    simpa only [splitMean,Law.avg_const] using h
  have prob : d.chance ≤ d.truncProb hx μ := by
    unfold chance
    linarith only [d.sole_bound hx μ hμ,d.loss hx μ,moment]
  unfold credit
  rcases le_total d.discount 0 with h|h
  · simpa [max_eq_left h] using z
  rw [max_eq_right h]
  rcases le_total d.chance 0 with h'|h'
  · simpa [max_eq_left h'] using z
  have he : excess x d.P < 2 := by
    have hb : 0 ≤ d.b := by
      rw [← d.lp_indicator]
      exact sum_nonneg fun e _ => mul_nonneg
        (by unfold indicator; split <;> norm_num) (hx.1 _)
    by_contra! he
    unfold chance at h'
    nlinarith [sq_nonneg (d.b-1/2),mul_nonneg hb (show 0 ≤ 2+excess x d.P by linarith)]
  rw [max_eq_right h']
  exact (mul_le_mul_of_nonneg_left prob (mul_nonneg d.base h)).trans (d.trunc_discount hx μ hμ he)

/-- The numerical reserve for counting a designated exit and 21 others. -/
theorem reserve : (4:ℝ)^22 / (Nat.factorial 21:ℝ) < 1/1000000 := by
  norm_num [Nat.factorial]

def tailCredit := d.s * max 0 d.discount *
    max 0 (d.b*(1-d.b) - excess x d.P/2 - d.b*4^21/(Nat.factorial 21:ℝ))

theorem tail_credited (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ)
    (tail : excess x d.P < 2 →
      d.probability hx μ - d.truncProb hx μ ≤ d.b*4^21/(Nat.factorial 21:ℝ)) :
    d.tailCredit ≤ splitMean hx (asLaw μ) d.truncReward := by
  have z : 0 ≤ splitMean hx (asLaw μ) d.truncReward := by
    have h := splitMean_mono hx (asLaw μ) (f := fun _ _ _ => 0) d.trunc_nn
    simpa only [splitMean,Law.avg_const] using h
  unfold tailCredit
  rcases le_total d.discount 0 with h|h
  · simpa [max_eq_left h] using z
  rw [max_eq_right h]
  rcases le_total (d.b*(1-d.b) - excess x d.P/2 - d.b*4^21/(Nat.factorial 21:ℝ)) 0 with h'|h'
  · simpa [max_eq_left h'] using z
  have he : excess x d.P < 2 := by
    have hb : 0 ≤ d.b := by
      rw [← d.lp_indicator]
      exact sum_nonneg fun e _ => mul_nonneg
        (by unfold indicator; split <;> norm_num) (hx.1 _)
    have hp : 0 ≤ d.b*4^21/(Nat.factorial 21:ℝ) := by positivity
    nlinarith only [h',hp,sq_nonneg (d.b-1/2)]
  have prob : d.b*(1-d.b) - excess x d.P/2 - d.b*4^21/(Nat.factorial 21:ℝ) ≤ d.truncProb hx μ :=
    by linarith only [d.sole_bound hx μ hμ,tail he]
  rw [max_eq_right h']
  exact (mul_le_mul_of_nonneg_left prob (mul_nonneg d.base h)).trans (d.trunc_discount hx μ hμ he)

end Candidate
end Reservations.Exterior.Trees
