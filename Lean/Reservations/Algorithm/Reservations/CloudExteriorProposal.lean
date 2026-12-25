import Reservations.CloudExteriorChoice
import Reservations.ProposalPlan

/-! Transfer the same quantitative fit to the two-pole comparison.
The entire list is priced on one sample. The proof does not charge
one sampling error per row. -/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees
open scoped Classical
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
variable {n : ℕ} {ι : Type*} {c x : Vec (n+1)} {D : Finset ι}
  {P I C U V : ι → Shore (n+1)} {s : ι → ℝ}

def value (c x : Vec (n+1)) (D : Finset ι) (P I C U V : ι → Shore (n+1)) (s : ι → ℝ)
    (T : Sample n) (a b : RootLabel n) :=
  sampleCost c T a b + lpCost c x / 2 - (∑ i ∈ D, s i *
    realizedScore x (sampled T a b) (P i) (I i) (C i) (U i) (V i))/3

theorem value_mean (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x)) :
    splitMean hx (asLaw μ) (value c x D P I C U V s) =
      3/2 * lpCost c x -
        (∑ i ∈ D, s i * expected hx μ (P i) (I i) (C i) (U i) (V i))/3 := by
  let g := fun T a b => (∑ i ∈ D, s i *
    realizedScore x (sampled T a b) (P i) (I i) (C i) (U i) (V i))/3
  have hm : splitMean hx (asLaw μ) g =
      (∑ i ∈ D, s i * expected hx μ (P i) (I i) (C i) (U i) (V i))/3 := by
    simp only [splitMean,g,expected]
    simp_rw [merge_average]
  change splitMean hx (asLaw μ) (fun T i j =>
    sampleCost c T i j + lpCost c x / 2 - g T i j) = _
  rw [splitMean_sub hx _ (fun T i j => sampleCost c T i j + lpCost c x/2) g,hm]
  have eq : splitMean hx (asLaw μ) (fun T i j => sampleCost c T i j + lpCost c x/2) =
      splitMean hx (asLaw μ) (sampleCost c) + lpCost c x / 2 := by
    simp only [splitMean,Law.avg_add,Law.avg_const]
  rw [eq,split_mean_cost hx c _ (asLaw_marginal μ)]
  ring

variable (h : Plan c x (Fin.last n) D P U V I C s)
    (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
include h hn hc hx

theorem Plan.value_tour (T : Sample n) (a b : RootLabel n) :
    TourAt c (value c x D P I C U V s T a b) := by
  rw [value,← sampled_cost]
  exact h.sample (by omega) hc hx (sampled_connected T a b) (sampled_loopless T a b)
    (fun _ he hr => sample_split he hr)

theorem Plan.value_range (unit : lpCost c x = 1) (T : Sample n) (a b : RootLabel n) :
    0 ≤ value c x D P I C U V s T a b ∧ value c x D P I C U V s T a b ≤ (n:ℝ)+1 := by
  obtain ⟨_,w,_,hw⟩ := h.value_tour hn hc hx T a b
  constructor
  · apply le_trans _ hw
    refine List.sum_nonneg ?_
    intro v hv
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hv
    exact hc.nonneg e
  · refine (sub_le_self _ ?_).trans (sample_cost_half hc hx unit T a b)
    refine div_nonneg (sum_nonneg fun i hi => mul_nonneg (h.nonneg i hi) ?_) (by norm_num)
    unfold realizedScore reward
    split
    · exact le_max_left _ _
    exact le_rfl

theorem Plan.proposal_choice (unit : lpCost c x = 1)
    (μ : TreeDist n (internal x)) (entropy : IsMaxEntropyLimit μ)
    {find : List (Edge n) → Option (Edge n)} (detect : Detects hn μ find)
    {T : Sample n} {a b : RootLabel n}
    (chosen : value c x D P I C U V s T a b ≤ splitMean hx (fitted hn find) (value c x D P I C U V s)) :
    (∑ i ∈ D, s i * expected hx μ (P i) (I i) (C i) (U i) (V i)) ≤
      3 * (3/2-uniform+(Column.precision:ℝ)) ∨
      value c x D P I C U V s T a b < uniform ∧ TourAt c (value c x D P I C U V s T a b) := by
  have le := chosen.trans (fitted_accuracy hx hn μ entropy detect _
    (h.value_range hn hc hx unit))
  rw [value_mean,unit] at le
  have pos : 0 < (Column.precision:ℝ) := by norm_num [Column.precision]
  exact or_iff_not_imp_left.mpr (fun no => ⟨by linarith only [le,no,pos],h.value_tour hn hc hx T a b⟩)

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.Plan.proposal_choice
