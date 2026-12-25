import Reservations.Compete
import Reservations.ExteriorRegions
import Reservations.ExitEvents

/-!
# Choose competing children after observing the sample

Within each region, select a child of maximum eligible score. There can
be at most 21 positive scores, since each requires a different exit
occurrence. Across disjoint regions the choices are simultaneous.
-/
noncomputable section
namespace Reservations.Exterior.Trees
open Finset TSPGap Exchange
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ} {c x : Vec (n+1)} {I K : Type} {d : I → Candidate c x}

structure Siblings (d : I → Candidate c x) (K : Type) where
  block : K → Finset I
  region : K → Shore n
  ne : ∀ k, (block k).Nonempty
  common : ∀ k i, i ∈ block k → (d i).P = region k
  separate : ∀ k l, k ≠ l → Disjoint (region k) (region l)
  children : ∀ k i, i ∈ block k → ∀ j ∈ block k, i ≠ j → Disjoint (d i).U (d j).U

namespace Siblings
variable (B : Siblings d K)

theorem compete (T : Sample n) (a b : RootLabel n) (k : K) (f : I → ℝ)
    (nn : ∀ i, 0 ≤ f i)
    (eligible : ∀ i, 0 < f i → (d i).exits T a b = 1 ∧
      Exchange.count (sampled T a b) (cutEdges ((d i).P.image Fin.castSucc)) ≤ 21) :
    ∃ i ∈ B.block k, (∑ j ∈ B.block k, f j) ≤ 21*f i := by
  let P := (B.region k).image Fin.castSucc
  let U := fun i => (d i).U.image Fin.castSucc
  refine competition (sampled T a b) (B.block k) U P ?_ ?_ f (fun i _ => nn i) ?_ (B.ne k)
  · intro i hi
    unfold P U
    rw [← B.common k i hi]
    exact image_subset_image (d i).sub
  · intro i hi j hj ne
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,h⟩ := mem_image.mp hw
    exact disjoint_left.mp (B.children k i hi j hj ne) hu ((Fin.castSucc_injective n h) ▸ hv)
  · intro i hi h
    unfold P
    rw [← B.common k i hi]
    exact eligible i h

variable [Fintype K]

theorem sample (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (T : Sample n) (a b : RootLabel n) (f : I → ℝ)
    (nn : ∀ i, 0 ≤ f i)
    (eligible : ∀ i, 0 < f i → (d i).exits T a b = 1 ∧
      Exchange.count (sampled T a b) (cutEdges ((d i).P.image Fin.castSucc)) ≤ 21)
    (bound : ∀ i, f i ≤ max 0 ((d i).reward T a b)) :
    TourAt c (sampleCost c T a b + lpCost c x/2 -
      ∑ k, (1/21:ℝ) * ∑ i ∈ B.block k, f i) := by
  choose best hb hm using fun k => B.compete T a b k f nn eligible
  let d' := fun k => d (best k)
  have sep (k l : K) (ne : k ≠ l) : Disjoint (d' k).P (d' l).P := by
    unfold d'
    rw [B.common k _ (hb k),B.common l _ (hb l)]
    exact B.separate k l ne
  refine (sample_credits d' hn hc hx T a b univ (fun k _ l _ => sep k l)).mono ?_
  apply sub_le_sub_left
  refine sum_le_sum fun k _ => le_trans ?_ (bound (best k))
  linarith only [hm k]

theorem mean_tour (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (μ : TreeDist n (internal x)) (f : I → Sample n → RootLabel n → RootLabel n → ℝ)
    (nn : ∀ i T a b, 0 ≤ f i T a b)
    (eligible : ∀ i T a b, 0 < f i T a b → (d i).exits T a b = 1 ∧
      Exchange.count (sampled T a b) (cutEdges ((d i).P.image Fin.castSucc)) ≤ 21)
    (bound : ∀ i T a b, f i T a b ≤ max 0 ((d i).reward T a b))
    (credit : I → ℝ)
    (gain : ∀ i, credit i ≤ splitMean hx (asLaw μ) (f i)) :
    TourAt c (3/2*lpCost c x - ∑ k, (1/21:ℝ) * ∑ i ∈ B.block k, credit i) := by
  let score := fun k T a b => (1/21:ℝ) * ∑ i ∈ B.block k, f i T a b
  have h := simultaneous_mean hx μ univ score fun T a b =>
    B.sample hn hc hx T a b (fun i => f i T a b) (fun i => nn i T a b)
      (fun i => eligible i T a b) (fun i => bound i T a b)
  refine h.mono (sub_le_sub_left (sum_le_sum fun k _ => ?_) _)
  unfold score
  rw [scale_split hx _ (fun T a b => ∑ i ∈ B.block k, f i T a b),
    splitMean_sum hx _ (B.block k) f]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => gain i) (by norm_num)

end Siblings
end Reservations.Exterior.Trees
