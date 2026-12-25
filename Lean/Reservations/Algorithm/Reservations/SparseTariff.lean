import Reservations.PairDomain
import Reservations.RateLine

/-!
# Restrict the unknown endpoint test to dense sublists

The numerical cutoff grows from 0.8 at mean two to 1.225 at mean four.
The proof works at both endpoints of the removal interval for each
child, and for either the mixed or the nonmixed tariff.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 4000
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore n} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x))

def DenseTest (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) :=
  let Q := castShore P
  let E := excess x P
  let p := exitMean x ν P
  let q := Conditioned.draws P hx ν hp
  let m := means q Q
  ∀ S ⊆ L.children Q, rangeCut p < ∑ i ∈ S, m i → ∀ r : Shore (n+1) → ℝ,
    (∀ i ∈ S, r i = 0 ∨ r i = breakAt s E x Q i) →
    (∑ i ∈ S, m i * Single.payment (firstPrice s E x Q i)
       (kinkPrice s E x Q i) (breakAt s E x Q i) (r i)) ≤
      p * q.avg (fun w => Single.hit S (exits Q w) r)

theorem pair_wins {z b M p e r π ζ : ℝ} {m : Bool}
    (a : Admissible m e) (hb : z ≤ b) (hb' : b ≤ 1) (hz : 0 ≤ z)
    (hp : 2 ≤ p) (hp' : p ≤ 4) (hM : M ≤ rangeCut p)
    (ch : Chances b Λ π ζ) (hr : r ≤ 1) :
    let t := menu m b e
    z * Single.payment (t.S b) (t.K b) t.t r ≤ p*((1-r)*(z*Single.F z M)) := by
  intro t
  rcases hz.eq_or_lt with hz|hz
  · simp [← hz]
  have ht : t.S b ≤ p*Single.F z M :=
    (payment_line a (hz.le.trans hb) hb').trans
      ((by linarith only [hb] : 1.04-0.19*b ≤ 1.04-0.19*z).trans
        (pair_line hz.le (hb.trans hb') hp hp' hM))
  have hk : 0 ≤ t.K b := menu_penalty a (hz.trans_le hb) hb' ch
  have h1 : Single.payment (t.S b) (t.K b) t.t r ≤ t.S b*(1-r) :=
    sub_le_self _ (mul_nonneg hk (le_max_left _ _))
  have h2 := h1.trans (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hr))
  exact (mul_le_mul_of_nonneg_left h2 hz.le).trans_eq (by ring)

theorem dense_suffices (hν : IsMaxEntropyLimit ν) (hD : castShore P ∈ D)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P < 2) {s : Stage} (a : s.allowed (excess x P))
    (test : DenseTest L hx ν s P hp) : tested L hx ν s P hp := by
  let Q := castShore P
  let E := excess x P
  let p := exitMean x ν P
  let q := Conditioned.draws P hx ν hp
  let m := means q Q
  intro S sub r hr
  by_cases hM : rangeCut p < ∑ i ∈ S, m i
  · exact test S sub hM r hr
  have pp : 2 ≤ p ∧ p ≤ 4 := p_bounds hx ν hν hP he
  have hm : (∑ i ∈ S, m i) ≤ rangeCut p := le_of_not_gt hM
  have hm' : (∑ i ∈ S, m i) ≤ 1.4 :=
    hm.trans ((range_limit pp.1 pp.2).2.trans (by norm_num))
  have hl (i) (hi : i ∈ S) : 0 ≤ r i ∧ r i ≤ 1 := by
    rcases hr i hi with h|h
    · rw [h]; exact ⟨le_rfl,zero_le_one⟩
    rw [h]
    exact threshold_valid L hx s _ hD i (sub hi)
  have h := Single.graph_pairs_wide P hx ν hν hP hp S (outer Q)
    (fun i hi => outer_in_cut (L.child_sub hD (sub hi)))
    (fun i hi j hj ne => outer_apart (L.child_sub hD (sub hi))
      (L.siblings Q hD i (sub hi) j (sub hj) ne)) r hl hm'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h
    (show 0 ≤ p by linarith only [pp.1]))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hb := (L.mean_interval hx hD (sub hi) ν hν hP hp).2
  have hz : 0 ≤ m i := sum_nonneg fun z _ => mul_nonneg (q.nonneg z) (Nat.cast_nonneg _)
  exact pair_wins (admissible a) hb (L.mass_le hD (sub hi)) hz pp.1 pp.2 hm
    (L.child_chances hD (sub hi) hx lam_nn parameter_bounds.2.1) (hl i hi).2

theorem automatic (hν : IsMaxEntropyLimit ν) (hD : castShore P ∈ D)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P < 2) {s : Stage} (a : s.allowed (excess x P))
    (low : (∑ i ∈ L.children (castShore P), mass x (castShore P) i) ≤ rangeCut (exitMean x ν P)) :
    tested L hx ν s P hp := by
  refine dense_suffices L hx ν hν hD hP hp he a ?_
  intro S sub hM
  exfalso
  refine hM.not_ge (le_trans ?_ low)
  refine le_trans (sum_le_sum (fun i hi => (L.mean_interval hx hD (sub hi) ν hν hP hp).2)) ?_
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => pairSum_nonneg hx.1 _ _

end Reservations.Exterior.Controls.Region.Stage
