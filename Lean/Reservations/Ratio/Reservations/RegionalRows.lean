import Reservations.RegionalChild
import Reservations.Quotient

/-!
# The three regional quotients from the child benchmarks
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Trees TSPGap Score
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

inductive Stage where
  | combined
  | ordinary
  | last

namespace Stage

def mix : Stage → Bool
  | .combined => true
  | _ => false

def penalty : Stage → ℝ → ℝ
  | .combined => fun _ => 0.516
  | .ordinary => fun _ => 0.53
  | .last => thirdBeta

def multiplier : Stage → ℝ → ℝ
  | .combined => fun _ => cr .mixed/0.9661
  | .ordinary => fun _ => cr .first
  | .last => thirdRate

def priceAt : Stage → ℝ → ℝ
  | .combined => ω .mixed
  | .ordinary => τ
  | .last => fun z => τ z-(z-τ z)/2

def incrementAt : Stage → ℝ → ℝ
  | .combined => fun _ => 0
  | _ => fun z => 2.35*max 0 (0.356-z)

def allowed : Stage → ℝ → Prop
  | .combined => fun E => E ≤ 0.4
  | .ordinary => fun E => E ≤ 1
  | .last => fun E => 1 ≤ E ∧ E ≤ 2

def cap : Stage → ℝ
  | .combined => maxX .mixed
  | .ordinary => 2/3
  | .last => 7/6

theorem price_le (s : Stage) (z : ℝ) : s.priceAt z ≤ z := by
  have h : τ z ≤ z := min_le_left _ _
  cases s
  · have a := j_nonneg z
    simpa [priceAt,chargeJ] using a
  · exact h
  · unfold priceAt
    linarith only [h]

theorem increment_nn (s : Stage) (z : ℝ) : 0 ≤ s.incrementAt z := by
  cases s <;> simp only [incrementAt] <;> positivity

theorem mult_nn {s : Stage} {E : ℝ} (a : s.allowed E) : 0 ≤ s.multiplier E := by
  cases s
  · norm_num [multiplier,cr]
  · exact cr_pos .first
  · exact third_nonneg a.1 a.2

theorem cap_le {s : Stage} {E u v : ℝ} (a : s.allowed E)
    (u1 : u ≤ (Column.y:ℝ)) (v1 : 2*v ≤ E) :
    v+u/2 ≤ s.cap := by
  cases s <;> norm_num [allowed,cap,maxX,Column.y] at a u1 ⊢ <;> linarith

theorem cost_nn (mix : Bool) {z u v : ℝ} (hz : z ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (E : ℝ) :
    0 ≤ costs mix z u v E := by
  have s : 0 ≤ s0 := by norm_num [s0,φ]
  have c : 0 ≤ (Column.toll:ℝ) := by norm_num [Column.toll]
  have f : 0 ≤ (Column.fixed:ℝ) := by norm_num [Column.fixed]
  have d := (charge_bounds mix z).1
  have w := sub_nonneg.mpr hz
  have g : 0 ≤ (if mix then chargeJ .mixed z else 0) := ite_nonneg (j_nonneg _) le_rfl
  unfold costs fee
  split_ifs <;> have hh := j_nonneg z <;> positivity

theorem price_zero (s : Stage) : s.priceAt 0 = 0 := by
  have b : 0 ≤ bStar := by norm_num [bStar]
  cases s <;> simp [priceAt,ω,τ,min_eq_left b]

theorem one {s : Stage} {z E u v Y : ℝ} (a : s.allowed E)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ (Column.y:ℝ))
    (hv : 0 ≤ v) (hv' : 2*v ≤ E) (hy : 0 ≤ Y)
    (p : 0 < z → Payoff s.mix (s.penalty E) z (v+u/2) Y) :
    s.priceAt z+z*s.incrementAt z-costs s.mix z u v E ≤ 3/4*s.multiplier E*z*Y := by
  rcases hz.eq_or_lt with e|e
  · subst z
    rw [price_zero,zero_mul,mul_zero,zero_mul,add_zero,zero_sub]
    exact neg_nonpos.mpr (cost_nn _ hz' hu hv E)
  have x := cap_le a hu' hv'
  specialize p e
  cases s
  · simpa only [priceAt,incrementAt,mix,multiplier,mul_zero,add_zero] using
      child_mixed e hz' hu hv hv' x p hy
  · have h := child_first e hz' hu hv hv' x p
    simp only [priceAt,incrementAt,mix,multiplier]
    unfold extra at h
    linarith only [h]
  · have h := child_third e hz' hu hv hv' x a.1 a.2 p
    simp only [priceAt,incrementAt,mix,multiplier]
    unfold thirdBase extra at h
    linarith only [h]


variable {n : ℕ} {x : Vec (n+1)} {I : Type}

/-- After both kinds of child deductions, the regional quotient follows
    from the actual exterior labels. Positive conditional masses are not
    required, nor are strictly positive LP masses. -/
theorem regional_price (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (he : excess x P < 2)
    (S : Finset I) (D : I → Finset (Edge (n+1)))
    (hd : ∀ i ∈ S, D i ⊆ cutEdges (P.image Fin.castSucc))
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    {s : Stage} (a : s.allowed (excess x P)) (u v Y : I → ℝ)
    (hu : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ (Column.y:ℝ))
    (hv : ∀ i ∈ S, 0 ≤ v i ∧ 2*v i ≤ excess x P)
    (hy : ∀ i ∈ S, 0 ≤ Y i) (hb : ∀ i ∈ S, lpCost (indicator (D i)) x ≤ 1)
    (h : ∀ i ∈ S, let z := lpCost (indicator (D i)) x
      0 < z → Payoff s.mix (s.penalty (excess x P)) z (v i+u i/2) (Y i)) :
    let p := exitMean x ν P
    let E := excess x P
    let θ := ν.probEvent (InducesTreeOn P)
    let ξ := 2+E-p
    let z := fun i => lpCost (indicator (D i)) x
    let μ := fun i => (Conditioned.draws P hx ν hp).avg (fun t => (Count.total (D i) t:ℝ))
    (1-E/2)*((∑ i ∈ S, s.priceAt (z i))-ξ-
        (∑ i ∈ S, costs s.mix (z i) (u i) (v i) E)+
        (∑ i ∈ S, μ i*s.incrementAt (z i)))/p ≤
      3/4*s.multiplier E*regional p θ S μ Y := by
  intro p E θ ξ z μ
  have b0 (i : I) (hi : i ∈ S) : 0 ≤ z i := by
    unfold z lpCost
    apply sum_nonneg
    intro f _
    exact mul_nonneg (ite_nonneg zero_le_one le_rfl) (hx.1 f)
  exact graph_quotient P hx ν hν hP hp he S D hd dis (fun i => s.priceAt (z i))
    (fun i => costs s.mix (z i) (u i) (v i) E) (fun i => s.incrementAt (z i)) Y
    (3/4*s.multiplier E) (mul_nonneg (by norm_num) (mult_nn a))
    (fun _ _ => price_le _ _) (fun i hi => cost_nn _ (hb i hi) (hu i hi).1 (hv i hi).1 _)
    hy (fun i hi => one a (b0 i hi) (hb i hi) (hu i hi).1 (hu i hi).2
      (hv i hi).1 (hv i hi).2 (hy i hi) (h i hi))

end Stage
end Reservations.Exterior.Controls.Region
