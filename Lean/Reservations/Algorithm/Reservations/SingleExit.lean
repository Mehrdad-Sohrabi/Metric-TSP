import Reservations.TreeExtra
import Reservations.Branches

/-!
# A sufficient condition for the full saving from one exterior region

The singleton estimate counts both independent root choices, including
the case where they use the same underlying label. The result for a
candidate is expressed directly in the LP masses and the two cut excesses.
No fitted distribution or machine time bound is used here.
-/
noncomputable section
namespace Reservations.Exterior.Trees
open Finset TSPGap Exchange
open scoped Classical
set_option maxHeartbeats 2000000

def lower (a t : ℝ) := 2*(a+t)-(a+t)*(a+t)-a

theorem draw {Ω : Type} [Fintype Ω] (q : Law Ω) {f : Ω → ℝ}
    (binary : ∀ i, f i = 0 ∨ f i = 1) (a t b : ℝ) :
    lower (a+q.avg f) t - b ≤ q.avg (fun i => lower a (t+f i)-b) := by
  have e : (fun i => lower a (t+f i)-b) =
      fun i => (lower a t-b)+(1-2*(a+t))*f i := by
    funext i
    unfold lower
    rcases binary i with h|h <;> rw [h] <;> ring
  rw [e,q.avg_add (fun _ => lower a t-b) (fun i => (1-2*(a+t))*f i),
      q.avg_const,q.avg_smul _ f]
  unfold lower
  nlinarith [sq_nonneg (q.avg f)]

theorem one {Ω : Type} [Fintype Ω] (q : Law Ω) (N : Ω → ℝ)
    (hv : q.cov N N ≤ q.avg N) (H : Ω → Prop) {b : ℝ}
    (hp : 1-b ≤ q.avg (fun i => if H i then (1:ℝ) else 0))
    (t : ℝ) (whole : ∀ i, ∃ k : ℕ, N i + t = (k:ℝ)) :
    lower (q.avg N) t - b ≤
      q.avg (fun i => if N i+t = 1 ∧ H i then (1:ℝ) else 0) := by
  let ok := fun i => if H i then (1:ℝ) else 0
  have pt (i : Ω) :
      (2*t-t*t-1)+(2-2*t)*N i - N i*N i + ok i ≤
      (if N i+t = 1 ∧ H i then (1:ℝ) else 0) := by
    obtain ⟨k,hk⟩ := whole i
    have e : (2*t-t*t-1)+(2-2*t)*N i - N i*N i =
        2*(k:ℝ)-(k:ℝ)*(k:ℝ)-1 := by rw [← hk]; ring
    rw [e,hk]
    by_cases h : k = 1
    · subst k; simp [ok]; norm_num
    have hn : 2*(k:ℝ) ≤ (k:ℝ)*(k:ℝ) := by
      by_cases hz : k = 0
      · simp [hz]
      have hh : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
    have h1 : (k:ℝ) ≠ 1 := by exact_mod_cast h
    by_cases hi : H i <;> simp [ok,hi,h1] <;> linarith
  have hm := q.avg_mono pt
  rw [q.avg_add (fun i => (2*t-t*t-1)+(2-2*t)*N i-N i*N i) ok,
    q.avg_sub (fun i => (2*t-t*t-1)+(2-2*t)*N i) (fun i => N i*N i),
    q.avg_add (fun _ => 2*t-t*t-1) (fun i => (2-2*t)*N i),
    q.avg_const, q.avg_smul _ N] at hm
  change 1-b ≤ q.avg ok at hp
  unfold Law.cov at hv
  unfold lower
  linarith only [hm,hv,hp]

variable {n : ℕ} {x c : Vec (n+1)}

theorem variance {y : Edge n → ℝ} (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ)
    (D : Finset (Edge n)) :
    let N := fun T => ∑ e ∈ D, Law.feature (flag n) e T
    (asLaw μ).cov N N ≤ (asLaw μ).avg N := by
  let q := asLaw μ
  let X := Law.feature (flag n)
  let N := fun T => ∑ e ∈ D, X e T
  change q.cov N N ≤ q.avg N
  rw [q.cov_sum D X N, q.avg_sum D X]
  apply sum_le_sum
  intro i hi
  rw [q.cov_comm (X i) N, q.cov_sum D X (X i), ← add_sum_erase _ _ hi]
  have off : ∑ j ∈ D.erase i, q.cov (X j) (X i) ≤ 0 :=
    sum_nonpos fun j hj => tree_cov μ hμ j i (mem_erase.mp hj).1
  have hdiag : q.cov (X i) (X i) ≤ q.avg (X i) := by
    have heq : (fun T => X i T * X i T) = X i := by
      funext T
      rcases Law.feature_binary (flag n) flag_binary i T with h | h <;> simp [X,h]
    rw [Law.cov,heq]
    exact sub_le_self _ (mul_self_nonneg _)
  linarith only [hdiag,off]

open RecursiveTSP.Pricing

def indicator (D : Finset (Edge (n+1))) (e : Edge (n+1)) : ℝ :=
  if e ∈ D then 1 else 0

theorem counted (G : Edges (n+1)) (D : Finset (Edge (n+1))) :
    cost (indicator D) G = Exchange.count G D := by
  induction G using Multiset.induction_on with
  | empty => simp [cost,Exchange.count]
  | @cons e G ih =>
    unfold cost Exchange.count at ih ⊢
    by_cases he : e ∈ D <;> simp [indicator,he] at ih ⊢ <;> linarith

theorem variance_set (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (D : Finset (Edge (n+1))) :
    let N := fun T : Sample n => ∑ e ∈ T.val, internal (indicator D) e
    (asLaw μ).cov N N ≤ (asLaw μ).avg N := by
  let A := (edgeFinset n).filter fun e => Sym2.map Fin.castSucc e ∈ D
  have he : (fun T : Sample n => ∑ e ∈ T.val, internal (indicator D) e) =
      (fun T => ∑ e ∈ A, Law.feature (flag n) e T) := by
    funext T
    have hsub : T.val ⊆ edgeFinset n := by
      intro e he
      exact mem_filter.mpr ⟨mem_univ _,(mem_treeFamily.mp T.property).1 e he⟩
    have hn : A ∩ T.val = T.val.filter (fun e => Sym2.map Fin.castSucc e ∈ D) := by
      ext e
      simp only [A,mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hsub h.1,h.2⟩,h.1⟩⟩
    simp only [internal,indicator,Law.feature,flag,apply_ite Nat.cast,Nat.cast_zero,Nat.cast_one,
      sum_boole,filter_mem_eq_inter,hn]
  dsimp only
  rw [he]
  exact variance μ hμ A

namespace Candidate
variable (d : Candidate c x)
def labels := outer (d.P.image Fin.castSucc) (d.U.image Fin.castSucc)

theorem lp_indicator : lpCost (indicator d.labels) x = d.b := by
  have sub : d.labels ⊆ edgeFinset (n+1) := by
    intro e he
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _,fun h => ?_⟩
    have hh : u = v := Sym2.mk_isDiag_iff.mp h
    exact mem_compl.mp hv (hh ▸ (image_subset_image d.sub hu))
  have eq : (edgeFinset (n+1)).filter (fun e => e ∈ d.labels) = d.labels := by
    ext e
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩
  unfold lpCost
  simp only [indicator,ite_mul,one_mul,zero_mul]
  rw [← sum_filter,eq]
  exact outer_weight x (image_subset_image d.sub)

theorem sole_bound (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) :
    d.b * (1-d.b) - excess x d.P/2 ≤ d.probability hx μ := by
  let q := asLaw μ
  let r := rootLaw hx
  let z := indicator d.labels
  let f := fun i : RootLabel n => z i.val
  let N := fun T : Sample n => ∑ e ∈ T.val, internal z e
  let a := q.avg N
  let β := excess x d.P/2
  have hf (i) : f i = 0 ∨ f i = 1 := by simp [f,z,indicator]; tauto
  have hcost (T : Sample n) (i j : RootLabel n) :
      N T + (f i + f j) = (d.exits T i j : ℝ) := by
    rw [← add_assoc]
    exact (sampled_cost T i j z).symm.trans (counted (sampled T i j) d.labels)
  have hb : a + r.avg f + r.avg f = d.b := by
    have h := split_mean_cost hx z q (asLaw_marginal μ)
    rw [d.lp_indicator] at h
    have hh (T : Sample n) : r.avg (fun i => r.avg (sampleCost z T i)) =
        N T + r.avg f + r.avg f := by
      have hi (i : RootLabel n) : r.avg (sampleCost z T i) = N T + f i + r.avg f := by
        unfold sampleCost
        rw [r.avg_add (fun _ => N T + f i) f,r.avg_const]
      rw [funext hi,r.avg_add (fun i => N T+f i) (fun _ => r.avg f),
        r.avg_add (fun _ => N T) f,r.avg_const,r.avg_const]
    change q.avg (fun T => r.avg (fun i => r.avg (sampleCost z T i))) = d.b at h
    rw [funext hh,q.avg_add (fun T => N T + r.avg f) (fun _ => r.avg f),
      q.avg_add N (fun _ => r.avg f),q.avg_const] at h
    exact h
  have hm : 1-β ≤ q.avg (fun T => if InducesTreeOn d.P T.val then (1:ℝ) else 0) := by
    rw [show q = asLaw μ from rfl,asLaw_event μ (InducesTreeOn d.P)]
    exact internal_probability hx μ d.P (d.left.mono d.sub)
  have h₁ : d.b*(1-d.b)-β = lower (a+r.avg f+r.avg f) 0 - β := by
    rw [hb]; unfold lower; ring
  rw [h₁]
  refine (draw r hf (a+r.avg f) 0 β).trans (r.avg_mono fun i => ?_)
  rw [zero_add]
  refine (draw r hf a (f i) β).trans (r.avg_mono fun j => ?_)
  have h := one q N (variance_set μ hμ d.labels)
    (fun T => InducesTreeOn d.P T.val) hm (f i+f j)
    (fun T => ⟨d.exits T i j,hcost T i j⟩)
  refine h.trans ?_
  rw [← asLaw_event μ (fun T => d.sole i j T ∧ InducesTreeOn d.P T)]
  apply q.avg_mono
  intro T
  simp only [hcost,Nat.cast_eq_one,d.sole_iff,le_refl]

def discount := 1 - d.b - d.ρ * (1 - d.b + (excess x d.P + excess x d.U)/2)

def saving := d.s * d.discount * (d.b*(1-d.b)-excess x d.P/2)

/-- A quantitative graph-only criterion. All distributional hypotheses
have been removed. The last vertex serves as the split root. -/
theorem direct_tour (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (he : excess x d.P < 2) (hd : 0 ≤ d.discount) :
    TourAt c (3/2*lpCost c x - d.saving) := by
  obtain ⟨μ₀⟩ := exists_treeDist_of_inTreePolytope hn (internal_polytope hx)
  obtain ⟨μ,hμ⟩ := exists_maxEntropyLimit hn μ₀
  have h := d.excess_tour hn hc hx μ hμ he
  exact TourAt.mono h (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (d.sole_bound hx μ hμ) (mul_nonneg d.base hd)) _)

theorem sufficient (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (he : excess x d.P < 2) (hd : 0 ≤ d.discount)
    (h : (Column.margin:ℝ)*lpCost c x ≤ d.saving) :
    TourAt c (uniform*lpCost c x) := by
  refine (d.direct_tour hn hc hx he hd).mono ?_
  unfold uniform
  linarith

theorem target (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (he : excess x d.P < 2) (hd : 0 ≤ d.discount)
    (h : (Column.margin:ℝ)*lpCost c x ≤ d.saving) : DraftTour c x :=
  strict_of_uniform hc hx (d.sufficient hn hc hx he hd h)

end Candidate
end Reservations.Exterior.Trees
