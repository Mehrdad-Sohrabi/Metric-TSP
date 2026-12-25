import Reservations.ExteriorLedger

/-! The single-exit benchmark before minimizing over samples. The same
objective is measurable under a perturbed tree law, with independent
root draws left unchanged. -/
noncomputable section
namespace Reservations.Exterior.Trees.RegionList
open Finset TSPGap RecursiveTSP.Pricing Exchange
open scoped Classical
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {Q U : Shore (n+1)} {lam δ : ℝ}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam)

def objective (δ : ℝ) (T : Sample n) (i j : RootLabel n) : ℝ :=
  sampleCost c T i j + lpCost c x / 2 - ∑ P ∈ D, L.localSaving T i j hx hl δ P

theorem claim_mean {Q : Shore (n+1)} (hQ : Q ∈ D)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    {z : ℝ} (test : L.Claimable hx hl μ δ Q z) :
    z ≤ splitMean hx (asLaw μ) (fun T i j => L.localSaving T i j hx hl δ Q) := by
  rcases test with hz|⟨P,rfl,hP,he,hp,s,k,t,ht,hb,hz⟩
  · have h := splitMean_mono hx (asLaw μ) (f := fun _ _ _ => 0)
      (g := fun T i j => L.localSaving T i j hx hl δ Q)
      (L.local_nonneg hx hl hd hd' Q)
    apply le_trans hz
    simpa only [splitMean,Law.avg_const] using h
  · exact le_trans hz (L.regional_bound hx hl hQ hP he μ hμ hp s k t ht hb hd hd')

theorem objective_mean (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hr : L.ρ ≤ 0.073)
    (hs : ∀ Q ∈ D, 0 ≤ L.price Q)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (z : Shore (n+1) → ℝ) (rows : ∀ Q ∈ D, L.Row hx hl δ μ Q (z Q)) :
    splitMean hx (asLaw μ) (L.objective hx hl δ) ≤
      3/2 * lpCost c x - ∑ Q ∈ D, z Q + δ*lam*L.totalHeavy/42 := by
  let a := fun Q T i j => L.localSaving T i j hx hl δ Q
  let g := fun T i j => ∑ Q ∈ D, a Q T i j
  have pay : (∑ Q ∈ D, (z Q - L.charge lam δ Q)) ≤ splitMean hx (asLaw μ) g := by
    unfold g
    rw [splitMean_sum hx _ D a]
    refine sum_le_sum fun Q hQ => L.claim_mean hx hl hQ hd hd' μ hμ ?_
    exact L.row_pay hx hl hQ (hs Q hQ) hd hr μ hμ (rows Q hQ)
  have eq : (∑ Q ∈ D, L.charge lam δ Q) = δ*lam*L.totalHeavy/42 := by
    rw [totalHeavy,← mul_assoc,mul_sum,sum_div]
    exact sum_congr rfl fun Q _ => by unfold charge; ring
  rw [sum_sub_distrib,eq] at pay
  change splitMean hx (asLaw μ) (fun T i j =>
    sampleCost c T i j + lpCost c x / 2 - g T i j) ≤ _
  rw [splitMean_sub hx _ (fun T i j => sampleCost c T i j + lpCost c x/2) g]
  have eq' : splitMean hx (asLaw μ) (fun T i j => sampleCost c T i j + lpCost c x/2) =
      splitMean hx (asLaw μ) (sampleCost c) + lpCost c x / 2 := by
    simp only [splitMean, Law.avg_add, Law.avg_const]
  rw [eq',split_mean_cost hx c _ (asLaw_marginal μ)]
  linarith only [pay]

end Reservations.Exterior.Trees.RegionList

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP.Pricing
open Exterior.Exchange Exterior.Trees
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

theorem grid_mean (hc : IsMetric c)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (z : Region d → ℝ)
    (hrow : ∀ R, H.regionList.Row hx lambdaExt_nonneg Column.delta μ R.P (z R)) :
    splitMean hx (asLaw μ) (H.regionList.objective hx lambdaExt_nonneg Column.delta) ≤
      3/2 * lpCost c x - (∑ R, z R) + (Collection.extMultiplier:ℝ)*Grid.missingMass c x d.u := by
  have rows (P) (_ : P ∈ d.nodes) :
      H.regionList.Row hx lambdaExt_nonneg Column.delta μ P (d.atNode z P) := by
    by_cases h : ∃ R : Region d, R.P = P
    · obtain ⟨R,rfl⟩ := h
      rw [atNode_eq]
      exact hrow R
    · exact .inl (by simp [atNode,h])
  have hr : H.regionList.ρ ≤ 0.073 := by
    change (Column.rho:ℝ) ≤ _
    norm_num [Column.rho]
  have hd : 0 ≤ (Column.delta:ℝ) := by norm_num [Column.delta]
  have h := H.regionList.objective_mean hx lambdaExt_nonneg hd (by norm_num [Column.delta])
    hr (fun Q _ => H.price_nonneg Q) μ hμ (d.atNode z) rows
  rw [atNode_sum] at h
  rw [multiplier]
  apply h.trans
  rw [div_mul_eq_mul_div _ (42:ℝ)]
  exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (H.above_total hc) (mul_nonneg hd lambdaExt_nonneg)) (by norm_num : (0:ℝ) ≤ 42)) _

end Reservations.Bands.Schedules
#print axioms Reservations.Bands.Schedules.grid_mean
