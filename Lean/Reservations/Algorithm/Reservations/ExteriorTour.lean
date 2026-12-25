import Reservations.Benchmark

/-!
# Exterior comparison from singleton endpoint tests

The endpoint comparisons are explicit inputs. Regions that are skipped
or have no eligible candidate require no comparison. The resulting
saving is summed over the entire hierarchy on the same tour.
-/
noncomputable section
namespace Reservations.Exterior.Trees.RegionList
open Finset TSPGap RecursiveTSP.Pricing Exchange
open scoped Classical
set_option maxHeartbeats 1500000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {Q U : Shore (n+1)} {lam δ : ℝ}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam)

theorem local_nonneg (hd : 0 ≤ δ) (hd' : δ ≤ 1) (Q : Shore (n+1))
    (T : Sample n) (i j : RootLabel n) :
    0 ≤ L.localSaving T i j hx hl δ Q := by
  have nn (v : Potential (n+1)) (R K N) : 0 ≤ v.integrated R Q K N := by
    refine sum_nonneg fun t _ => mul_nonneg (v.nonneg _ _)
      (Single.hit_nonneg _ _ _ fun U _ => v.tail_prob R Q U t)
  unfold localSaving
  split
  · exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr hd') (div_nonneg (nn _ _ _ _) (by norm_num)))
      (mul_nonneg hd (div_nonneg (nn _ _ _ _) (by norm_num)))
  · exact le_rfl

def Claimable (μ : TreeDist n (internal x)) (δ : ℝ) (Q : Shore (n+1)) (z : ℝ) : Prop :=
  z ≤ 0 ∨
    ∃ P : Shore n, Q = P.image Fin.castSucc ∧ P.Nonempty ∧ excess x P < 2 ∧
    ∃ (hp : 0 < μ.probEvent (InducesTreeOn P)) (s k t : Shore (n+1) → ℝ),
      (∀ U ∈ L.children Q, 0 ≤ t U ∧ t U ≤ 1) ∧
      L.endpointTests Q (Conditioned.draws P hx μ hp) (exitMean x μ P) s k t ∧
      z ≤ L.measuredCredit hx hl μ P hp s k t δ

theorem benchmark_tour (hn : 2 ≤ n) (hc : IsMetric c)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (z : Shore (n+1) → ℝ) (tests : ∀ Q ∈ D, L.Claimable hx hl μ δ Q (z Q)) :
    TourAt c (3/2 * lpCost c x - ∑ Q ∈ D, z Q) := by
  refine (L.hit_mean hx hl hn hc hd hd' μ).mono (sub_le_sub_left (sum_le_sum ?_) _)
  intro Q hQ
  rcases tests Q hQ with hz|⟨P,rfl,hP,he,hp,s,k,t,ht,hb,hz⟩
  · have h := splitMean_mono hx (asLaw μ) (f := fun _ _ _ => 0)
      (g := fun T i j => L.localSaving T i j hx hl δ Q)
      (L.local_nonneg hx hl hd hd' Q)
    apply le_trans hz
    simpa only [splitMean,Law.avg_const] using h
  · exact le_trans hz (L.regional_bound hx hl hQ hP he μ hμ hp s k t ht hb hd hd')

end Reservations.Exterior.Trees.RegionList
