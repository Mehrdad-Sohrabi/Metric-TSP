import Reservations.RegionalGain

/-!
# Summing child measurements over the hierarchy

Each term uses the conditional mean of the actual child score. A single
global tour realizes the sum. The remaining endpoint hypotheses are
stated separately for each tested region.
-/
noncomputable section
namespace Reservations.Exterior.Trees.RegionList
open Finset TSPGap RecursiveTSP.Pricing Exchange
open Reservations.Exterior.Trees.Count
open scoped Classical
set_option maxHeartbeats 1500000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {Q U : Shore (n+1)} {lam δ : ℝ}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam)

def measuredCredit (μ : TreeDist n (internal x)) (P : Shore n)
    (hp : 0 < μ.probEvent (InducesTreeOn P))
    (s k t : Shore (n+1) → ℝ) (δ : ℝ) :=
  let Q := P.image Fin.castSucc
  let q := Conditioned.draws P hx μ hp
  μ.probEvent (InducesTreeOn P) / exitMean x μ P *
    ∑ U ∈ L.children Q, means q Q U *
      (onRegion μ P hp).avg (fun S => L.credit hx hl δ S Q U (s U) (k U) (t U))

theorem regional_bound (hpD : P.image Fin.castSucc ∈ D) (hP : P.Nonempty)
    (he : excess x P < 2) (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hp : 0 < μ.probEvent (InducesTreeOn P))
    (s k t : Shore (n+1) → ℝ)
    (ht : ∀ U ∈ L.children (P.image Fin.castSucc), 0 ≤ t U ∧ t U ≤ 1)
    (bound : L.endpointTests (P.image Fin.castSucc) (Conditioned.draws P hx μ hp)
      (exitMean x μ P) s k t) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    L.measuredCredit hx hl μ P hp s k t δ ≤
      splitMean hx (asLaw μ) (fun T i j => L.localSaving T i j hx hl δ (P.image Fin.castSucc)) := by
  let Q := P.image Fin.castSucc
  let q := Conditioned.draws P hx μ hp
  let p := exitMean x μ P
  let r := onRegion μ P hp
  have proper : Q ≠ univ := by
    intro he
    exact last_not_mem P (show Fin.last n ∈ Q by rw [he]; exact mem_univ _)
  have hn : 0 ≤ excess x P := sub_nonneg.mpr (hx.2.2 Q (hP.image Fin.castSucc) proper)
  have pos : 0 < p := lt_of_lt_of_le (by linarith only [hn])
    (attachment_interval hx μ hμ P hP he).1
  have hh := r.avg_mono (L.fixed_bound hx hl hpD hP he μ hμ hp s k t ht bound hd hd')
  let f := fun U S => L.credit hx hl δ S Q U (s U) (k U) (t U)
  let g := fun S => q.avg (L.fixed hx hl δ Q S)
  have pay : (∑ U ∈ L.children Q, means q Q U * r.avg (f U)) ≤ p * r.avg g := by
    change r.avg (fun S => ∑ U ∈ L.children Q, means q Q U * f U S) ≤
      r.avg (fun S => p * g S) at hh
    rw [r.avg_sum _ (fun U S => means q Q U * f U S),r.avg_smul _ g] at hh
    simp only [Law.avg_smul] at hh
    exact hh
  rw [L.revenue hx hl δ hpD μ hμ hp]
  exact le_trans (mul_le_mul_of_nonneg_left pay (div_nonneg hp.le pos.le)) (by
    rw [← mul_assoc,div_mul_cancel₀ _ pos.ne'])

end Reservations.Exterior.Trees.RegionList
