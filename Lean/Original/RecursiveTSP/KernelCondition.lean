import RecursiveTSP.BoundaryLaw

/-!
# Closed properties under connectivity and avoidance conditioning

On supported trees the exponent of the tilt is the sum of two
nonnegative integers, the deficiency of the internal forest and the
number of forbidden labels. At zero precisely the required joint face
survives. The normalizing masses are constants throughout the limit.
-/

noncomputable section
namespace RecursiveTSP.Exterior
open TSPGap Finset

theorem conditional_closed {n : ℕ} {y : Sym2 (Fin n) → ℝ}
    (μ : TreeDist n y) (W : Finset (Fin n)) (hw : W.Nonempty) (B : Labels n)
    (P : (Labels n → ℝ) → Prop) (hc : IsClosed {w | P w})
    (h : ∀ (f : Sym2 (Fin n) → ℝ), (∀ e, 0 < f e) →
      ∀ z : ℝ, P (fun T => z * (μ.prob T * ∏ e ∈ T, f e))) :
    P (avoidDist (connLaw μ W) B) := by
  let F := internalEdges W
  let m := W.card - 1
  let a := connMass μ W
  let b := totalMass (avoidWeight (connLaw μ W) B)
  have ceiling (T : Labels n) (ht : μ.prob T ≠ 0) : (T ∩ F).card ≤ m := by
    rw [inter_comm]
    have ht' := card_internal_inter_add_one_le (μ.support_spanningTree T ht) hw
    unfold F m
    omega
  let g : ℝ → Labels n → ℝ := fun t T =>
    μ.prob T / a / b * t ^ (m - (T ∩ F).card) * t ^ (T ∩ B).card
  have hg : Continuous g := continuous_pi fun T => by
    dsimp only [g]
    fun_prop
  have positive : Set.Ioi (0:ℝ) ⊆ g ⁻¹' {w | P w} := by
    intro t ht
    change 0 < t at ht
    let f := fun e => (if e ∈ F then t⁻¹ else 1) * (if e ∈ B then t else 1)
    have hf (e) : 0 < f e := by unfold f; split_ifs <;> positivity
    have heq : g t = fun T => (t^m / a / b) * (μ.prob T * ∏ e ∈ T, f e) := by
      funext T
      dsimp only [g,f]
      by_cases hz : μ.prob T = 0
      · simp [hz]
      rw [prod_mul_distrib, prod_ite_mem T F (fun _ => t⁻¹), prod_ite_mem T B (fun _ => t),
        prod_const, prod_const, inv_pow, pow_sub₀ t ht.ne' (ceiling T hz)]
      simp only [div_eq_mul_inv]
      ring
    change P (g t)
    rw [heq]
    exact h f hf _
  have hzero : g 0 = avoidDist (connLaw μ W) B := by
    funext T
    change _ = avoidWeight (connLaw μ W) B T / b
    rw [avoidWeight_apply]
    change μ.prob T / a / b * (0:ℝ) ^ (m - (T ∩ F).card) * 0 ^ (T ∩ B).card =
      (if (T ∩ B).card = 0 then faceWeight μ.prob (indicatorCost F) m T / a else 0) / b
    rw [faceWeight_indicatorCost_apply]
    by_cases hb : (T ∩ B).card = 0
    · rw [ite_eq_left hb, hb, pow_zero, mul_one]
      by_cases ha : (T ∩ F).card = m
      · rw [ite_eq_left ha, ha, Nat.sub_self, pow_zero, mul_one]
      rw [ite_eq_right ha]
      by_cases hz : μ.prob T = 0
      · simp [hz]
      rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (ceiling T hz) ha))]
      simp
    · rw [ite_eq_right hb, zero_pow hb, mul_zero, zero_div]
  rw [← hzero]
  have hz : (0:ℝ) ∈ closure (Set.Ioi (0:ℝ)) := by rw [closure_Ioi]; exact le_refl (0:ℝ)
  exact closure_minimal positive (hc.preimage hg) hz

end RecursiveTSP.Exterior
