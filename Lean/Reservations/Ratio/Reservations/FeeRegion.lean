import Reservations.FeeInside

/-!
# A uniform nine-position saving per proper region

The total loss of exterior mass after conditioning is at most half the
parent excess. The two factors in the credit can therefore be summed
without paying a separate copy of the excess for each child.
-/
noncomputable section
namespace Reservations.Exterior.Trees.RegionList
open Finset TSPGap RecursiveTSP.Pricing Exchange Incidence
open Reservations.Exterior.Trees.Count
open Conditioned
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {Q U : Shore (n+1)} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))

include hx in
theorem fee_le (hD : Q ∈ D) :
    L.fee Q ≤ 2+slack x Q := by
  have h : L.fee Q ≤ ∑ U ∈ L.children Q, mass x Q U :=
    sum_le_sum (fun _ _ => min_le_left _ _)
  unfold slack
  linarith only [h,L.total_mass hx hD]

theorem aggregate_fee (hD : P.image Fin.castSucc ∈ D)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P < 2) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    let Q := P.image Fin.castSucc
    let m := means (draws P hx μ hp) Q
    0.0979*L.fee Q - 0.365*slack x Q ≤ (1-slack x Q/2)*
      ∑ U ∈ L.children Q, chargePart x Q U (m U) := by
  let Q := P.image Fin.castSucc
  let m := means (draws P hx μ hp) Q
  let S := L.children Q
  have hp' : 2+slack x Q/2 ≤ exitMean x μ P ∧ exitMean x μ P ≤ 2+slack x Q :=
    attachment_interval hx μ hμ P hP he
  have hM : (∑ U ∈ S, m U) ≤ 2+slack x Q :=
    le_trans (L.mean_sum hx hD μ hp (Subset.refl S)) hp'.2
  have hLoss : (∑ U ∈ S, (mass x Q U - m U)) ≤ slack x Q/2 := by
    apply le_trans _ (show 2+slack x Q - exitMean x μ P ≤ slack x Q/2 by linarith only [hp'.1])
    refine le_trans ?_ (Score.lost_mass P hx μ hμ hP hp S (outer Q)
      (fun _ hu => outer_in_cut (L.child_sub hD hu))
      (fun U hu V hv ne => outer_apart (L.child_sub hD hu) (L.siblings Q hD U hu V hv ne)))
    refine sum_le_sum fun U hu => ?_
    rw [L.mass_eq hD hu]
    exact le_rfl
  have he0 : 0 ≤ slack x Q := slack_nn hx hP
  have he' : slack x Q < 2 := he
  have lower : 0.0979*L.fee Q - (0.267+0.081*slack x Q)*slack x Q ≤
      ∑ U ∈ S, chargePart x Q U (m U) := by
    change 0.0979*(∑ U ∈ S, tau paperPolicy.θ (mass x Q U)) - _ ≤ _
    unfold chargePart
    simp only [sum_sub_distrib,←mul_sum] at hLoss ⊢
    linarith only [hLoss,mul_le_mul_of_nonneg_left hM he0]
  apply le_trans _ (mul_le_mul_of_nonneg_left lower (by linarith only [he'] : 0 ≤ 1-slack x Q/2))
  change 0.0979*L.fee Q - 0.365*slack x Q ≤ _
  linarith only [he0,mul_le_mul_of_nonneg_left (L.fee_le hx hD) he0,
    sq_nonneg (slack x Q),mul_nonneg he0 (sq_nonneg (slack x Q))]

def feeBound (Q : Shore (n+1)) := (2*L.price Q/9)*(0.0979*L.fee Q - 0.365*slack x Q)

theorem fee_bound (hD : P.image Fin.castSucc ∈ D)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P < 2) (hp : 0 < μ.probEvent (InducesTreeOn P))
    (hs : 0 < L.price (P.image Fin.castSucc)) (hr : L.ρ ≤ 0.073)
    (hd : ∀ U ∈ L.children (P.image Fin.castSucc), slack x U ≤ 0.284) :
    let Q := P.image Fin.castSucc
    let p := exitMean x μ P
    L.feeBound Q ≤ L.measuredCredit hx (le_refl (0:ℝ)) μ P hp
      (fun U => p * L.coeff Q U) (fun _ => 0) (fun _ => 0) 0 := by
  let Q := P.image Fin.castSucc
  let z := draws P hx μ hp
  let q := onRegion μ P hp
  let a := μ.probEvent (InducesTreeOn P)
  let p := exitMean x μ P
  let m := means z Q
  let r := fun U => q.avg (fun S => L.full9 S Q U)
  let B := fun U => m U * ((L.coeff Q U - 1/1000000/p)*r U)
  have hp0 : 2 ≤ p := (p_bounds hx μ hμ hP he).1
  have hp1 : 0 < p := by linarith only [hp0]
  have h₀ : 0 ≤ ∑ U ∈ L.children Q, B U := by
    refine sum_nonneg fun U hu => ?_
    have hm : 0 ≤ m U := sum_nonneg fun _ _ => mul_nonneg (z.nonneg _) (Nat.cast_nonneg _)
    have hr0 : 0 ≤ r U := sum_nonneg fun _ _ => mul_nonneg (q.nonneg _)
      (mul_nonneg (by norm_num) (le_max_left _ _))
    exact mul_nonneg hm (mul_nonneg (sub_nonneg.mpr (le_trans ((div_le_iff₀ hp1).mpr
      (by linarith only [hp0] : 1/1000000 ≤ 0.03*p)) (L.coeff_pos hD hu))) hr0)
  have h₁ : 2*L.price Q*(∑ U ∈ L.children Q, chargePart x Q U (m U)) ≤
      ∑ U ∈ L.children Q, B U := by
    rw [mul_sum]
    exact sum_le_sum fun U hu => L.child_fee hx hD hu μ hμ hP he hp hs hr (hd U hu)
  have h₂ : 1-slack x Q/2 ≤ a := internal_probability hx μ P hP
  have h₃ : 0 ≤ 1-slack x Q/2 := by linarith only [show slack x Q < 2 from he]
  have hs0 : 0 ≤ 2*L.price Q/9 := by linarith only [show 0 < L.price Q from hs]
  refine le_trans (mul_le_mul_of_nonneg_left (L.aggregate_fee hx hD μ hμ hP he hp) hs0) ?_
  refine le_trans ?_ (show a/9 * (∑ U ∈ L.children Q, B U) ≤ _ from ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 9)) h₀)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (div_nonneg h₃ (by norm_num)))
    exact le_of_eq (by ring)
  · dsimp only [measuredCredit]
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun U _ => ?_
    change a/9*(m U*((L.coeff Q U - 1/1000000/p)*r U)) ≤ a/p *
      (m U*q.avg (fun S => L.credit hx (le_refl (0:ℝ)) 0 S Q U (p*L.coeff Q U) 0 0))
    simp_rw [L.unit_credit hx]
    rw [q.avg_smul _ (fun S => L.full9 S Q U)]
    unfold r
    exact le_of_eq (by field_simp)

theorem fee_claim (Q) (hQ : Q ∈ D)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hs : 0 < L.price Q) (hr : L.ρ ≤ 0.073)
    (hd : ∀ U ∈ L.children Q, slack x U ≤ 0.284)
    (he0 : 0 ≤ slack x Q) :
    L.Claimable hx (le_refl (0:ℝ)) μ 0 Q (L.feeBound Q) := by
  have hs0 : 0 ≤ 2*L.price Q/9 := by positivity
  rcases (L.children Q).eq_empty_or_nonempty with h|⟨U,hu⟩
  · have hz : L.fee Q = 0 := by simp [fee,h]
    exact .inl (mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith only [hz,he0]))
  obtain ⟨d,rfl,_,_,_⟩ := L.checked Q hQ U hu
  let P := d.P
  by_cases he : excess x P < 2
  · have hP : P.Nonempty := d.left.mono d.sub
    have hp := tree_probability_pos hx μ P hP he
    exact .inr ⟨P,rfl,hP,he,hp,_,_,_,fun _ _ => ⟨le_rfl,zero_le_one⟩,
      L.share_endpoints hx hQ μ hμ hP he hp,L.fee_bound hx hQ μ hμ hP he hp hs hr hd⟩
  · have h : 2 ≤ slack x (d.P.image Fin.castSucc) := le_of_not_gt he
    exact .inl (mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith only [h,L.fee_le hx hQ]))

end Reservations.Exterior.Trees.RegionList
