import Reservations.WinnerRegion

/-!
# Pricing a whole region

Only the conditional loss of mass from the actual candidate list is
paid here. If the conditional exit mean remains large this loss is
small. Both effects use the same parent excess.
-/
noncomputable section
namespace Reservations.Exterior.Trees.RegionList
open Finset TSPGap RecursiveTSP.Pricing Exchange Incidence
open Reservations.Exterior.Trees.Count
open Conditioned Single
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {Q U : Shore (n+1)} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))

theorem cut_payment {A e M z p : ℝ} (hA : A ≤ 2+e) (he : 0 ≤ e) (he' : e < 2)
    (hp : 2 ≤ p) (hp' : p ≤ 2+e) (hM : M ≤ p) (hz : z ≤ 2+e-p) :
    0.178*A - 0.51*e ≤ (1-e/2)*(0.178*A - 0.178*z - loss p e*M) := by
  have hl : 0 ≤ loss p e := by unfold loss; linarith
  have h1 : 0.178*z+loss p e*M ≤ 0.3044*e+0.1522*e^2 := by
    have h := mul_le_mul_of_nonneg_left (hM.trans hp') hl
    unfold loss at h ⊢
    linarith only [h,hz,hp',mul_le_mul_of_nonneg_left hp' he]
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1-e/2)
  linarith only [h2,he,mul_le_mul_of_nonneg_left hA he,mul_nonneg he (sq_nonneg (e-445/761))]

theorem winner_aggregate (hD : P.image Fin.castSucc ∈ D)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P < 2) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    let Q := P.image Fin.castSucc
    let m := means (draws P hx μ hp) Q
    0.178*L.fee Q - 0.51*slack x Q ≤ (1-slack x Q/2)*
      ∑ U ∈ L.children Q, apportioned x Q U (exitMean x μ P) (m U) := by
  let Q := P.image Fin.castSucc
  let m := means (draws P hx μ hp) Q
  let S := L.children Q
  have hM : (∑ U ∈ S, m U) ≤ exitMean x μ P := L.mean_sum hx hD μ hp (Subset.refl S)
  have hLoss : (∑ U ∈ S, (mass x Q U - m U)) ≤ 2+slack x Q-exitMean x μ P := by
    refine le_trans ?_ (Score.lost_mass P hx μ hμ hP hp S (outer Q)
      (fun _ hu => outer_in_cut (L.child_sub hD hu))
      (fun U hu V hv ne => outer_apart (L.child_sub hD hu) (L.siblings Q hD U hu V hv ne)))
    refine sum_le_sum fun U hu => ?_
    rw [L.mass_eq hD hu]
    exact le_rfl
  have h := cut_payment (L.fee_le hx hD) (slack_nn hx hP) he (p_bounds hx μ hμ hP he).1
    (attachment_interval hx μ hμ P hP he).2 hM hLoss
  dsimp only
  unfold apportioned
  simp only [sum_sub_distrib,←mul_sum] at h ⊢
  exact h

def strongFee (Q : Shore (n+1)) := (2*L.price Q/9)*(0.178*L.fee Q - 0.534*slack x Q)

theorem winner_credit (S : Sample n) (Q U : Shore (n+1)) (p : ℝ) :
    L.credit hx (le_refl (0:ℝ)) 0 S Q U (p*winner (mass x Q U) p) 0 0 =
      ((p*winner (mass x Q U) p-1/1000000)/9) * L.full9 S Q U := by
  simp only [credit,zero_div,zero_mul,add_zero,sub_zero]
  change 1/9 * (L.v9 S).paid ∅ Q U _ _ _ = _
  unfold Potential.paid
  have h : (L.v9 S).A Q U = L.full9 S Q U := rfl
  have h' : (L.v9 S).B Q U = L.full9 S Q U := rfl
  rw [h,h']
  norm_num [Trial.tail,Trial.none,Trial.once,Single.payment]
  ring

theorem winner_bound (hD : P.image Fin.castSucc ∈ D)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P < 1) (hp : 0 < μ.probEvent (InducesTreeOn P))
    (hs : 0 < L.price (P.image Fin.castSucc)) (hr : L.ρ ≤ 0.073)
    (hd : ∀ U ∈ L.children (P.image Fin.castSucc), slack x U ≤ 0.284) :
    let Q := P.image Fin.castSucc
    let p := exitMean x μ P
    L.strongFee Q ≤ L.measuredCredit hx (le_refl (0:ℝ)) μ P hp
      (fun U => p * winner (mass x Q U) p) (fun _ => 0) (fun _ => 0) 0 := by
  have he2 : excess x P < 2 := by linarith
  let Q := P.image Fin.castSucc
  let z := draws P hx μ hp
  let q := onRegion μ P hp
  let a := μ.probEvent (InducesTreeOn P)
  let p := exitMean x μ P
  let m := means z Q
  let r := fun U => q.avg (fun S => L.full9 S Q U)
  let B := fun U => m U * ((winner (mass x Q U) p - 1/1000000/p)*r U)
  have hp0 : 2 ≤ p := (p_bounds hx μ hμ hP he2).1
  have hp1 : 0 < p := by linarith only [hp0]
  have h₀ : 0 ≤ ∑ U ∈ L.children Q, B U := by
    refine sum_nonneg fun U hu => ?_
    have hm : 0 ≤ m U := sum_nonneg fun _ _ => mul_nonneg (z.nonneg _) (Nat.cast_nonneg _)
    have hr0 : 0 ≤ r U := sum_nonneg fun _ _ => mul_nonneg (q.nonneg _)
      (mul_nonneg (by norm_num) (le_max_left _ _))
    have hp3 : p ≤ 3 := by
      dsimp only [p]
      linarith only [he,(attachment_interval hx μ hμ P hP he2).2]
    exact mul_nonneg hm (mul_nonneg (winner_pos hp0 hp3 (pairSum_nonneg hx.1 _ _) (L.mass_le hD hu)) hr0)
  have h₁ : 2*L.price Q*(∑ U ∈ L.children Q, apportioned x Q U p (m U)) ≤
      ∑ U ∈ L.children Q, B U := by
    rw [mul_sum]
    exact sum_le_sum fun U hu => L.winner_child_bound hx hD hu μ hμ hP he hp hs hr (hd U hu)
  have h₂ : 1-slack x Q/2 ≤ a := internal_probability hx μ P hP
  have h₃ : 0 ≤ 1-slack x Q/2 := by linarith only [show slack x Q < 2 from he2]
  have hs0 : 0 ≤ 2*L.price Q/9 := by linarith only [show 0 < L.price Q from hs]
  have hz : 0.178*L.fee Q - 0.534*slack x Q ≤ 0.178*L.fee Q - 0.51*slack x Q :=
    by linarith only [show 0 ≤ slack x Q from slack_nn hx hP]
  refine le_trans (mul_le_mul_of_nonneg_left (hz.trans (L.winner_aggregate hx hD μ hμ hP he2 hp)) hs0) ?_
  refine le_trans ?_ (show a/9 * (∑ U ∈ L.children Q, B U) ≤ _ from ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 9)) h₀)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (div_nonneg h₃ (by norm_num)))
    exact le_of_eq (by ring)
  · dsimp only [measuredCredit]
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun U _ => ?_
    change a/9*(m U*((winner (mass x Q U) p - 1/1000000/p)*r U)) ≤ a/p *
      (m U*q.avg (fun S => L.credit hx (le_refl (0:ℝ)) 0 S Q U (p*winner (mass x Q U) p) 0 0))
    simp_rw [L.winner_credit hx]
    rw [q.avg_smul _ (fun S => L.full9 S Q U)]
    unfold r
    exact le_of_eq (by field_simp)

theorem strong_claim (Q) (hQ : Q ∈ D)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hs : 0 < L.price Q) (hr : L.ρ ≤ 0.073)
    (hd : ∀ U ∈ L.children Q, slack x U ≤ 0.284)
    (he0 : 0 ≤ slack x Q) :
    L.Claimable hx (le_refl (0:ℝ)) μ 0 Q (L.strongFee Q) := by
  have hs0 : 0 ≤ 2*L.price Q/9 := by positivity
  rcases (L.children Q).eq_empty_or_nonempty with h|⟨U,hu⟩
  · have hz : L.fee Q = 0 := by simp [fee,h]
    exact .inl (mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith only [hz,he0]))
  obtain ⟨d,rfl,_,_,_⟩ := L.checked Q hQ U hu
  let P := d.P
  by_cases he : excess x P < 1
  · have hP : P.Nonempty := d.left.mono d.sub
    have he2 : excess x P < 2 := by linarith
    have hp := tree_probability_pos hx μ P hP he2
    exact .inr ⟨P,rfl,hP,he2,hp,_,_,_,fun _ _ => ⟨le_rfl,zero_le_one⟩,
      L.winner_endpoints hx hQ μ hμ hP he2 hp,L.winner_bound hx hQ μ hμ hP he hp hs hr hd⟩
  · have h : 1 ≤ slack x (d.P.image Fin.castSucc) := le_of_not_gt he
    exact .inl (mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith only [h,L.fee_le hx hQ]))

end Reservations.Exterior.Trees.RegionList
