import Reservations.TightRegion

/-!
# Nonmixed regional price at small excess, and fallback prices

The deduction equals half of the excess through 0.020. Above that
threshold the collision comparison still gives a price of three times
the excess, capped at the full cut.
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

theorem tight_aggregate (hD : P.image Fin.castSucc ∈ D)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P ≤ 0.02) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    let Q := P.image Fin.castSucc
    let m := means (draws P hx μ hp) Q
    0.178*(L.fee Q - slack x Q/2) ≤ ∑ U ∈ L.children Q, tightComponent x Q U (m U) := by
  let Q := P.image Fin.castSucc
  let m := means (draws P hx μ hp) Q
  let S := L.children Q
  have hLoss : (∑ U ∈ S, (mass x Q U - m U)) ≤ 2+slack x Q-exitMean x μ P := by
    refine le_trans ?_ (Score.lost_mass P hx μ hμ hP hp S (outer Q)
      (fun _ hu => outer_in_cut (L.child_sub hD hu))
      (fun U hu V hv ne => outer_apart (L.child_sub hD hu) (L.siblings Q hD U hu V hv ne)))
    refine sum_le_sum fun U hu => ?_
    rw [L.mass_eq hD hu]
    exact le_rfl
  have h : 2+slack x Q/2 ≤ exitMean x μ P :=
    (attachment_interval hx μ hμ P hP (by linarith)).1
  change 0.178*((∑ U ∈ S, tau paperPolicy.θ (mass x Q U))-slack x Q/2) ≤
    ∑ U ∈ S, tightComponent x Q U (m U)
  unfold tightComponent
  simp only [sum_sub_distrib,←mul_sum] at hLoss ⊢
  linarith only [h,hLoss]

def cutPrice (e : ℝ) := if e ≤ 0.02 then e/2 else min (3*e) (2+e)

def tightAward (Q : Shore (n+1)) :=
  2*L.price Q/9*(0.178*(L.fee Q - cutPrice (slack x Q)))

theorem tight_credit (S : Sample n) (Q U : Shore (n+1)) (p : ℝ) :
    L.credit hx (le_refl (0:ℝ)) 0 S Q U (p*tightPay (mass x Q U)) 0 0 =
      ((p*tightPay (mass x Q U)-1/1000000)/9) * L.full9 S Q U := by
  simp only [credit,zero_div,zero_mul,add_zero,sub_zero]
  change 1/9 * (L.v9 S).paid ∅ Q U _ _ _ = _
  unfold Potential.paid
  have h : (L.v9 S).A Q U = L.full9 S Q U := rfl
  have h' : (L.v9 S).B Q U = L.full9 S Q U := rfl
  rw [h,h']
  norm_num [Trial.tail,Trial.none,Trial.once,Single.payment]
  ring

theorem tight_bound (hD : P.image Fin.castSucc ∈ D)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P ≤ 0.02) (hp : 0 < μ.probEvent (InducesTreeOn P))
    (hs : 0 < L.price (P.image Fin.castSucc)) (hr : L.ρ ≤ 0.0725)
    (hd : ∀ U ∈ L.children (P.image Fin.castSucc), slack x U ≤ 0.284) :
    let Q := P.image Fin.castSucc
    let p := exitMean x μ P
    L.tightAward Q ≤ L.measuredCredit hx (le_refl (0:ℝ)) μ P hp
      (fun U => p * tightPay (mass x Q U)) (fun _ => 0) (fun _ => 0) 0 := by
  let Q := P.image Fin.castSucc
  let z := draws P hx μ hp
  let q := onRegion μ P hp
  let a := μ.probEvent (InducesTreeOn P)
  let p := exitMean x μ P
  let m := means z Q
  let r := fun U => q.avg (fun S => L.full9 S Q U)
  have hp0 : 2 ≤ p := (p_bounds hx μ hμ hP (by linarith)).1
  have hp1 : 0 < p := by linarith only [hp0]
  have hs0 : 0 ≤ 2*L.price Q/9 := by linarith only [show 0 < L.price Q from hs]
  dsimp only [measuredCredit]
  rw [tightAward,cutPrice,ite_eq_left (show slack x (P.image Fin.castSucc) ≤ 0.02 from he)]
  refine le_trans (mul_le_mul_of_nonneg_left (L.tight_aggregate hx hD μ hμ hP he hp) hs0) ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun U hu => ?_
  have h1 := L.tight_child_bound hx hD hu μ hμ hP he hp hs hr (hd U hu)
  change (2*L.price Q/9)*tightComponent x Q U (m U) ≤ a/p *
    (m U*q.avg (fun S => L.credit hx (le_refl (0:ℝ)) 0 S Q U (p*tightPay (mass x Q U)) 0 0))
  simp_rw [L.tight_credit hx]
  rw [q.avg_smul _ (fun S => L.full9 S Q U)]
  have h' : 2*L.price Q*tightComponent x Q U (m U) ≤
      a*(m U*((tightPay (mass x Q U) - 1/1000000/p)*r U)) := h1
  rw [div_mul_eq_mul_div]
  refine le_trans (div_le_div_of_nonneg_right h' (by norm_num : (0:ℝ) ≤ 9)) ?_
  unfold r
  exact le_of_eq (by field_simp)

theorem tight_claim (Q) (hQ : Q ∈ D)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hs : 0 < L.price Q) (hr : L.ρ ≤ 0.0725)
    (hd : ∀ U ∈ L.children Q, slack x U ≤ 0.284)
    (he0 : 0 ≤ slack x Q) :
    L.Claimable hx (le_refl (0:ℝ)) μ 0 Q (L.tightAward Q) := by
  have hs0 : 0 ≤ 2*L.price Q/9 := by positivity
  by_cases he : slack x Q ≤ 0.02
  · rcases (L.children Q).eq_empty_or_nonempty with h|⟨U,hu⟩
    · have hz : L.fee Q = 0 := by simp [fee,h]
      rw [tightAward,cutPrice,ite_eq_left he]
      exact .inl (mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith only [hz,he0]))
    obtain ⟨d,rfl,_,_,_⟩ := L.checked Q hQ U hu
    let P := d.P
    have hP : P.Nonempty := d.left.mono d.sub
    have he' : excess x P ≤ 0.02 := he
    have he2 : excess x P < 2 := by linarith only [he']
    have hp := tree_probability_pos hx μ P hP he2
    exact .inr ⟨P,rfl,hP,he2,hp,_,_,_,fun _ _ => ⟨le_rfl,zero_le_one⟩,
      L.tight_endpoints hx hQ μ hμ hP he' hp,L.tight_bound hx hQ μ hμ hP he' hp hs hr hd⟩
  · rw [tightAward,cutPrice,ite_eq_right he]
    rcases le_total (3*slack x Q) (2+slack x Q) with h|h
    · rw [min_eq_left h,show 0.178*(L.fee Q-3*slack x Q) =
        0.178*L.fee Q-0.534*slack x Q by ring]
      exact L.strong_claim hx Q hQ μ hμ hs (by linarith) hd he0
    · rw [min_eq_right h]
      exact .inl (mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith only [L.fee_le hx hQ]))

end Reservations.Exterior.Trees.RegionList
