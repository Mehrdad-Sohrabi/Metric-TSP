import Reservations.ChildBound

/-!
# A direct LP-only exterior branch

In this branch neither the maximum-entropy law nor the singleton
matrix inequality appears in the input. The scalar test involves the
cuts, ordered child list and prices. The proof instantiates the
nine-position bound simultaneously on the whole hierarchy.
-/
noncomputable section
namespace Reservations.Exterior.Trees.RegionList
open Finset TSPGap RecursiveTSP.Pricing Exchange
open Reservations.Exterior.Trees.Count
open Conditioned
open scoped Classical
set_option maxHeartbeats 1500000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {Q U : Shore (n+1)} (L : RegionList c x D)
    (hx : x ∈ subtourLP (n+1))

theorem unit_credit (S : Sample n) (Q U : Shore (n+1)) (p : ℝ) :
    L.credit hx (le_refl (0:ℝ)) 0 S Q U (p*L.coeff Q U) 0 0 =
      ((p*L.coeff Q U-1/1000000)/9) * L.full9 S Q U := by
  simp only [credit,zero_div,zero_mul,add_zero,sub_zero]
  change 1/9 * (L.v9 S).paid ∅ Q U _ _ _ = _
  unfold Potential.paid
  have h : (L.v9 S).A Q U = L.full9 S Q U := rfl
  have h' : (L.v9 S).B Q U = L.full9 S Q U := rfl
  rw [h,h']
  norm_num [Trial.tail,Trial.none,Trial.once,Single.payment]
  ring

/-- The reserved one-millionth in the endpoint estimate costs at most
one half-millionth after division by the expected number of exits. -/
theorem scaled_credit {a b f m r t g p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (ha' : a ≤ f) (hb' : b ≤ m) (hr' : r ≤ t) (hg : 0.03 ≤ g) (hp : 2 ≤ p) :
    a*b*((g-1/2000000)*r/9) ≤ f/p*(m*(((p*g-1/1000000)/9)*t)) := by
  have hp' : 0 < p := by linarith
  have hc : g-1/2000000 ≤ (p*g-1/1000000)/p := by
    rw [le_div_iff₀ hp']
    linarith
  have hn : 0 ≤ g-1/2000000 := by linarith
  have hs := mul_le_mul hc hr' hr (hn.trans hc)
  have hm := mul_le_mul ha' hb' hb (ha.trans ha')
  refine le_trans (mul_le_mul hm (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 9))
    (div_nonneg (mul_nonneg hn hr) (by norm_num)) (mul_nonneg (ha.trans ha') (hb.trans hb'))) ?_
  exact le_of_eq (by field_simp)

theorem within_budget (hD : P.image Fin.castSucc ∈ D)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P < 2) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    let Q := P.image Fin.castSucc
    let p := exitMean x μ P
    L.test Q ≤ L.measuredCredit hx (le_refl (0:ℝ)) μ P hp
      (fun U => p * L.coeff Q U) (fun _ => 0) (fun _ => 0) 0 := by
  let Q := P.image Fin.castSucc
  let p := exitMean x μ P
  let q := onRegion μ P hp
  let z := draws P hx μ hp
  have he' : slack x Q < 2 := he
  dsimp only [measuredCredit]
  rw [test,ite_eq_left he',mul_sum]
  refine sum_le_sum fun U hu => ?_
  have hmean := (L.mean_interval hx hD hu μ hμ hP hp).1
  have hr := L.repair_mean_lower hx hD hu μ hμ he hp
  have hh := internal_probability hx μ P hP
  have he0 : 0 ≤ 1 - slack x Q/2 := by linarith
  have hr0 : 0 ≤ L.repairValue Q U := mul_nonneg (by norm_num) (le_max_left _ _)
  have hsum : q.avg (fun S => L.credit hx (le_refl (0:ℝ)) 0 S Q U (p*L.coeff Q U) 0 0) =
      ((p*L.coeff Q U-1/1000000)/9)* q.avg (fun S => L.full9 S Q U) := by
    simp_rw [L.unit_credit hx]
    exact q.avg_smul _ _
  change L.childCredit Q U ≤ μ.probEvent (InducesTreeOn P) / p *
    (means z Q U * q.avg (fun S => L.credit hx (le_refl (0:ℝ)) 0 S Q U (p*L.coeff Q U) 0 0))
  rw [hsum]
  exact scaled_credit he0 (le_max_left _ _) hr0 hh hmean hr
    (L.coeff_pos hD hu) (p_bounds hx μ hμ hP he).1

theorem direct_claim (Q) (hQ : Q ∈ D)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ) :
    L.Claimable hx (le_refl (0:ℝ)) μ 0 Q (L.test Q) := by
  rcases (L.children Q).eq_empty_or_nonempty with h|⟨U,hu⟩
  · exact .inl (by simp [test,h])
  obtain ⟨d,rfl,_,_,_⟩ := L.checked Q hQ U hu
  let P := d.P
  by_cases he : excess x P < 2
  · have hP : P.Nonempty := d.left.mono d.sub
    have hp := tree_probability_pos hx μ P hP he
    exact .inr ⟨P,rfl,hP,he,hp,_,_,_,fun _ _ => ⟨le_rfl,zero_le_one⟩,
      L.share_endpoints hx hQ μ hμ hP he hp,L.within_budget hx hQ μ hμ hP he hp⟩
  · have h : ¬ slack x (d.P.image Fin.castSucc) < 2 := he
    exact .inl (by simp [test,h])

theorem price_tour (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) :
    TourAt c (3/2*lpCost c x - ∑ Q ∈ D, L.test Q) := by
  obtain ⟨μ,hμ,_⟩ := exterior_events hn hx
  exact L.benchmark_tour hx (le_refl (0:ℝ)) hn hc le_rfl zero_le_one μ hμ L.test
    (fun Q hQ => L.direct_claim hx Q hQ μ hμ)

theorem price_target (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (enough : (Column.margin:ℝ)*lpCost c x ≤ ∑ Q ∈ D, L.test Q) : DraftTour c x := by
  apply strict_of_uniform hc hx
  apply (L.price_tour hn hc hx).mono
  unfold uniform
  linarith

end Reservations.Exterior.Trees.RegionList
