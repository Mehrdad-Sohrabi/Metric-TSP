import Reservations.MemberCharges

/-!
# The candidate tolls `d⁺` inside the joint allowance (Lemma `head:joint`)

The head residual `HeadCoreOpen` (`MemberCharges.lean`) still carries `c_Q·∑_R s_R·smallPart R`,
the small deductions `d⁺_U = ½ min(s₀, 2.5(1 − b_U)) min(e_U, e_*)` of the nonmixed child fees at
candidate children. The draft pays them per child inside Lemma `head:joint` (Draft lines
3240–3281): "If `b' ≤ θ`, the unused `(1/2 − θ)ργF_η(r)` in the second branch of the maximum pays
`c_* d_v⁺` … For `θ < b' ≤ 1/2` use `t_v ≤ r/2` and `R/(2θ) − R/2 ≥ c_*(s₀/2 + 0.04)` … [for
`b' > 1/2`] paying `d_v⁺` from the unused continuation below one".

This file does what can be done before the per-child costs of the lemma (`R(t_v − p_v)`, the head
cost `μγH'_v` and the continuation, which in Lean sit inside `γ·tab.average`) are decomposed:

* `smallToll U` is `d⁺_U` as a function of the member `U` (zero off candidates), and
  `smallPart_le_bill` shows `∑_R s_R·smallPart R ≤ bill(smallToll)`: the tolls are charges at
  remaining children at their arrival prices, like the joint allowance itself.
* `HeadJointOpen τ` is `HeadCoreOpen τ` with `c_Q·d⁺_U` subtracted from the joint allowance
  `Child.joint(e_U)` at each remaining child instead of being added on the cost side. This is the
  draft's form: Lemma `head:joint` bounds the per-child costs **plus** `c_* d⁺ ≥ c_Q d⁺` by the
  joint formula. `headCore_of_joint` proves `HeadJointOpen τ → HeadCoreOpen τ`, so `smallPart`
  is no longer a separate obligation.
* `joint_premises`: all eleven numerical premises the lemma's proof states hold with the project's
  constants (exact rational arithmetic).
* `toll_low` and `toll_mid`: the scalar payments of the first two cases. For `b' ≤ θ`,
  `c_* d⁺ ≤ (1/2 − θ)ργ F_η(r)`, the unused part of the second branch of the maximum in
  `Child.joint`; for `θ < b' ≤ 1/2`, `c_*(d⁺ + 0.04(r − 0.02)₊) ≤ (R/(2θ) − R/2) r`, the gap
  between that branch's `Rr/(2θ)` and the path cost `R t_v ≤ Rr/2`.
-/
noncomputable section

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Controls.Region
open scoped Classical
set_option maxHeartbeats 4000000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- The small deduction `d⁺_U` of a member: its toll as a candidate child of an eligible region
(zero if it is not a candidate). -/
def smallToll (U : Finset (Fin (n+1))) : ℝ :=
  ∑ R : Region d, if eligibleRegion R ∧ U ∈ (H.localPlan R).candidates then
    min s0 (2.5*(1-R.outer U))*min (Grid.excess x U) (Column.fixed:ℝ)/2 else 0

/-- **The small deductions are charges at remaining children.** -/
theorem smallPart_le_bill (hc : IsMetric c) :
    ∑ R : Region d, R.price*H.smallPart R ≤ Grid.bill hc d.u H.removals H.smallToll := by
  classical
  set E := (univ : Finset (Region d)).filter fun R => eligibleRegion R
  have hdisj : (E : Set (Region d)).PairwiseDisjoint fun R => (H.localPlan R).candidates := by
    intro R _ R' _ hne
    refine disjoint_left.mpr fun U h h' => hne ?_
    exact Grid.child_unique (H.candidate_child R h) (H.candidate_child R' h')
  -- the toll of a candidate under its own region (a candidate has a unique region)
  have hterm : ∀ R ∈ E, ∀ U ∈ (H.localPlan R).candidates,
      H.smallToll U = min s0 (2.5*(1-R.outer U))*min (Grid.excess x U) (Column.fixed:ℝ)/2 := by
    intro R hR U hU
    have hR' : eligibleRegion R := (mem_filter.mp hR).2
    unfold smallToll
    rw [sum_eq_single R]
    · rw [if_pos ⟨hR',hU⟩]
    · intro R' _ hne
      rw [if_neg]
      rintro ⟨_,h'⟩
      exact hne (Grid.child_unique (H.candidate_child R' h') (H.candidate_child R hU))
    · intro h
      exact absurd (mem_univ R) h
  have h1 : ∑ R : Region d, R.price*H.smallPart R =
      ∑ R ∈ E, ∑ U ∈ (H.localPlan R).candidates,
        Grid.arrival hc d.u U*(min s0 (2.5*(1-R.outer U))*min (Grid.excess x U)
          (Column.fixed:ℝ)/2) := by
    rw [sum_filter]
    refine sum_congr rfl fun R _ => ?_
    unfold smallPart
    split_ifs
    · rw [mul_sum]
      refine sum_congr rfl fun U hU => ?_
      rw [(Grid.child_info hc R (H.candidate_child R hU)).2]
    · simp
  rw [h1]
  calc ∑ R ∈ E, ∑ U ∈ (H.localPlan R).candidates,
        Grid.arrival hc d.u U*(min s0 (2.5*(1-R.outer U))*min (Grid.excess x U)
          (Column.fixed:ℝ)/2)
      ≤ ∑ R ∈ E, ∑ U ∈ (H.localPlan R).candidates, Grid.arrival hc d.u U*H.smallToll U := by
        refine sum_le_sum fun R hR => sum_le_sum fun U hU => ?_
        rw [hterm R hR U hU]
    _ = ∑ U ∈ E.biUnion (fun R => (H.localPlan R).candidates),
          Grid.arrival hc d.u U*H.smallToll U := (sum_biUnion hdisj).symm
    _ ≤ Grid.bill hc d.u H.removals H.smallToll := by
        rw [active_eq H hc]
        apply sum_le_sum_of_subset_of_nonneg
        · intro U hU
          obtain ⟨R,-,hR⟩ := mem_biUnion.mp hU
          refine mem_filter.mpr ⟨(Grid.child_info hc R (H.candidate_child R hR)).1,?_⟩
          exact H.final_not_removed (mem_filter.mp hR).1
        · intro U _ hnot
          have h0 : H.smallToll U = 0 := by
            unfold smallToll
            refine sum_eq_zero fun R _ => ?_
            rw [if_neg]
            rintro ⟨hR,hU'⟩
            exact hnot (mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨mem_univ _,hR⟩,hU'⟩)
          rw [h0,mul_zero]

end Reservations.Bands.Schedules

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 4000000

section Joint
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- **Open obligation (the head row with the candidate tolls inside the joint allowance; Lemma
`head:joint`).** `HeadCoreOpen τ` with `c_Q·d⁺_U` taken from the joint allowance at each remaining
child instead of being added as a cost. -/
def HeadJointOpen (hc : IsMetric c) (L : D.Schedules hx) (tab : Retention.Table) (τ : ℝ) :
    Prop :=
  (gamma:ℝ)*(tab.average) -
    ((mu:ℝ)*gamma*(L.exterior) + 2*(gamma:ℝ)*chargeTotal hc D.u (roots c (Fin.last n)) +
      (poleCost:ℝ)*(3/2-tourOpt c+precision) +
      (Ggap:ℝ)*skippedExcess hc x D.u +
      bill hc D.u L.removals (fun U => Child.joint (Grid.excess x U) - (cQ:ℝ)*L.smallToll U +
        (gamma:ℝ)*Child.localTerm (Child.coeff (Grid.excess x U)) (Grid.excess x U))) ≤ τ

/-- **`smallPart` is no longer a separate obligation.** -/
theorem headCore_of_joint (hc : IsMetric c) (L : D.Schedules hx) (tab : Retention.Table)
    {τ : ℝ} (h : HeadJointOpen hc L tab τ) : HeadCoreOpen hc L tab τ := by
  have hs := L.smallPart_le_bill hc
  have hcq : (0:ℝ) ≤ (cQ:ℝ) := by norm_num [cQ]
  have hsplit : bill hc D.u L.removals (fun U => Child.joint (Grid.excess x U) -
        (cQ:ℝ)*L.smallToll U +
        (gamma:ℝ)*Child.localTerm (Child.coeff (Grid.excess x U)) (Grid.excess x U)) =
      bill hc D.u L.removals (fun U => Child.joint (Grid.excess x U) +
        (gamma:ℝ)*Child.localTerm (Child.coeff (Grid.excess x U)) (Grid.excess x U)) -
      (cQ:ℝ)*bill hc D.u L.removals L.smallToll := by
    unfold bill
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun U _ => by ring
  unfold HeadCoreOpen
  unfold HeadJointOpen at h
  rw [hsplit] at h
  have hm := mul_le_mul_of_nonneg_left hs hcq
  linarith only [h,hm]

/-- The head row from the joint form. -/
theorem headRow_of_joint (hc : IsMetric c) (L : D.Schedules hx) (tab : Retention.Table)
    {τ : ℝ} (h : HeadJointOpen hc L tab τ) :
    HeadRowOpen hc tab L L.plainScore (τ + atSites L (memberCharge L)) :=
  headRow_of_core hc L tab (headCore_of_joint hc L tab h)

end Joint

/-- **The numerical premises of Lemma `head:joint`** (Draft lines 3259–3281), with the project's
constants: `ργ ≥ 1.25 c_* e_*`; `R/(2θ) − R/2 ≥ c_*(s₀/2 + 0.04)`;
`0.09ργ ≥ σ₀(0.378μγ + c_* s₀/2)`; `ργ ≥ 1.25 c_* e_* + μγσ₀`; `R ≥ 2μγ`;
`R/(2θ) − ργ/0.04 ≥ (μ + ρ/2)γ + 0.04 c_*`; `R/2 − ργ ≥ γ`; `R − (μ+ρ)γ ≥ γ`; `6ργ ≤ R/2`;
`R/2 − 4ργ ≥ 0.7115γ`; and `ρ ≤ μ/2` (behind `μ(r−1)/2 ≥ ρ(1+r)` for `r > 4`). Here
`e_* = fixed`, `σ₀ = 0.0091` and `s₀ = φ − 1/2`. -/
theorem joint_premises :
    (1.25:ℚ)*Column.cStar*Column.fixed ≤ Column.rho*Column.gamma ∧
    Column.cStar*((Column.phi-1/2)/2 + 0.04) ≤ Column.R/(2*Column.theta) - Column.R/2 ∧
    (0.0091:ℚ)*(0.378*Column.mu*Column.gamma + Column.cStar*(Column.phi-1/2)/2) ≤
      0.09*Column.rho*Column.gamma ∧
    (1.25:ℚ)*Column.cStar*Column.fixed + Column.mu*Column.gamma*0.0091 ≤
      Column.rho*Column.gamma ∧
    2*Column.mu*Column.gamma ≤ Column.R ∧
    (Column.mu + Column.rho/2)*Column.gamma + 0.04*Column.cStar ≤
      Column.R/(2*Column.theta) - Column.rho*Column.gamma/0.04 ∧
    Column.gamma ≤ Column.R/2 - Column.rho*Column.gamma ∧
    Column.gamma ≤ Column.R - (Column.mu+Column.rho)*Column.gamma ∧
    6*Column.rho*Column.gamma ≤ Column.R/2 ∧
    (0.7115:ℚ)*Column.gamma ≤ Column.R/2 - 4*Column.rho*Column.gamma ∧
    Column.rho ≤ Column.mu/2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Column.cStar,Column.cQ,Column.fixed,Column.rho,Column.gamma,Column.J,Column.t,
      Column.p,Column.mu,Column.phi,Column.R,Column.B,Column.v,Column.zeta,Column.f,Column.theta]

/-- `μ(r − 1)/2 ≥ ρ(1 + r)` for `r > 4` (the last case of the lemma). -/
theorem joint_large {r : ℝ} (hr : 4 < r) :
    (Column.rho:ℝ)*(1+r) ≤ (Column.mu:ℝ)*(r-1)/2 := by
  have hrho : (Column.rho:ℝ) = 0.07248769684326 := by norm_num [Column.rho]
  have hmu : (Column.mu:ℝ) = 1.07248769684326 := by norm_num [Column.mu,Column.rho]
  rw [hrho,hmu]
  nlinarith

/-- **Case `b' ≤ θ`.** The candidate toll is paid by the unused `(1/2 − θ)ργF_η(r)` of the second
branch of the maximum in the joint formula: `c_*·d⁺ ≤ (1/2 − θ)ργ·F_η(r)` with
`F_η(r) = min(1, 154 r)` (`Child.distribution`) and `d⁺ = ½ min(s₀, 2.5(1 − b')) min(r, e_*)`. -/
theorem toll_low {r b : ℝ} (hr : 0 ≤ r) (hb : b ≤ 1) :
    (Column.cStar:ℝ)*(min (Exterior.Controls.Region.s0) (2.5*(1-b))*min r (Column.fixed:ℝ)/2) ≤
      (1/2-(Column.theta:ℝ))*(Column.rho:ℝ)*(Column.gamma:ℝ)*Child.distribution r := by
  have hs : Exterior.Controls.Region.s0 = (6115454222321:ℝ)/10000000000000 - 1/2 := by
    norm_num [Exterior.Controls.Region.s0, Exterior.Controls.Region.φ]
  have h1 : min (Exterior.Controls.Region.s0) (2.5*(1-b)) ≤ (6115454222321:ℝ)/10000000000000 - 1/2 :=
    hs ▸ min_le_left _ _
  have h0 : 0 ≤ min (Exterior.Controls.Region.s0) (2.5*(1-b)) :=
    le_min (by rw [hs]; norm_num) (by linarith)
  have hf : (Column.fixed:ℝ) = 0.00909977 := by norm_num [Column.fixed]
  -- min(r, e_*) ≤ e_*·F_η(r)
  have hmin : min r (Column.fixed:ℝ) ≤ (Column.fixed:ℝ)*Child.distribution r := by
    unfold Child.distribution
    rw [hf]
    rcases le_total 1 (154*r) with h|h
    · rw [min_eq_left h]
      have := min_le_right r (0.00909977:ℝ)
      linarith
    · rw [min_eq_right h]
      have := min_le_left r (0.00909977:ℝ)
      nlinarith
  have hm0 : 0 ≤ min r (Column.fixed:ℝ) := le_min hr (by rw [hf]; norm_num)
  have hD : 0 ≤ Child.distribution r := by
    unfold Child.distribution
    exact le_min (by norm_num) (by linarith)
  have hval : (Column.cStar:ℝ)*(((6115454222321:ℝ)/10000000000000 - 1/2)*(Column.fixed:ℝ)/2) ≤
      (1/2-(Column.theta:ℝ))*(Column.rho:ℝ)*(Column.gamma:ℝ) := by
    have h : (Column.cStar:ℚ)*(((6115454222321:ℚ)/10000000000000 - 1/2)*Column.fixed/2) ≤
        (1/2-Column.theta)*Column.rho*Column.gamma := by
      norm_num [Column.cStar,Column.cQ,Column.fixed,Column.rho,Column.gamma,Column.J,Column.t,Column.p,Column.mu,Column.theta]
    have h2 := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h2
    linarith
  have hcs0 : (0:ℝ) ≤ (Column.cStar:ℝ) := by
    have : (0:ℚ) ≤ cStar := by norm_num [Column.cStar,Column.cQ,Column.mu,Column.rho,Column.gamma,Column.J,Column.t,Column.p]
    exact_mod_cast this
  calc (Column.cStar:ℝ)*(min (Exterior.Controls.Region.s0) (2.5*(1-b))*min r (Column.fixed:ℝ)/2)
      ≤ (Column.cStar:ℝ)*(((6115454222321:ℝ)/10000000000000 - 1/2)*((Column.fixed:ℝ)*Child.distribution r)/2) := by
        refine mul_le_mul_of_nonneg_left ?_ hcs0
        have := mul_le_mul h1 hmin hm0 (by norm_num)
        linarith
    _ = ((Column.cStar:ℝ)*(((6115454222321:ℝ)/10000000000000 - 1/2)*(Column.fixed:ℝ)/2))*Child.distribution r := by
        ring
    _ ≤ (1/2-(Column.theta:ℝ))*(Column.rho:ℝ)*(Column.gamma:ℝ)*Child.distribution r :=
        mul_le_mul_of_nonneg_right hval hD

/-- **Case `θ < b' ≤ 1/2`.** With the path cost `R t_v ≤ R r/2`, the second branch's `Rr/(2θ)`
leaves `(R/(2θ) − R/2) r`, which pays `c_*(d⁺ + 0.04(r − 0.02)₊)`. -/
theorem toll_mid {r b : ℝ} (hr : 0 ≤ r) (hb : b ≤ 1) :
    (Column.cStar:ℝ)*(min (Exterior.Controls.Region.s0) (2.5*(1-b))*min r (Column.fixed:ℝ)/2 +
      0.04*max 0 (r-0.02)) ≤ ((Column.R:ℝ)/(2*(Column.theta:ℝ)) - (Column.R:ℝ)/2)*r := by
  have hs : Exterior.Controls.Region.s0 = (6115454222321:ℝ)/10000000000000 - 1/2 := by
    norm_num [Exterior.Controls.Region.s0, Exterior.Controls.Region.φ]
  have h1 : min (Exterior.Controls.Region.s0) (2.5*(1-b)) ≤ (6115454222321:ℝ)/10000000000000 - 1/2 :=
    hs ▸ min_le_left _ _
  have h0 : 0 ≤ min (Exterior.Controls.Region.s0) (2.5*(1-b)) :=
    le_min (by rw [hs]; norm_num) (by linarith)
  have hm : min r (Column.fixed:ℝ) ≤ r := min_le_left _ _
  have hm0 : 0 ≤ min r (Column.fixed:ℝ) := le_min hr (by norm_num [Column.fixed])
  have hx : max 0 (r-0.02) ≤ r := max_le hr (by linarith)
  have hval : (Column.cStar:ℝ)*(((6115454222321:ℝ)/10000000000000 - 1/2)/2 + 0.04) ≤
      (Column.R:ℝ)/(2*(Column.theta:ℝ)) - (Column.R:ℝ)/2 := by
    have h : (Column.cStar:ℚ)*(((6115454222321:ℚ)/10000000000000 - 1/2)/2 + 0.04) ≤ Column.R/(2*Column.theta) - Column.R/2 := by
      norm_num [Column.cStar,Column.cQ,Column.rho,Column.gamma,Column.J,Column.t,Column.p,Column.mu,Column.R,Column.B,Column.v,Column.zeta,Column.f,Column.theta]
    have h2 := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h2
    linarith
  have hcs0 : (0:ℝ) ≤ (Column.cStar:ℝ) := by
    have : (0:ℚ) ≤ cStar := by norm_num [Column.cStar,Column.cQ,Column.mu,Column.rho,Column.gamma,Column.J,Column.t,Column.p]
    exact_mod_cast this
  have hprod : min (Exterior.Controls.Region.s0) (2.5*(1-b))*min r (Column.fixed:ℝ) ≤
      ((6115454222321:ℝ)/10000000000000 - 1/2)*r := mul_le_mul h1 hm hm0 (by norm_num)
  calc (Column.cStar:ℝ)*(min (Exterior.Controls.Region.s0) (2.5*(1-b))*min r (Column.fixed:ℝ)/2 +
        0.04*max 0 (r-0.02))
      ≤ (Column.cStar:ℝ)*((((6115454222321:ℝ)/10000000000000 - 1/2)/2 + 0.04)*r) := by
        refine mul_le_mul_of_nonneg_left ?_ hcs0
        nlinarith
    _ = ((Column.cStar:ℝ)*(((6115454222321:ℝ)/10000000000000 - 1/2)/2 + 0.04))*r := by ring
    _ ≤ ((Column.R:ℝ)/(2*(Column.theta:ℝ)) - (Column.R:ℝ)/2)*r := mul_le_mul_of_nonneg_right hval hr

end Reservations.Assembly
