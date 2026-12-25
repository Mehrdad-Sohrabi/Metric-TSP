import Reservations.RegionalConstants
import Reservations.RegionalTariffs

/-!
# Applying the price comparisons to normalized child credits
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Score Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def Admissible (mix : Bool) (e : ℝ) :=
  (mix = true → e = 0.516) ∧ (mix = false → 0.53 ≤ e ∧ e ≤ 0.69)

theorem admissible_rate {mix : Bool} {e : ℝ} (a : Admissible mix e) :
    0.516 ≤ e ∧ e ≤ 0.69 := by
  cases mix
  · have h := a.2 rfl
    exact ⟨by linarith,h.2⟩
  · rw [a.1 rfl]
    norm_num

theorem bar_pos {mix : Bool} {e z : ℝ} (a : Admissible mix e) (hz : 0 < z) (hz' : z ≤ 1) :
    0 ≤ limit mix z e := by
  have h := mul_le_mul (admissible_rate a).2 hz' hz.le (by norm_num)
  have gg : 0 ≤ γ mix z := by unfold γ; split_ifs <;> norm_num
  unfold limit Score.psi
  linarith only [h,mul_nonneg gg hz.le]

theorem plan_valid {mix : Bool} {e z π ζ : ℝ} (a : Admissible mix e)
    (hz : 0 < z) (hz' : z ≤ 0.934) (ch : Chances z Λ π ζ) :
    (menu mix z e).valid z Λ ρ π ζ := by
  obtain ⟨hl,hl',hr,hr',_⟩ := parameter_bounds
  have h0 : 0 ≤ ρ := by linarith only [hr]
  cases mix
  · exact valid_plain hz hz' (a.2 rfl).1 (a.2 rfl).2 hl hl' h0 hr' ch
  · exact valid_mixed hz hz' hl hl' h0 hr' ch

def Payoff (mix : Bool) (e z x Y : ℝ) :=
  ∃ j ∈ Icc (1:ℕ) 8, potential mix z e x j ≤ 3/4*Y

theorem low_payoff {mix : Bool} {e z x π ζ Δ : ℝ} (a : Admissible mix e)
    (hz : 0 < z) (hz' : z ≤ 0.934) (ch : Chances z Λ π ζ)
    {E A : Type} [Fintype E] [Fintype A] (q : Law A) (d : Draw E ρ)
    (k : A → ℕ) (hk : Trials.IndependentSum q k)
    (hm : q.avg (fun t => (k t:ℝ)) = 1-z+x) (I : A → ℕ) (σ : A → ℝ)
    (hs : ∀ t, q.mass t ≠ 0 → 0 ≤ σ t)
    (hs' : ∀ t, q.mass t ≠ 0 → I t = 1 → σ t ≤ ρ)
    (hi : ∀ t, q.mass t ≠ 0 → I t = 1 → k t = 0)
    (hd : d.expense ≤ Λ*q.avg σ) (hΔ : 0 ≤ Δ) (hα : α z ≤ d.mass+Δ) :
    let r := menu mix z e
    let D := fun t => score7 d (1-z) (σ t) (r.H z π) (r.H z ζ) (I t) (k t)
    Payoff mix e z x (benchmark q (1-z) ρ δ (limit mix z e) (Score.psi z e) Δ k D) := by
  intro r D
  have h : Priced z Λ ρ r.β r.γ r.t r.w π ζ r.u r.v r.c := plan_valid a hz hz' ch
  have hv : r.β = e ∧ r.γ = γ mix z ∧ lower mix z e = r.u ∧ fallback mix z e = r.v :=
    fields mix z e a.1
  obtain ⟨hl,hl',hr,hr',hδ,hδ',_⟩ := parameter_bounds
  have l0 : 0 ≤ Λ := by linarith only [hl]
  have h0 : 0 ≤ ρ := by linarith only [hr]
  have hw : 0 ≤ 1-z := by linarith only [hz']
  have hw' : 1-z ≤ 1 := by linarith only [hz]
  have he : ρ/1000000 ≤ 1-z := by linarith only [hr',hz']
  have hla : Λ ≤ α z := le_min (by linarith only [hl'])
    (le_mul_of_one_le_right l0 (by linarith only [hz']))
  have hp (t) (ht : q.mass t ≠ 0) :
      7*z7 (1-z) ρ (α z) r.u r.v (k t)+r.u*(Λ*σ t-d.expense) ≤
        D t+Δ*(1-z+ρ)*Score.psi z e := by
    have hgap : r.c ≤ 0 ∨ (ρ ≤ 1-z ∧ r.c*(1-z) ≤ α z*((1-z)-ρ)) := by
      unfold α
      rw [show 2-z = 1+(1-z) by ring]
      exact h.gap
    rw [← hv.1]
    exact recovery d (I t) (k t) hw hw' h0 he (hs t ht) (hs' t ht) (hi t ht)
      h.nonneg h.tails (min_le_left _ _) hl' hla hΔ hα h.cap hgap
  obtain ⟨j,hj,h⟩ := earned_secant d q k hk σ D hw hw' hr (l0.trans hla)
    h.nonneg h.tails.ratio.1 hδ hδ' (bar_pos a hz (by linarith)) hd hp
  rw [hm] at h
  refine ⟨j,hj,?_⟩
  rw [potential,ite_eq_left hz',profile,hv.2.2.1,hv.2.2.2]
  exact h

open Trees TSPGap

theorem high_payoff {n : ℕ} {c x : Vec (n+1)} (d : Candidate c x)
    (ν : TreeDist n (internal x)) (hx : x ∈ subtourLP (n+1)) (hν : IsMaxEntropyLimit ν)
    (hp : 0 < ν.probEvent (InducesTreeOn d.P)) (he : excess x d.P < 2)
    (Z : Finset (Edge n)) (hz : Z ⊆ Exchange.inner d.P d.U) (t : Edge n → ℝ)
    {mix : Bool} {e π ζ : ℝ} (a : Admissible mix e)
    (hb : 0.934 < d.b) (ch : Chances d.b Λ π ζ)
    (D : Sample n → ℝ) :
    let r := menu mix d.b e
    let w := 1-d.b
    let q := onRegion ν d.P hp
    let K := fun T : Sample n => Exchange.deficit T.val (d.P \ d.U)
    (∀ T, q.mass T ≠ 0 → w*unique (Exchange.inner d.P d.U) T*r.H d.b ζ +
        highGain d ν Z t w Λ T*r.H d.b π ≤ D T) →
    Payoff mix e d.b (increase d ν)
      (benchmark q w ρ δ (limit mix d.b e) (Score.psi d.b e) (Λ*missing d ν Z) K D) := by
  intro r w q K hD
  have h₁ : r.β = e ∧ r.γ = γ mix d.b ∧ lower mix d.b e = r.u ∧ fallback mix d.b e = r.v :=
    fields mix d.b e a.1
  have h₂ : Last d.b e (γ mix d.b) r.w ∧ r.t = 0.125 ∧
      strongFallback mix d.b e = strongV d.b e r.w :=
    strong_fields mix d.b e hb.le a.1 a.2
  obtain ⟨hl,hl',hr,_,hδ,hδ',_⟩ := parameter_bounds
  have hl0 : 0 ≤ Λ := by linarith only [hl]
  have b0 : 0 < d.b := by linarith only [hb]
  have b1 : d.b ≤ 1 := d.exterior
  have w0 : 0 ≤ w := sub_nonneg.mpr b1
  have h := price_strong h₂.1 hb.le b1 hr hl hl' ch
  have g : lower mix d.b e = Score.initial d.b Λ e 0.125 r.w := by
    rw [h₁.2.2.1]
    unfold r menu
    cases mix
    · simp only [Bool.false_eq_true,ite_false,plainPlan]
      split_ifs <;> first | rfl | exfalso; linarith
    · rw [a.1 rfl]
      simp only [ite_true,mixedPlan]
      split_ifs <;> first | rfl | exfalso; linarith
  have hpi : lower mix d.b e ≤ r.H d.b π := by
    rw [g,Tariff.H,h₁.1,h₁.2.1,h₂.2.1]
    exact h.lower
  have hzeta : strongFallback mix d.b e ≤ r.H d.b ζ := by
    rw [h₂.2.2,Tariff.H,h₁.1,h₁.2.1,h₂.2.1]
    exact h.strong
  have pos (f : Edge n) : 0 ≤ edgeMean ν f := by
    rw [edgeMean,probEvent_filter]
    exact sum_nonneg fun T _ => ν.prob_nonneg T
  have u0 : 0 ≤ lower mix d.b e := g.symm ▸ h.u0
  have v0 : 0 ≤ strongFallback mix d.b e := h₂.2.2.symm ▸ h.v0
  have allowance : 1.6*w*lower mix d.b e ≤ (w+ρ)*Score.psi d.b e := by rw [g]; exact h.allowance
  have high := high_benchmark d ν hx hν hp he Z hz t ρ Λ _ _ δ _ (Score.psi d.b e)
    hl0 u0 v0 hδ hδ' (bar_pos a b0 b1) D allowance
  have hpaid : Score.highBound w (repairs ν d.P d.U) (increase d ν) Λ
      (lower mix d.b e) (strongFallback mix d.b e) δ (limit mix d.b e) ≤
      benchmark q w ρ δ (limit mix d.b e) (Score.psi d.b e) (Λ*missing d ν Z) K D := by
    apply high
    intro T hT
    have n : 0 ≤ unique (Exchange.inner d.P d.U) T := ite_nonneg zero_le_one le_rfl
    have hw : 0 ≤ highGain d ν Z t w Λ T := by
      apply sum_nonneg
      intro f _
      refine mul_nonneg (mul_nonneg n (ite_nonneg zero_le_one le_rfl)) (sum_nonneg fun k _ => ?_)
      exact mul_nonneg (mul_nonneg hl0 (pos k)) (le_max_left _ _)
    linarith only [hD T hT,mul_le_mul_of_nonneg_left hzeta (mul_nonneg w0 n),
      mul_le_mul_of_nonneg_left hpi hw]
  have hmean : repairs ν d.P d.U = 1-d.b+increase d ν :=
    (repair_mean hx ν hν d.P d.U d.sub d.right he).2.2
  rw [hmean] at hpaid
  refine ⟨1,mem_Icc.mpr ⟨le_rfl,by decide⟩,?_⟩
  rw [potential,ite_eq_right (not_le_of_gt hb)]
  exact mul_le_mul_of_nonneg_left hpaid (by norm_num)

end Reservations.Exterior.Controls.Region
