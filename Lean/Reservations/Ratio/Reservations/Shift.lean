import Reservations.Analysis

/-!
# Choosing one rational shift from the three integral estimates

The integral identities for H, D and the residual are interface conditions.
The selection theorem chooses a *single* rational non-event shift, regardless
of any correlation among these functions.
-/
noncomputable section
namespace Reservations
open Column Analysis MeasureTheory Set Filter Topology
set_option maxHeartbeats 1500000

def gridObjective (H D residual : ℝ → ℝ) (s : ℝ) : ℝ :=
  (Q:ℝ)*H s + (P:ℝ)*D s - residual s

def shiftLimit (Δ : ℝ) : ℝ :=
  (Hrho:ℝ)*((Q:ℝ)*Δ + (P:ℝ)*(u:ℝ)^2/2)

def gridIntegral (f : ℝ → ℝ) : ℝ := ∫ s in (1:ℝ)..(mu:ℝ), f s / s

structure ShiftData (Δ : ℝ) where
  H : ℝ → ℝ
  D : ℝ → ℝ
  residual : ℝ → ℝ
  events : Finset ℝ
  hnn : 0 ≤ Δ
  hi : IntervalIntegrable (fun s => H s/s) volume 1 (mu:ℝ)
  di : IntervalIntegrable (fun s => D s/s) volume 1 (mu:ℝ)
  ri : IntervalIntegrable (fun s => residual s/s) volume 1 (mu:ℝ)
  hm : gridIntegral H = Δ
  dm : gridIntegral D = (u:ℝ)-Real.log (1+(u:ℝ))
  rm : 0 ≤ gridIntegral residual
  cont : ∀ s ∈ Ioo (1:ℝ) (mu:ℝ), s ∉ events → ContinuousAt (gridObjective H D residual) s

theorem mu_gt : 1 < (mu:ℝ) := by exact_mod_cast (by decide +kernel : 1 < mu)
theorem P_pos : 0 < (P:ℝ) := by exact_mod_cast (by decide +kernel : 0 < P)
theorem Q_pos : 0 < (Q:ℝ) := by exact_mod_cast (by decide +kernel : 0 < Q)

variable {Δ : ℝ}

theorem ShiftData.score (g : ShiftData Δ) :
    IntervalIntegrable (fun s => gridObjective g.H g.D g.residual s/s) volume 1 (mu:ℝ) ∧
    gridIntegral (gridObjective g.H g.D g.residual) < shiftLimit Δ * Real.log (mu:ℝ) := by
  have hg : (fun s => gridObjective g.H g.D g.residual s/s) =
      (fun s => (Q:ℝ)*(g.H s/s)+(P:ℝ)*(g.D s/s)-g.residual s/s) := by
    funext s
    simp only [gridObjective, sub_div, add_div, mul_div_assoc]
  have h1 := g.hi.const_mul (Q:ℝ)
  have h2 := g.di.const_mul (P:ℝ)
  have h3 := (h1.add h2).sub g.ri
  constructor
  · rw [hg]
    exact h3
  have hh := g.hm
  have hd := g.dm
  have hr := g.rm
  unfold gridIntegral at hh hd hr ⊢
  rw [hg, intervalIntegral.integral_sub (h1.add h2) g.ri, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hh, hd]
  have ln := Real.log_pos mu_gt
  have inv := (div_lt_iff₀ ln).mp hlog
  have nn := g.hnn
  have hp := P_pos
  have hq := Q_pos
  have hl : 0 < (Q:ℝ)*Δ + (P:ℝ)*(u:ℝ)^2/2 := by
    have hu := u_pos
    positivity
  have mul := mul_lt_mul_of_pos_left inv hl
  have cl := mul_lt_mul_of_pos_left clip_at_u hp
  unfold shiftLimit
  linarith

theorem ShiftData.choose (g : ShiftData Δ) :
    ∃ s : ℚ, (s:ℝ) ∈ Ioo (1:ℝ) (mu:ℝ) ∧ (s:ℝ) ∉ g.events ∧
      gridObjective g.H g.D g.residual s < shiftLimit Δ := by
  let f := gridObjective g.H g.D g.residual
  let B := shiftLimit Δ
  have withReal : ∃ s ∈ Ioo (1:ℝ) (mu:ℝ), s ∉ g.events ∧ f s < B := by
    by_contra! h
    have ae : (fun s : ℝ => B*(1/s)) ≤ᵐ[volume.restrict (Icc (1:ℝ) (mu:ℝ))]
        (fun s => f s/s) := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      let bad := insert (1:ℝ) (insert (mu:ℝ) (g.events : Set ℝ))
      have hb : ∀ᵐ s : ℝ, s ∉ bad := by
        rw [ae_iff]
        simpa only [not_not, ofPred_mem_eq] using
          (show bad.Finite from (g.events.finite_toSet.insert _).insert _).measure_zero volume
      filter_upwards [hb] with s hs hI
      simp only [bad, mem_insert_iff, Finset.mem_coe, not_or] at hs
      have hI' : s ∈ Ioo (1:ℝ) (mu:ℝ) :=
        ⟨lt_of_le_of_ne hI.1 (Ne.symm hs.1), lt_of_le_of_ne hI.2 hs.2.1⟩
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (h s hI' hs.2.2) (by linarith [hI.1])
    have c : ContinuousOn (fun s : ℝ => 1/s) (Icc (1:ℝ) (mu:ℝ)) :=
      continuousOn_const.div continuousOn_id fun s hs => ne_of_gt (by change 0 < s; linarith [hs.1])
    have hi := (c.intervalIntegrable_of_Icc (μ := volume) mu_gt.le).const_mul B
    have hi' := intervalIntegral.integral_mono_ae_restrict mu_gt.le hi g.score.1 ae
    have ne : (0:ℝ) ∉ uIcc (1:ℝ) (mu:ℝ) := by
      rw [uIcc_of_le mu_gt.le]
      exact fun hh => one_pos.not_ge hh.1
    rw [intervalIntegral.integral_const_mul, integral_one_div ne, div_one] at hi'
    exact g.score.2.not_ge hi'
  obtain ⟨s,hi,he,hl⟩ := withReal
  have hc : ContinuousAt f s := g.cont s hi he
  have hn : ∀ᶠ x in 𝓝 s, x ∈ Ioo (1:ℝ) (mu:ℝ) ∧ x ∉ g.events ∧ f x < B := by
    have h₁ := isOpen_Ioo.mem_nhds hi
    have h₂ : (g.events : Set ℝ)ᶜ ∈ 𝓝 s := g.events.finite_toSet.isClosed.isOpen_compl.mem_nhds he
    filter_upwards [h₁,h₂,hc.eventually (gt_mem_nhds hl)] with x a b c
    exact ⟨a,b,c⟩
  obtain ⟨_,ha,q,rfl⟩ := mem_closure_iff_nhds.mp (Rat.denseRange_cast s) _ hn
  exact ⟨q,ha⟩

end Reservations
