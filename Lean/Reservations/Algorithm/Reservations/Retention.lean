import Reservations.Realization
import Reservations.Completion

/-!
# Averaging over the retention threshold

Write η = z/154 where z ranges from zero to one. The construction is
needed at rational z outside a finite event set. The tour and the
physical occurrence list may both depend on z.
-/
noncomputable section
namespace Reservations.Retention
open TSPGap RecursiveTSP Column Analysis MeasureTheory Set Filter Topology
set_option maxHeartbeats 1800000

def eta (z : ℝ) := 2*(h0:ℝ)*z

theorem threshold (z : ℝ) : eta z = z/154 := by norm_num [eta,h0]; ring

theorem regular_extend {B : ℝ} {f : ℝ → ℝ} (events : Finset ℝ)
    (cont : ∀ z ∈ Ioo (0:ℝ) 1, z ∉ events → ContinuousAt f z)
    (hr : ∀ z : ℚ, (z:ℝ) ∈ Ioo (0:ℝ) 1 → (z:ℝ) ∉ events → B ≤ f z) :
    (fun _ : ℝ => B) ≤ᵐ[volume.restrict (Icc (0:ℝ) 1)] f := by
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  let bad := insert (0:ℝ) (insert (1:ℝ) (events : Set ℝ))
  have hb : ∀ᵐ z : ℝ, z ∉ bad := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      (show bad.Finite from (events.finite_toSet.insert _).insert _).measure_zero volume
  filter_upwards [hb] with z hz hi
  simp only [bad,mem_insert_iff,Finset.mem_coe,not_or] at hz
  have ho : z ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hi.1 (Ne.symm hz.1),lt_of_le_of_ne hi.2 hz.2.1⟩
  by_contra! h
  have hn : ∀ᶠ u in 𝓝 z, u ∈ Ioo (0:ℝ) 1 ∧ u ∉ events ∧ f u < B := by
    have h₁ := isOpen_Ioo.mem_nhds ho
    have h₂ : (events : Set ℝ)ᶜ ∈ 𝓝 z := events.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2.2
    filter_upwards [h₁,h₂,(cont z ho hz.2.2).eventually (gt_mem_nhds h)] with u a b c
    exact ⟨a,b,c⟩
  obtain ⟨_,ha,q,rfl⟩ := mem_closure_iff_nhds.mp (Rat.denseRange_cast z) _ hn
  exact ha.2.2.not_ge (hr q ha.1 ha.2.1)

theorem mean {B : ℝ} {f : ℝ → ℝ} (events : Finset ℝ)
    (hi : IntervalIntegrable f volume 0 1)
    (cont : ∀ z ∈ Ioo (0:ℝ) 1, z ∉ events → ContinuousAt f z)
    (hr : ∀ z : ℚ, (z:ℝ) ∈ Ioo (0:ℝ) 1 → (z:ℝ) ∉ events → B ≤ f z) :
    B ≤ ∫ z in (0:ℝ)..1, f z := by
  have h := intervalIntegral.integral_mono_ae_restrict zero_le_one
    intervalIntegrable_const hi (regular_extend events cont hr)
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using h

def term (F : ℝ → ℝ) (z : ℝ) :=
  2-(p:ℝ)+2*(p:ℝ)*retention (h0:ℝ) z+(t:ℝ)*F z

theorem retention_pos {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : 0 < 1-(h0:ℝ)*z := by
  have hn : 0 ≤ (h0:ℝ) := by norm_num [h0]
  have hu : (h0:ℝ) < 1 := by norm_num [h0]
  nlinarith [mul_le_mul_of_nonneg_left hz.2 hn]

theorem retention_cont {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : ContinuousAt (retention (h0:ℝ)) z :=
  (continuousAt_const.mul continuousAt_id).div
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (retention_pos hz).ne'

theorem term_mean {F : ℝ → ℝ} (hi : IntervalIntegrable F volume 0 1) :
    IntervalIntegrable (term F) volume 0 1 ∧
    (∫ z in (0:ℝ)..1, term F z) = meanBudget (∫ z in (0:ℝ)..1, F z) := by
  have h : ContinuousOn (retention (h0:ℝ)) (Icc (0:ℝ) 1) :=
    fun _ hz => (retention_cont hz).continuousWithinAt
  have h₁ : IntervalIntegrable (fun _ => 2-(p:ℝ)) volume 0 1 := intervalIntegrable_const
  have h₂ := (h.intervalIntegrable_of_Icc (μ:=volume) zero_le_one).const_mul (2*(p:ℝ))
  have h₃ := hi.const_mul (t:ℝ)
  refine ⟨(h₁.add h₂).add h₃,?_⟩
  unfold term meanBudget
  rw [intervalIntegral.integral_add (h₁.add h₂) h₃,intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,sub_zero,one_smul]

def net (F gap fix : ℝ) (L : ℝ → ℝ) (z : ℝ) :=
   F+(gamma:ℝ)*L z-((b:ℝ)/t)*(gap+fix)

theorem term_eq {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    (F gap fix clear loss restored special A I : ℝ) (L : ℝ → ℝ)
    (hl : L z = clear+loss+restored+special-A-I) :
    term (net F gap fix L) z =
    Completion.offerLimit ((1-eta z/2)⁻¹) gap fix F clear loss restored special A I := by
  have ht : (t:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast positive.2.1)
  have hh := (retention_pos hz).ne'
  have e : eta z/2 = (h0:ℝ)*z := by unfold eta; ring
  unfold term net retention Completion.offerLimit
  rw [hl,e]
  field_simp
  ring

variable {n : ℕ} {c x : Vec n}

theorem price_mean (hn : 3 ≤ n) (hc : IsMetric c)
    {F : ℝ → ℝ} (events : Finset ℝ) (int : IntervalIntegrable F volume 0 1)
    (cont : ∀ z ∈ Ioo (0:ℝ) 1, z ∉ events → ContinuousAt F z)
    (buy : ∀ z : ℚ, (z:ℝ) ∈ Ioo (0:ℝ) 1 → (z:ℝ) ∉ events →
      Nonempty (CoverInput c (term F z))) :
    tourOpt c ≤ meanBudget (∫ z in (0:ℝ)..1, F z) + (debit:ℝ) := by
  obtain ⟨hi,he⟩ := term_mean int
  rw [← he,← sub_le_iff_le_add]
  refine mean events hi ?_ ?_
  · intro z hz hne
    exact (continuousAt_const.add (continuousAt_const.mul
      (retention_cont (Ioo_subset_Icc_self hz)))).add (continuousAt_const.mul (cont z hz hne))
  · intro z hz hne
    obtain ⟨w⟩ := buy z hz hne
    exact sub_le_iff_le_add.mpr (w.cost hn hc)

/-- Threshold-dependent charges for a single price shift. The graph estimates
are still needed at each rational threshold. The pointwise bound uses the
same tour optimum throughout. -/
structure Sweep {n : ℕ} (c : Vec n) {Δ : ℝ} (g : ShiftData Δ) (s : ℚ) where
  weights : Weights
  events : Finset ℝ
  F : ℝ → ℝ
  int : IntervalIntegrable F volume 0 1
  cont : ∀ z ∈ Ioo (0:ℝ) 1, z ∉ events → ContinuousAt F z
  buy : ∀ z : ℚ, (z:ℝ) ∈ Ioo (0:ℝ) 1 → (z:ℝ) ∉ events →
    Nonempty (CoverInput c (term F z))
  before : Collection.Raw weights (3/2-tourOpt c) (g.H s) (g.D s)
    (g.residual s) (∫ z in (0:ℝ)..1, F z)

theorem Sweep.atShift (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) {T : Finset (Label n)} (ht : IsSpanningTree n T)
    {g : ShiftData (1 - ∑ e ∈ T, c e)} {s : ℚ} (a : Sweep c g s)
    (grid : a.weights.sum ≤ 2*g.H s) : Nonempty (AtShift c g s) := by
  have mst := tourOpt_le hc (tour_of_tree hn hc hx ht)
  obtain ⟨v,w,hw,hw'⟩ := attained hn hc hx
  have budget := price_mean hn hc a.events a.int a.cont a.buy
  unfold meanBudget at budget
  refine ⟨⟨3/2-tourOpt c, ⟨v,w,hw,by linarith⟩, by linarith, a.weights, grid,
    _, a.before, ?_⟩⟩
  linarith

/-- One sufficient construction for a normalized rational instance. It is
enough to give the data at regular shifts and rational regular thresholds. -/
theorem shifted (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) {T : Finset (Label n)} (ht : IsKruskal (-c) T)
    (produce : let g := (Grid.metricData hn hc hx unit ht).shifts
               ∀ s : ℚ, (s:ℝ) ∈ Ioo (1:ℝ) (mu:ℝ) → (s:ℝ) ∉ g.events →
                 ∃ (a : Sweep c g s) (r : Fin n), Grid.Allocation hc x r s a.weights) :
    DraftTour c x := by
  let g := (Grid.metricData hn hc hx unit ht).shifts
  obtain ⟨s,hs,ne,ok⟩ := g.choose
  obtain ⟨a,r,ha⟩ := produce s hs ne
  obtain ⟨b⟩ := a.atShift hn hc hx unit ht.1 (ha.budget hn hc hx unit ht)
  apply strict_of_uniform hc hx
  rw [unit,mul_one]
  exact b.finish ok

end Reservations.Retention
