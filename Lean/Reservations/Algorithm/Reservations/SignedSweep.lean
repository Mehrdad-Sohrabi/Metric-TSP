import Reservations.SignedPrice

/-!
# Retention averaging with the price-vector estimate

The integration statement uses SignedCoverInput for a pointwise tour.
No signed score comparison certificate is an input to this sweep.
-/
noncomputable section
namespace Reservations.Retention
open TSPGap RecursiveTSP Column Analysis MeasureTheory Set Filter Topology
set_option maxHeartbeats 1700000

variable {n : ℕ} {c x : Vec n}

theorem signed_price_mean (hn : 3 ≤ n) (hc : IsMetric c)
    {F : ℝ → ℝ} (events : Finset ℝ) (int : IntervalIntegrable F volume 0 1)
    (cont : ∀ z ∈ Ioo (0:ℝ) 1, z ∉ events → ContinuousAt F z)
    (buy : ∀ z : ℚ, (z:ℝ) ∈ Ioo (0:ℝ) 1 → (z:ℝ) ∉ events →
      Nonempty (SignedCoverInput c (term F z))) :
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
structure SignedProjectionSweep {n : ℕ} (c : Vec n) {Δ : ℝ} (g : ShiftData Δ) (s : ℚ) where
  weights : Weights
  events : Finset ℝ
  F : ℝ → ℝ
  int : IntervalIntegrable F volume 0 1
  cont : ∀ z ∈ Ioo (0:ℝ) 1, z ∉ events → ContinuousAt F z
  buy : ∀ z : ℚ, (z:ℝ) ∈ Ioo (0:ℝ) 1 → (z:ℝ) ∉ events →
    Nonempty (SignedCoverInput c (term F z))
  before : Collection.Raw weights (3/2-tourOpt c) (g.H s) (g.D s)
    (g.residual s) (∫ z in (0:ℝ)..1, F z)

theorem SignedProjectionSweep.atShift (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) {T : Finset (Label n)} (ht : IsSpanningTree n T)
    {g : ShiftData (1 - ∑ e ∈ T, c e)} {s : ℚ} (a : SignedProjectionSweep c g s)
    (grid : a.weights.sum ≤ 2*g.H s) : Nonempty (AtShift c g s) := by
  have mst := tourOpt_le hc (tour_of_tree hn hc hx ht)
  obtain ⟨v,w,hw,hw'⟩ := attained hn hc hx
  have budget := signed_price_mean hn hc a.events a.int a.cont a.buy
  unfold meanBudget at budget
  refine ⟨⟨3/2-tourOpt c, ⟨v,w,hw,by linarith⟩, by linarith, a.weights, grid,
    _, a.before, ?_⟩⟩
  linarith

/-- One sufficient construction for a normalized rational instance. It is
enough to give the data at regular shifts and rational regular thresholds. -/
theorem signed_shifted (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) {T : Finset (Label n)} (ht : IsKruskal (-c) T)
    (produce : let g := (Grid.metricData hn hc hx unit ht).shifts
               ∀ s : ℚ, (s:ℝ) ∈ Ioo (1:ℝ) (mu:ℝ) → (s:ℝ) ∉ g.events →
                 ∃ (a : SignedProjectionSweep c g s) (r : Fin n), Grid.Allocation hc x r s a.weights) :
    DraftTour c x := by
  let g := (Grid.metricData hn hc hx unit ht).shifts
  obtain ⟨s,hs,ne,ok⟩ := g.choose
  obtain ⟨a,r,ha⟩ := produce s hs ne
  obtain ⟨b⟩ := a.atShift hn hc hx unit ht.1 (ha.budget hn hc hx unit ht)
  apply strict_of_uniform hc hx
  rw [unit,mul_one]
  exact b.finish ok

end Reservations.Retention

#print axioms Reservations.Retention.SignedProjectionSweep.atShift
