import Reservations.SpokeAveraged

/-!
# The common-cutoff spoke comparison on the original graph

The completion hypotheses concern actual labels, incidence, counting
and local prices. The selected-cell lower bound and the accompanying
tour are conclusions. Any amount of the ordinary margin used by class
mergers appears explicitly in the price as `released`.
-/

noncomputable section
namespace Reservations.Bands.Schedules.ContactFamily
open TSPGap Finset Classical PriceIntervals RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Incidence Incidence.Plan Incidence.Plan.Interleaved Spokes Spokes.Windows
set_option maxHeartbeats 2500000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : Schedules d hx} {T K₀ : Labels n}
    (W : Realized L T) (F : ContactFamily L T)

/-- Static accounting data for the graph completed from the edited trees Y.
The same plan carries all the ordinary steps and all the spoke levels. -/
structure Completion (Y : ℤ → Piece n → Labels n) (released : ℝ) where
  m : ℕ
  k : ℕ
  plan : Plan n m
  extra : Interleaved plan k
  switches : MultilevelSchedule extra
  B : Networks F
  e : Fin k ≃ F.Index
  added : Edges n
  omitted : Edges n
  agree : F.Matches switches e
  price : ∀ i, switches.Budget x (clipped d) i (F.units e i) (F.widthsAt e i) (B.atTime (e i))
  restore : switches.Restoration
  complete : beforeRepairs extra + omitted = F.edited Y + added
  added_le : cost (clipped d) added ≤ B.forestPrice
  recovered : B.reductions ≤ cost (clipped d) omitted +
      ordinarySavings plan x (clipped d) - ordinarySavings W.plan x (clipped d) + released

variable {W F} {Y : ℤ → Piece n → Labels n} {released : ℝ}

theorem Completion.paid (C : Completion W F Y released) :
    C.B.total ≤ F.improvement W C.plan C.e (C.B.atTime ∘ C.e) C.added C.omitted + released := by
  unfold improvement
  linarith only [C.B.comparison C.e,C.added_le,C.recovered]

variable (W) (J : Finset ℤ) (v b : ℤ → ℝ) (D : ℤ → PriceIntervals.Cell → ℝ)
    (sites : ℤ → Finset (Fin L.m)) (I : ℤ → Fin L.m → ℝ)

/-- One multilevel completion at the given cutoff. The chosen replacement
trees are supplied by the internal-tree theorem. -/
def Available (released : ℝ) (a : PriceIntervals.Cell) : Prop :=
  ∃ F : ContactFamily L T, F.levels = J ∧
    (∀ j ∈ F.levels, F.h j = cutoff a) ∧
    ∀ Y, (∀ j ∈ F.levels, ∀ K ∈ F.pieces j, F.validTree j K (Y j K)) →
      ∃ C : Completion W F Y released,
        (∀ j, (C.B.rows j).sites = sites j) ∧
        (∀ j, ∀ i ∈ (C.B.rows j).sites, (C.B.rows j).weight i = I j i) ∧
        (∀ j : ↥F.levels, (C.B.net j).lost ≤ 1.10*D j a + 0.55*v j)

variable {events : Finset ℝ} (P : Partition events)

theorem across (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K₀) (hT : Greedy L.priorityKey T)
    (hv : ∀ j ∈ J, 0 ≤ v j) (hd : ∀ j ∈ J, ∀ a ∈ P.cells, 0 ≤ D j a)
    (cover : ∀ j ∈ J, (∑ a ∈ P.cells, width a * D j a)/2 ≤ b j)
    (complete : ∀ a ∈ P.cells, Available W J v D sites I released a) :
    ∃ p, TourAt c (3/2 + (Grid.metricData hn hc hx unit hK).D d.u -
          (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u -
          (∑ i, W.gain i) - W.bonus + released - p) ∧
      (∑ j ∈ J, ∑ i ∈ sites j, s7 L (d.s j) (I j) i) ≤
        2.70*p + (∑ j ∈ J, ∑ i ∈ sites j, Grid.spendable W i) +
        ∑ j ∈ J, budget (d.s j) (v j) (b j) := by
  let A := ∑ j ∈ J, ∑ i ∈ sites j, Spokes.rate L (d.s j) (I j) i
  let Z := ∑ j ∈ J, ∑ i ∈ sites j, Spokes.fixed L (d.s j) i
  let C := ∑ j ∈ J, ∑ i ∈ sites j, Grid.spendable W i
  let price := 3/2 + (Grid.metricData hn hc hx unit hK).D d.u -
          (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u -
          (∑ i, W.gain i) - W.bonus
  have one (a : PriceIntervals.Cell) (ha : a ∈ P.cells) :
      ∃ p, TourAt c (price + released - p) ∧
        A*cutoff a + Z ≤ 2.70*p + C + ∑ j ∈ J, penalty (d.s j) (v j) (D j) a := by
    obtain ⟨F,levels,time,build⟩ := complete a ha
    obtain ⟨Y,hY,t⟩ := F.tour W hn hc unit hK hT
    obtain ⟨R,same,weight,loss⟩ := build Y hY
    have tr := t R.switches R.e (R.B.atTime ∘ R.e) R.added R.omitted R.agree
      R.price R.restore R.complete
    refine ⟨R.B.total,tr.mono ?_,R.B.all_rows W hc hT P ha J v D sites I levels time same weight loss⟩
    unfold price
    linarith only [R.paid]
  choose! G tours claims using one
  obtain ⟨a,ha,hp⟩ := choose_layers P J d.s v b D G
    (fun j _ => (d.positive _).le) hv hd cover A Z C claims
  refine ⟨G a,tours a ha,?_⟩
  simp_rw [s7_total]
  rw [sum_add_distrib,← sum_mul]
  exact hp

end Reservations.Bands.Schedules.ContactFamily
