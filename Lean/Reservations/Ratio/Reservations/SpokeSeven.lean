import Reservations.SpokeAverage

/-!
# The finite common-threshold spoke theorem

Each outcome has an actual schedule and tour. The schedule and forest
sizes can vary from one price interval to the next.
-/
noncomputable section
namespace Reservations.Spokes
open TSPGap Finset Classical PriceIntervals RecursiveTSP RecursiveTSP.Price Bands Bands.Schedules
set_option maxHeartbeats 2600000
variable {n : ℕ} {c x w : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {T : Finset (Label n)}

structure Experiment (L : d.Schedules hx) (w : Vec n) (s h : ℝ) where
  k : ℕ
  m : ℕ
  N : Network (Fin L.m × Piece n) (Piece n) k h
  R : Rows L N (scale s)
  S : Grid.SpokePlan x w m k
  removed : ℕ
  represented : ℕ
  count : removed + represented = N.forest.card
  smaller : represented ≤ R.sites.card
  time : S.s = N.time
  timely : N.Timely
  bounded : N.Bounded
  price : ∀ j, S.unit j = scale s
  level : ∀ j, S.h j = h

namespace Experiment
variable {s h : ℝ} (E : Experiment L w s h)

def gain := scale s * E.N.contribution E.R.sites.card E.R.charges

def before := E.N.reference E.S (scale s) E.removed E.represented E.R.charges

theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hd : ∀ e, c e ≤ w e) (hs : 0 ≤ s) :
    TourAt c (E.before + 1/2 - E.gain) :=
  E.N.s5 E.S hn hc hx unit hd
    (show 0 ≤ scale s by unfold scale; exact mul_nonneg (by norm_num [Column.u]) hs)
    E.time E.timely E.bounded E.price E.level E.count E.smaller E.R.charges

end Experiment

variable {events : Finset ℝ} (P : Partition events)

theorem spoke_comparison (Q : Realized L T)
    (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hT : Greedy L.priorityKey T) (hd : ∀ e, c e ≤ w e)
    {s v b : ℝ} (D : Cell → ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hd' : ∀ a ∈ P.cells, 0 ≤ D a)
    (cover : (∑ a ∈ P.cells, width a*D a)/2 ≤ b)
    (sites : Finset (Fin L.m)) (I : Fin L.m → ℝ)
    (E : ∀ a ∈ P.cells, Experiment L w s (cutoff a))
    (same : ∀ a ha, (E a ha).R.sites = sites)
    (weights : ∀ a ha, ∀ i ∈ (E a ha).R.sites, (E a ha).R.weight i = I i)
    (loss : ∀ a ha, (E a ha).N.lost ≤ 1.10*D a + 0.55*v)
    (base : ℝ) (old : ∀ a ha, (E a ha).before ≤ base) :
    ∃ p, TourAt c (base + 1/2 - p) ∧
      (∑ i ∈ sites, s7 L s I i) ≤ 2.70*p + (∑ i ∈ sites, Grid.spendable Q i) + budget s v b := by
  let G (a : Cell) := if ha : a ∈ P.cells then (E a ha).gain else 0
  have hh (a) (ha : a ∈ P.cells) :
      (∑ i ∈ sites, rate L s I i)*cutoff a + (∑ i ∈ sites, fixed L s i) ≤
      2.70*G a + (∑ i ∈ sites, Grid.spendable Q i) + penalty s v D a := by
    have t := cell_bound P ha
    have r := (E a ha).R.funded Q hc hT t.1 t.2
    rw [row_affine _ I (weights a ha),Rows.funds,same a ha] at r
    have nn : 0 ≤ 2.70*scale s*cutoff a/0.734 := by
      have h1 := (show (0:ℝ) ≤ 0.046 by norm_num).trans t.1
      have h2 : 0 ≤ scale s := mul_nonneg (by norm_num [Column.u]) hs
      positivity
    simp only [G,dite_eq_left ha,Experiment.gain,same a ha,penalty,show (1+(Column.u:ℝ))*s = scale s from rfl]
    linear_combination r + mul_le_mul_of_nonneg_left (loss a ha) nn
  obtain ⟨a,ha,claim⟩ := choose_cell P D G hs hv hd' cover _ _ _ hh
  refine ⟨G a,?_,?_⟩
  · simp only [G,dite_eq_left ha]
    exact ((E a ha).tour hn hc unit hd hs).mono
      (sub_le_sub (add_le_add (old a ha) le_rfl) le_rfl)
  rw [s7_total]
  exact claim

end Reservations.Spokes
