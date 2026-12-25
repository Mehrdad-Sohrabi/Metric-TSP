import Reservations.CloudSupportAchieved
import Reservations.CloudSupportTrials
import Reservations.CloudProvider

/-!
# Using the schedule supplied by the machine

The computed schedule, priority tree and reservation plan form a
dependent tuple. Identifying that tuple preserves all details of the
machine record, including its tie choices. No uniqueness of schedules
or of greedy priority trees is required.
-/
noncomputable section
namespace Reservations.Assembly
open TSPGap Finset Bands Bands.Schedules Grid Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {T K : Finset (Label (n+1))}

structure Execution (D : Bands c x) (hx : x ∈ subtourLP (n+1)) where
  schedule : D.Schedules hx
  tree : Finset (Label (n+1))
  realized : Realized schedule tree

theorem Execution.for_provider {S : Execution D hx}
    (full : ∀ R, (S.schedule.localPlan R).Full)
    {check : Execution D hx → Prop}
    (build : ∀ [_p : Provider], ∀ T, ∀ W : Realized (provided D hx) T,
      Execution.mk (provided D hx) T W = S → check (Execution.mk (provided D hx) T W)) :
    check S := by
  have h (Q : D.Schedules hx) (e : Q = S.schedule) :
      ∃ T, ∃ W : Realized Q T, Execution.mk Q T W = S := by
    subst Q
    exact ⟨S.tree,S.realized,rfl⟩
  letI := supplying S.schedule full
  obtain ⟨T,W,eq⟩ := h (provided D hx) (supplied_eq _ full)
  exact eq ▸ build T W eq

theorem FiniteRows.of_provider {scale : ℝ} {hn : 3 ≤ n+1} {hc : IsMetric c}
    {unit : lpCost c x = 1} {ht : IsKruskal (-c) K} {W : Realized L T}
    {offer : ℝ → Prop} (full : ∀ R, (L.localPlan R).Full)
    (positive : ∀ e, ¬ e.IsDiag → 0 < x e)
    (greedy : Greedy L.priorityKey T)
    (small : let g := metricData hn hc hx unit ht
      totalScore W hc (g.H D.u) < (Column.margin:ℝ) + g.D D.u)
    (build : ∀ [_p : Provider], ∀ T', ∀ W' : Realized (provided D hx) T',
      Execution.mk (provided D hx) T' W' = Execution.mk L T W →
      (∀ i, 0 < ((provided D hx).trial i).x) →
      Greedy (provided D hx).priorityKey T' →
      let g := metricData hn hc hx unit ht
      totalScore W' hc (g.H D.u) < (Column.margin:ℝ) + g.D D.u →
      Nonempty (FiniteRows scale hn hc unit ht W' offer)) :
    Nonempty (FiniteRows scale hn hc unit ht W offer) := by
  let S : Execution D hx := ⟨L,T,W⟩
  refine Execution.for_provider (S:=S) (check:=fun e =>
    Nonempty (FiniteRows scale hn hc unit ht e.realized offer)) full ?_
  intro choice T' W' eq
  have h : Greedy (provided D hx).priorityKey T' := by
    change Greedy (Execution.mk (provided D hx) T' W').schedule.priorityKey
      (Execution.mk (provided D hx) T' W').tree
    rw [eq]
    exact greedy
  refine build T' W' eq (Manuscript.positive_trials_offdiag _ positive) h ?_
  let g := metricData hn hc hx unit ht
  change totalScore (Execution.mk (provided D hx) T' W').realized hc (g.H D.u) <
    (Column.margin:ℝ) + g.D D.u
  rw [eq]
  exact small

end Reservations.Assembly
#print axioms Reservations.Assembly.FiniteRows.of_provider
