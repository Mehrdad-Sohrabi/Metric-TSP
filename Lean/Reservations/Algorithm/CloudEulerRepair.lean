import CloudJointParity
import MetricTSP.Algorithm.EulerCorrect
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Shortcut a list of paid copies, retaining the price of each occurrence. -/
noncomputable section
namespace Reservations.Paper.Cable
open TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1600000
variable {n : ℕ} {G : Edges n} {edges : Rows}

theorem Copies.multiset (repr : Copies G edges) :
    (edges.map fun e => s(e.1,e.2) : Multiset (Sym2 ℕ)) = G.map (Sym2.map Fin.val) := by
  induction repr with
  | nil => rfl
  | cons u v _ ih =>
    rw [List.map_cons,Multiset.map_cons,← ih]
    rfl

theorem paid_shortcut (hn : 3 ≤ n) (c : Fin n → Fin n → ℕ) (hc : MetricTSP.IsMetric c)
    (repr : Copies G edges) (loop : ∀ e ∈ G, ¬e.IsDiag) (conn : (support G).Connected)
    (even : ∀ v, Even (mdeg G v)) :
    MetricTSP.IsTour n (MetricTSP.eulerShortcut n edges) ∧
      (MetricTSP.tourCost c (MetricTSP.eulerShortcut n edges) : ℝ) ≤ cost (MetricTSP.symCost c) G := by
  have h2 : 2 ≤ n := by omega
  have hw := MetricTSP.eulerWalk_spec h2 repr.multiset loop even conn
  have hall : ∀ v : Fin n, v ∈ MetricTSP.eulerWalkFin n edges := by
    generalize MetricTSP.eulerWalkFin n edges = w at hw ⊢
    obtain ⟨u,rest,rfl⟩ := List.exists_cons_of_ne_nil hw.1
    intro v
    by_cases eq : v = u
    · exact List.mem_cons.mpr (.inl eq)
    obtain ⟨q⟩ := conn.preconnected v u
    cases q with
    | nil => exact absurd rfl eq
    | @cons _ z _ hadj _ =>
      have he : s(v,z) ∈ G := ((SimpleGraph.fromEdgeSet_adj (s := {e | e ∈ G})).mp hadj).1
      have hm : s(v,z) ∈ MetricTSP.walkEdges (u :: rest) := by
        rw [← Multiset.mem_coe,hw.2.2]
        exact he
      exact MetricTSP.mem_of_mem_walkEdges hm (Sym2.mem_mk_left v z)
  have bound := MetricTSP.tourCost_shortcut_le_walkCost h2 hc hw.1 hw.2.1 hall
  have valid := MetricTSP.isTour_shortcut hall
  rw [MetricTSP.eulerWalkFin_map_val] at bound valid
  refine ⟨valid,bound.trans_eq ?_⟩
  unfold MetricTSP.walkCost cost
  rw [← hw.2.2]
  rfl

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.paid_shortcut
