import RecursiveTSP.Exposure
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The deepest vertex of a rooted search

The farthest-contact argument (Draft lines 4021–4030) chooses an interval neighbour of the
tested member that is farthest from the partner in a spanning tree rooted at the partner, and
uses only one property of that choice: every other neighbour is still reached from the root
without passing through the chosen one. Graph distance gives such a choice directly.

* `shortest_avoids`: a shortest walk to a vertex no deeper than `v` (and different from it)
  does not pass through `v`;
* `exists_deepest`: among finitely many vertices reachable from the root, one of greatest
  distance can be avoided on the way to every other one;
* `reachable_erase`: a walk avoiding `v` in the graph kept on `L` is a walk in the graph kept
  on `L.erase v`;
* `deepest_remaining`: the same choice for the graphs `remaining G L` of `Exposure`.
-/
namespace Reservations.Deepest
open Finset RecursiveTSP.Price.Exposure

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

/-- A shortest walk to a vertex `w ≠ v` with `dist r w ≤ dist r v` does not pass through `v`. -/
theorem shortest_avoids {r v w : V} (p : G.Walk r w) (hp : p.length = G.dist r w)
    (hdeep : G.dist r w ≤ G.dist r v) (hne : w ≠ v) : v ∉ p.support := by
  intro hv
  have hsplit := congrArg SimpleGraph.Walk.length (p.take_spec hv)
  rw [SimpleGraph.Walk.length_append] at hsplit
  have h1 : G.dist r v ≤ (p.takeUntil v hv).length := SimpleGraph.dist_le _
  have h2 : (p.dropUntil v hv).length ≠ 0 := fun h =>
    hne (SimpleGraph.Walk.eq_of_length_eq_zero h).symm
  omega

/-- **The deepest vertex.** Among finitely many vertices reachable from the root, one of
greatest distance is avoided by a walk from the root to every other one. -/
theorem exists_deepest {r : V} (N : Finset V) (hN : N.Nonempty)
    (hr : ∀ u ∈ N, G.Reachable r u) :
    ∃ v ∈ N, ∀ u ∈ N, u ≠ v → ∃ p : G.Walk r u, v ∉ p.support := by
  obtain ⟨v,hv,hmax⟩ := N.exists_max_image (fun u => G.dist r u) hN
  refine ⟨v,hv,fun u hu hne => ?_⟩
  obtain ⟨p,hp⟩ := (hr u hu).exists_walk_length_eq_dist
  exact ⟨p,shortest_avoids p hp (hmax u hu) hne⟩

/-- A walk in the graph kept on `L` that avoids `v` stays in the graph kept on `L.erase v`. -/
theorem reachable_erase {L : Finset V} {v : V} :
    ∀ {a b : V} (p : (remaining G L).Walk a b), v ∉ p.support →
      (remaining G (L.erase v)).Reachable a b
  | _, _, .nil, _ => SimpleGraph.Reachable.refl _
  | _, _, .cons h p, hv => by
    rw [SimpleGraph.Walk.support_cons,List.mem_cons,not_or] at hv
    have hs : v ∉ p.support := hv.2
    have hne : ∀ {c : V}, c ∈ p.support → c ≠ v := fun hc he => hs (he ▸ hc)
    have hadj : (remaining G (L.erase v)).Adj _ _ :=
      ⟨h.1,mem_erase.mpr ⟨Ne.symm hv.1,h.2.1⟩,
        mem_erase.mpr ⟨hne p.start_mem_support,h.2.2⟩⟩
    exact hadj.reachable.trans (reachable_erase p hs)

/-- **The deepest vertex in a kept graph.** If every vertex of a nonempty `N` is reached from
`r` in the graph kept on `L`, some `v ∈ N` can be deleted from `L` without disconnecting any
other vertex of `N` from `r`. -/
theorem deepest_remaining (L : Finset V) {r : V} (N : Finset V) (hN : N.Nonempty)
    (hr : ∀ u ∈ N, (remaining G L).Reachable r u) :
    ∃ v ∈ N, ∀ u ∈ N, u ≠ v → (remaining G (L.erase v)).Reachable r u := by
  obtain ⟨v,hv,h⟩ := exists_deepest (G := remaining G L) N hN hr
  refine ⟨v,hv,fun u hu hne => ?_⟩
  obtain ⟨p,hp⟩ := h u hu hne
  exact reachable_erase p hp

end Reservations.Deepest
