import Reservations.RouteFunding

/-! # Separating the labels used for steps and for the final graph -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Route RecursiveTSP.Pricing Paths.Search
variable {e : Label q.final.card} {l : Label q.final.card → Label n} {A : Piece n}
  {ok : Piece n → Prop} {w : Vec n} {G : Edges n}

open Grid
variable {i : Label n} {s t : Step n}

def picked (s : Step n) := betweenEdges s.U s.V ∪ offers s.U s.C

theorem picked_disjoint (a : s.Available R) : Disjoint (betweenEdges s.U s.V) (offers s.U s.C) :=
  disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (a.forbidden_sub h)).2 h'

theorem picked_internal (a : s.Available R) (he : i ∈ picked s) : Internal s.live i := by
  rcases mem_union.mp he with h|h
  · exact ⟨_,a.left,_,a.right,a.adj.ne,h⟩
  exact a.C_internal s.on_left h

theorem picked_cross (a : s.Available R) (he : i ∈ picked s) : i ∈ cutEdges s.U :=
  (mem_union.mp he).elim (fun h => Route.incident (Step.disjoint_uv a) h)
    (fun h => Route.incident a.leftC h)

theorem picked_avoids (a : s.Available R) (he : i ∈ picked s)
    {D : Finset (Piece n)} (sub : D ⊆ s.rest) (hi : Internal D i) : False :=
  hi.quiet (sub.trans (s.rest_sub.trans a.sub)) (a.sub a.left)
    (fun h => disjoint_left.mp s.disjoint_ends s.on_left (sub h)) (picked_cross a he)

theorem picked_once : (↑q.steps : Set (Step n)).PairwiseDisjoint picked := by
  intro s hs t ht ne
  have a := (q.selected _ hs).toAvailable
  have b := (q.selected _ ht).toAvailable
  refine disjoint_left.mpr fun i hi he => ?_
  rcases q.order _ hs _ ht ne with h|h
  · exact picked_avoids a hi h (picked_internal b he)
  exact picked_avoids b he h (picked_internal a hi)

theorem final_internal (he : e ∈ q.F) (hi : i ∈ labels q.U e) : Internal q.final i := by
  induction e using Sym2.ind with
  | _ j k => exact ⟨_,q.U_mem j,_,q.U_mem k,(q.mem_F.mp he).ne,hi⟩

theorem labels_once : (↑q.F : Set _).PairwiseDisjoint (labels q.U) := by
  intro e he f hf h
  refine disjoint_left.mpr fun i hi hj => h ?_
  induction e using Sym2.ind with
  | _ j k =>
    induction f using Sym2.ind with
    | _ r t =>
      change i ∈ betweenEdges (q.U j) (q.U k) at hi
      change i ∈ betweenEdges (q.U r) (q.U t) at hj
      obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp hi).2
      have eq {p q' : Fin q.final.card} {a : Fin n} (ha : a ∈ q.U p)
          (hb : a ∈ q.U q') : p = q' :=
        q.U_inj (by_contra fun ne => disjoint_left.mp
          (R.children_disjoint (q.final_sub (q.U_mem p)) (q.final_sub (q.U_mem q')) ne) ha hb)
      rcases mem_betweenEdges_pair.mp hj with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact Sym2.eq_iff.mpr (.inl ⟨eq hu ha,eq hv hb⟩)
      exact Sym2.eq_iff.mpr (.inr ⟨eq hu hb,eq hv ha⟩)

theorem bundles_away : Disjoint (q.steps.biUnion picked) (q.F.biUnion (labels q.U)) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨s,hs,he⟩ := mem_biUnion.mp hi
  obtain ⟨e,hf,hi⟩ := mem_biUnion.mp hj
  exact picked_avoids (q.selected _ hs).toAvailable he (q.after _ hs) (q.final_internal hf hi)

theorem pooled (hc : IsMetric c) (a : Vec n)
    (ha : ∀ e ∈ edgeFinset n, 0 ≤ a e) :
    (∑ s ∈ q.steps, ∑ i ∈ picked s, a i) + (∑ e ∈ q.F, ∑ i ∈ labels q.U e, a i)
      ≤ ∑ i ∈ owners R, a i := by
  rw [← sum_biUnion q.picked_once,← sum_biUnion q.labels_once,← sum_union q.bundles_away]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => ha i (mem_filter.mp hi).1)
  intro i hi
  apply Schedules.owner hc
  rcases mem_union.mp hi with h|h
  · obtain ⟨s,hs,hi⟩ := mem_biUnion.mp h
    exact (picked_internal (q.selected _ hs).toAvailable hi).weaken (q.initial _ hs)
  obtain ⟨e,he,hi⟩ := mem_biUnion.mp h
  exact (q.final_internal he hi).weaken q.final_sub

end Reservations.Bands.Region.Schedule
