import RecursiveTSP.Incidence
import RecursiveTSP.ChildPartition
import RecursiveTSP.GridProposals

/-!
# Bounding missing incidence after the actual priority removals

For the full surviving graph a removed pair is charged to the cut of its
union, once. For the capped sum only fast and large-excess endpoints are
charged. This is the distinction between (18) and (21).
-/
noncomputable section
namespace RecursiveTSP.Price.Grid.Region.Schedule
open TSPGap Finset Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  {U V : Shore n} (q : Schedule R R.children)

theorem removed_nn (hx : x ∈ subtourLP n) : 0 ≤ q.removed := by
  have h (S : Shore n) : 0 ≤ cutSum x S := sum_nonneg fun e _ => hx.1 e
  exact add_nonneg (sum_nonneg fun _ _ => h _) (sum_nonneg fun _ _ => h _)

theorem discarded_apart (hu : U ∈ q.survive) (hv : V ∈ q.discarded) : Disjoint U V :=
  R.children_disjoint (q.survive_sub hu) (q.discarded_sub hv)
    (fun h => (mem_filter.mp hv).2 (h ▸ (mem_filter.mp hu).2))

theorem step_apart (hu : U ∈ q.survive) {s : Step n} (hs : s ∈ q.steps)
    (hv : V ∈ s.ends) : Disjoint U V := by
  have hV := q.initial _ hs (Step.ends_sub (q.selected _ hs).toAvailable hv)
  refine R.children_disjoint (q.survive_sub hu) hV (fun h => ?_)
  exact disjoint_left.mp q.final_disjoint (mem_filter.mp hu).1
    (mem_biUnion.mpr ⟨s,hs,h.symm ▸ hv⟩)

theorem cover_all : R.Cover q.survive q.survive (q.steps.disjSum q.discarded)
    (Sum.elim (fun s => s.U ∪ s.V) id) := by
  refine ⟨q.survive_sub, Subset.rfl, ?_, ?_⟩
  · intro j hj U hu
    rcases mem_disjSum.mp hj with ⟨s,hs,rfl⟩ | ⟨V,hv,rfl⟩
    · exact disjoint_union_right.mpr ⟨q.step_apart hu hs (by simp [Step.ends]),
        q.step_apart hu hs (by simp [Step.ends])⟩
    · exact q.discarded_apart hu hv
  · intro U _ V hv _ hnot
    rcases q.cover V hv with hf | ⟨s,hs,he⟩
    · have hd : V ∈ q.discarded :=
        mem_filter.mpr ⟨hf, fun he => hnot (mem_filter.mpr ⟨hf,he⟩)⟩
      exact ⟨.inr V, inr_mem_disjSum.mpr hd, Subset.rfl⟩
    · refine ⟨.inl s, inl_mem_disjSum.mpr hs, ?_⟩
      simp only [Step.ends,mem_insert,mem_singleton] at he
      rcases he with rfl | rfl
      · exact subset_union_left
      · exact subset_union_right

theorem missing (hx : x ∈ subtourLP n) (r : Fin n) :
    max ((∑ U ∈ q.survive, q.loss U) - 2) 0 ≤ R.upperCharge r + 2*R.highMass + q.removed := by
  have h := q.cover_all.missing hx
  rw [sum_disjSum] at h
  have h₁ : cutSum x R.P ≤ 2 + R.upperCharge r := by
    unfold upperCharge cellCharge
    split <;> linarith
  apply max_le
  · change (∑ U ∈ q.survive, q.loss U) ≤ cutSum x R.P + 2*R.highMass + q.removed at h
    linarith only [h,h₁]
  exact add_nonneg (add_nonneg (cellCharge_nonneg hx r R.upper.nonempty)
    (mul_nonneg (by norm_num) (sum_nonneg fun e _ => hx.1 e))) (q.removed_nn hx)

theorem incidences (hx : x ∈ subtourLP n) {Y : Finset (Shore n)}
    (live : Y ⊆ q.survive) (cand : Y ⊆ R.candidates)
    (outside : ∀ U ∈ Y, ∀ V ∈ R.children, R.graph.Adj U V → V ∉ q.survive → V ∈ q.bad) :
    (∑ U ∈ Y, min (q.loss U) 0.013) ≤
      (∑ U ∈ R.candidates, min (pairSum x U R.Pᶜ) 0.013) + 2*R.highMass + q.missed := by
  have h : R.Cover q.survive Y q.bad id := by
    refine ⟨q.survive_sub, live, ?_, ?_⟩
    · intro V hv U hu
      exact R.children_disjoint (q.survive_sub (live hu)) (q.bad_subset hv) (fun h =>
        disjoint_left.mp q.bad_disjoint (live hu) (h.symm ▸ hv))
    · exact fun U hu V hv ha h => ⟨V, outside U hu V hv ha h, Subset.rfl⟩
  refine (h.capped hx).trans ?_
  exact add_le_add_left (add_le_add_left (sum_le_sum_of_subset_of_nonneg cand
    (fun U _ _ => le_min (pairSum_nonneg hx.1 _ _) (by norm_num))) _) _

theorem outer_le_loss (hx : x ∈ subtourLP n) (hu : U ∈ q.survive) :
    pairSum x U R.Pᶜ ≤ q.loss U := by
  have hU := q.survive_sub hu
  have hsub : betweenEdges U R.Pᶜ ∪ R.neighbors q.survive U ⊆ cutEdges U := by
    intro e he
    rcases mem_union.mp he with h | h
    · obtain ⟨_,u,hu,v,hv,rfl⟩ := mem_filter.mp h
      exact mem_cutEdges_pair.mpr (.inl ⟨hu,fun hh =>
        mem_compl.mp hv ((R.mem_children.mp hU).2 hh)⟩)
    · obtain ⟨V,hv,he⟩ := mem_biUnion.mp h
      obtain ⟨_,u,hu,v,hv',rfl⟩ := mem_filter.mp he
      have hd := R.children_disjoint hU (q.survive_sub (mem_filter.mp hv).1) (mem_filter.mp hv).2.ne
      exact mem_cutEdges_pair.mpr (.inl ⟨hu, fun h => disjoint_left.mp hd h hv'⟩)
  have hd : Disjoint (betweenEdges U R.Pᶜ) (R.neighbors q.survive U) := by
    refine disjoint_left.mpr (fun e he hh => ?_)
    obtain ⟨_,u,hu,v,hv,rfl⟩ := mem_filter.mp he
    obtain ⟨V,hV,h⟩ := mem_biUnion.mp hh
    have hV' := (R.mem_children.mp (q.survive_sub (mem_filter.mp hV).1)).2
    rcases mem_betweenEdges_pair.mp h with h | h
    · exact mem_compl.mp hv (hV' h.2)
    · exact mem_compl.mp hv ((R.mem_children.mp hU).2 h.1)
  have hle := sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx.1 e)
  have hsep : Disjoint U R.Pᶜ :=
    disjoint_left.mpr fun _ hu hv => mem_compl.mp hv ((R.mem_children.mp hU).2 hu)
  rw [sum_union hd,sum_betweenEdges x hsep,sum_neighbors hU q.survive_sub] at hle
  exact le_sub_iff_add_le.mpr hle

theorem loss_nn (hx : x ∈ subtourLP n) (hu : U ∈ q.survive) :
    0 ≤ q.loss U :=
  (pairSum_nonneg hx.1 _ _).trans (q.outer_le_loss hx hu)

/-- The conditions remaining after excluding the exposed vertices. -/
def Safe (U : Shore n) : Prop :=
  U ∈ q.survive ∧ R.nonarticulation U ∧ cutSum x U - 2 ≤ 0.2 ∧ q.loss U ≤ 0.8 ∧
    ∀ s ∈ q.steps, s.rate x < 0.2 → ∀ V ∈ s.ends, cutSum x V - 2 ≤ 58 → ¬ R.graph.Adj U V

theorem safe_candidate (hx : x ∈ subtourLP n) (hu : q.Safe U) : U ∈ R.candidates := by
  obtain ⟨hs,hn,he,hm,-⟩ := hu
  exact R.mem_candidates.mpr ⟨q.survive_sub hs,hn,by linarith only [he],
    (q.outer_le_loss hx hs).trans hm⟩

theorem safe_outside (hu : q.Safe U) (hv : V ∈ R.children)
    (ha : R.graph.Adj U V) (hout : V ∉ q.survive) : V ∈ q.bad := by
  rcases q.cover V hv with hf | ⟨s,hs,h⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hf,fun he => hout (mem_filter.mpr ⟨hf,he⟩)⟩)
  · refine mem_union_right _ (mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨h,?_⟩⟩)
    by_contra! hbad
    exact hu.2.2.2.2 s hs hbad.1 V h hbad.2 ha

theorem capped_incidence (hx : x ∈ subtourLP n) {Y : Finset (Shore n)}
    (hs : ∀ U ∈ Y, q.Safe U) :
    (∑ U ∈ Y, min (q.loss U) 0.013) ≤
      (∑ U ∈ R.candidates, min (pairSum x U R.Pᶜ) 0.013) + 2*R.highMass + q.missed :=
  q.incidences hx (fun U h => (hs U h).1) (fun U h => q.safe_candidate hx (hs U h))
    (fun U h _ => q.safe_outside (hs U h))

end RecursiveTSP.Price.Grid.Region.Schedule
