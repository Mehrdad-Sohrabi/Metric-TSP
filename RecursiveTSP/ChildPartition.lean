import RecursiveTSP.Residual

/-!
# Charging missing incidences to actual removal endpoints

Removed pairs are disjoint, and no removed endpoint was discarded
individually. Charging full incidence at each fast or high-excess
endpoint therefore pays exactly once for the indicated set of children.
-/

noncomputable section
namespace RecursiveTSP.Price.Grid.Region.Schedule
open TSPGap Finset Classical
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x}
  {R : Region d} (q : Schedule R R.children)

def bad : Finset (Shore n) :=
  q.discarded ∪ (q.steps.biUnion fun s => s.ends.filter fun U =>
    0.2 ≤ s.rate x ∨ 58 < cutSum x U - 2)

def missed := ∑ U ∈ q.bad, cutSum x U

theorem bad_subset : q.bad ⊆ R.children := by
  intro U hu
  rcases mem_union.mp hu with hd | hr
  · exact q.discarded_sub hd
  obtain ⟨s,hs,he⟩ := mem_biUnion.mp hr
  exact q.initial s hs (Step.ends_sub (q.selected s hs).toAvailable (mem_filter.mp he).1)

theorem bad_disjoint : Disjoint q.survive q.bad := by
  refine disjoint_left.mpr fun U hu hb => ?_
  rcases mem_union.mp hb with hd | hr
  · exact (mem_filter.mp hd).2 (mem_filter.mp hu).2
  obtain ⟨s,hs,he⟩ := mem_biUnion.mp hr
  exact disjoint_left.mp q.final_disjoint (mem_filter.mp hu).1
    (mem_biUnion.mpr ⟨s,hs,(mem_filter.mp he).1⟩)

def endpointCost (x : Sym2 (Fin n) → ℝ) (s : Step n) (A : Shore n) : ℝ :=
  if 0.2 ≤ s.rate x ∨ 58 < cutSum x A - 2 then cutSum x A else 0

theorem missed_eq :
    q.missed = (∑ A ∈ q.discarded, cutSum x A) +
      ∑ s ∈ q.steps, (endpointCost x s s.U + endpointCost x s s.V) := by
  let F := fun s : Step n => s.ends.filter (fun U => 0.2 ≤ s.rate x ∨ 58 < cutSum x U - 2)
  have hF : (q.steps : Set (Step n)).PairwiseDisjoint F := fun _ hs _ ht hne =>
    (q.disjoint hs ht hne).mono (filter_subset _ _) (filter_subset _ _)
  have hsub : q.steps.biUnion F ⊆ q.steps.biUnion Step.ends := by
    intro U hu
    obtain ⟨s,hs,he⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨s,hs,(mem_filter.mp he).1⟩
  have hdis : Disjoint q.discarded (q.steps.biUnion F) :=
    q.final_disjoint.mono (filter_subset _ _) hsub
  rw [missed,bad,sum_union hdis,sum_biUnion hF]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  unfold F Step.ends
  rw [sum_filter,sum_pair (q.selected s hs).adj.ne]
  rfl

private theorem endpoint_le (s : Step n) {A : Shore n} (ha : 0 ≤ cutSum x A - 2) :
    phi (cutSum x A - 2) + endpointCost x s A ≤ 2.07 * (cutSum x A - 2) +
      4 * (if 0.2 ≤ s.rate x then (1:ℝ) else 0) := by
  unfold endpointCost
  by_cases hq : 0.2 ≤ s.rate x
  · rw [ite_eq_left (Or.inl hq),ite_eq_left hq]
    linarith only [ha,phi_incidence ha]
  rw [ite_eq_right hq]
  split
  · rename_i h
    linarith only [(discard_charges (h.resolve_left hq).le).2]
  · linarith only [ha,phi_le ha]

theorem charges (hx : x ∈ subtourLP n) :
    (∑ A ∈ R.children, phi (cutSum x A - 2)) + q.missed ≤
      q.E₀ / 2 + 2 * q.E₁ + 2.07 * ((∑ s : q.steps, (q.removal hx s).e) + q.discard) +
      8 * (∑ s : q.steps, if 0.2 ≤ (q.removal hx s).rate then (1:ℝ) else 0) := by
  have hl : (∑ A ∈ q.survive, phi (cutSum x A - 2)) ≤ q.E₀ / 2 + 2 * q.E₁ := by
    unfold E₀ E₁
    rw [sum_filter,sum_filter,sum_div,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun A ha => ?_
    by_cases h : cutSum x A - 2 ≤ 0.2
    · rw [ite_eq_left h,ite_eq_right (not_not.mpr h),phi_small h,mul_zero,add_zero]
    · rw [ite_eq_right h,ite_eq_left h,zero_div,zero_add]
      exact phi_le (R.child_excess hx (q.survive_sub ha))
  have hd : (∑ A ∈ q.discarded, phi (cutSum x A - 2)) + (∑ A ∈ q.discarded, cutSum x A) ≤
      2.07 * q.discard := by
    unfold discard
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun A ha => ?_
    linarith only [(discard_charges (not_le.mp (mem_filter.mp ha).2).le).2]
  have hr : (∑ s ∈ q.steps, (phi (cutSum x s.U - 2) + phi (cutSum x s.V - 2))) +
      (∑ s ∈ q.steps, (endpointCost x s s.U + endpointCost x s s.V)) ≤
      2.07 * (∑ s ∈ q.steps, s.e x) +
      8 * (∑ s ∈ q.steps, if 0.2 ≤ s.rate x then (1:ℝ) else 0) := by
    rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    have ha := q.selected s hs
    unfold Step.e
    linarith only [endpoint_le s (R.child_excess hx (ha.sub ha.left)),
      endpoint_le s (R.child_excess hx (ha.sub ha.right))]
  have he : (∑ s : q.steps, (q.removal hx s).e) = ∑ s ∈ q.steps, s.e x :=
    (sum_subtype q.steps (fun _ => Iff.rfl) (fun s => s.e x)).symm
  have hf : (∑ s : q.steps, if 0.2 ≤ (q.removal hx s).rate then (1:ℝ) else 0) =
      ∑ s ∈ q.steps, if 0.2 ≤ s.rate x then (1:ℝ) else 0 :=
    (sum_subtype q.steps (fun _ => Iff.rfl)
      (fun s => if 0.2 ≤ s.rate x then (1:ℝ) else 0)).symm
  rw [q.decompose,q.missed_eq,he,hf]
  linarith only [hl,hd,hr]

end RecursiveTSP.Price.Grid.Region.Schedule
