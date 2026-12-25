import RecursiveTSP.Removals

/-!
# Exact accounting after priority removals

All children of a merger are accounted for once. A pair is charged the cut
of its union, while a discarded high-excess cell pays for its own cut.
-/
noncomputable section

namespace RecursiveTSP.Price.Grid.Region
open TSPGap Finset Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}

namespace Step
variable {s : Step n}

theorem ends_sub (h : s.Available R) : s.ends ⊆ s.live := by
  simpa only [ends,insert_subset_iff,singleton_subset_iff] using And.intro h.left h.right

theorem disjoint_ends (s : Step n) : Disjoint s.ends s.rest := by
  intro t ht ht' U hU
  have h1 := ht hU
  have h2 := ht' hU
  simp only [ends,rest,mem_insert,mem_singleton,mem_erase] at h1 h2
  tauto

theorem disjoint_uv (h : s.Available R) : Disjoint s.U s.V :=
  R.children_disjoint (h.sub h.left) (h.sub h.right) h.adj.ne

theorem cut_eq (h : s.Available R) :
    cutSum x (s.U ∪ s.V) = 4 + s.e x - 2 * s.z x := by
  unfold e z
  rw [sum_betweenEdges x (disjoint_uv h)]
  linarith only [cutSum_add_cutSum_of_disjoint x (disjoint_uv h)]

end Step

namespace Schedule

variable (q : Schedule R R.children)

def survive := q.final.filter (fun U => cutSum x U - 2 ≤ 58)

def discarded := q.final.filter (fun U => ¬ cutSum x U - 2 ≤ 58)

def E₀ := ∑ U ∈ q.survive.filter (fun U => cutSum x U - 2 ≤ 0.2), (cutSum x U - 2)

def E₁ := ∑ U ∈ q.survive.filter (fun U => ¬ cutSum x U - 2 ≤ 0.2), (cutSum x U - 2)

def discard := ∑ U ∈ q.discarded, (cutSum x U - 2)

def removed := (∑ s ∈ q.steps, cutSum x (s.U ∪ s.V)) + ∑ U ∈ q.discarded, cutSum x U

def loss (U : Shore n) := cutSum x U - ∑ V ∈ q.survive.filter (R.graph.Adj U), pairSum x U V

theorem survive_sub : q.survive ⊆ R.children := (filter_subset _ _).trans q.final_sub

theorem discarded_sub : q.discarded ⊆ R.children := (filter_subset _ _).trans q.final_sub

theorem discard_nn (hx : x ∈ subtourLP n) : 0 ≤ q.discard :=
  sum_nonneg fun _ h => R.child_excess hx (q.discarded_sub h)

theorem disjoint : (q.steps : Set (Step n)).PairwiseDisjoint Step.ends := by
  intro s hs t ht hne
  rcases q.order _ hs _ ht hne with he | he
  · exact s.disjoint_ends.mono_right ((Step.ends_sub (q.selected t ht).toAvailable).trans he)
  · exact (t.disjoint_ends.mono_right ((Step.ends_sub (q.selected s hs).toAvailable).trans he)).symm

theorem final_disjoint : Disjoint q.final (q.steps.biUnion Step.ends) := by
  refine disjoint_left.mpr (fun U hu hv => ?_)
  obtain ⟨s,hs,he⟩ := mem_biUnion.mp hv
  exact disjoint_left.mp s.disjoint_ends he (q.after s hs hu)

theorem children_split : R.children = q.final ∪ (q.steps.biUnion Step.ends) := by
  ext U
  rw [mem_union,mem_biUnion]
  refine ⟨q.cover U, ?_⟩
  rintro (h | ⟨s,hs,h⟩)
  · exact q.final_sub h
  · exact q.initial s hs (Step.ends_sub (q.selected s hs).toAvailable h)

theorem decompose (f : Shore n → ℝ) :
    (∑ U ∈ R.children, f U) = (∑ U ∈ q.survive, f U) + (∑ U ∈ q.discarded, f U) +
      ∑ s ∈ q.steps, (f s.U + f s.V) := by
  conv_lhs => rw [q.children_split]
  rw [sum_union q.final_disjoint, sum_biUnion q.disjoint, survive, discarded,
    sum_filter_add_sum_filter_not]
  congr 1
  exact sum_congr rfl fun s hs => sum_pair (q.selected s hs).adj.ne

theorem E_eq : q.E₀ + q.E₁ = ∑ U ∈ q.survive, (cutSum x U - 2) := by
  rw [E₀,E₁,sum_filter_add_sum_filter_not]

theorem local_excess (hx : x ∈ subtourLP n) :
    q.E₀ + q.E₁ + (∑ s : q.steps, (q.removal hx s).e) + q.discard = R.lowerExcess := by
  have he : (∑ s : q.steps, (q.removal hx s).e) = ∑ s ∈ q.steps, s.e x :=
    (sum_subtype q.steps (fun _ => Iff.rfl) (fun s => s.e x)).symm
  rw [he, q.E_eq, add_right_comm, lowerExcess, q.decompose]
  rfl

theorem removed_bound (hx : x ∈ subtourLP n) :
    q.removed ≤ (∑ s : q.steps, (4 + (q.removal hx s).e - 2 * (q.removal hx s).z)) +
      1.035*q.discard := by
  unfold removed discard
  rw [mul_sum]
  apply add_le_add
  · refine le_of_eq ?_
    have he : (∑ s ∈ q.steps, (4 + s.e x - 2 * s.z x)) = (∑ s : q.steps, (4 + (q.removal hx s).e - 2 * (q.removal hx s).z)) :=
      sum_subtype q.steps (fun _ => Iff.rfl) (fun s => 4 + s.e x - 2 * s.z x)
    exact (sum_congr rfl fun s hs => Step.cut_eq (q.selected s hs).toAvailable).trans he
  · exact sum_le_sum fun U hU => by linarith only [not_le.mp (mem_filter.mp hU).2]

end Schedule
end RecursiveTSP.Price.Grid.Region
