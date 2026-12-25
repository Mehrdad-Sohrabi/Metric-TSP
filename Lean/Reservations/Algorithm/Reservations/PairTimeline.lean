import Reservations.PairMass

/-!
# Mass accounting along a deletion schedule
The directed sum from the pair to future children is bounded by H at
primary sites and by the whole pair cut at secondary sites. Each primary
end has at least b available among earlier contacts and external labels.
-/
noncomputable section
namespace Reservations.Bands.Region
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1250000

variable {n : ℕ} {c x : Vec n} {d : Bands c x}
  {R : Region d} {s t : Step n} {A B : Piece n}

namespace Schedule
variable (q : Schedule R R.children)

theorem live_partition (hs : s ∈ q.steps) (f : Piece n → ℝ) :
    (∑ A ∈ R.children, f A) = (∑ A ∈ s.rest, f A) + (f s.U + f s.V) +
      ∑ t ∈ q.steps, if s.live ⊆ t.rest then (f t.U + f t.V) else 0 := by
  let E := R.children \ s.live
  have h : (∑ A ∈ E, f A) = ∑ t ∈ q.steps,
      if s.live ⊆ t.rest then (f t.U + f t.V) else 0 := by
    have hh := q.decompose (fun A => if A ∈ s.live then 0 else f A)
    have hl : (∑ A ∈ E, f A) = ∑ A ∈ R.children, if A ∈ s.live then 0 else f A := by
      have h' : E = R.children.filter (fun A => A ∉ s.live) := by ext; simp [E]
      rw [h',sum_filter]
      simp only [ite_not]
    rw [hl,hh,sum_eq_zero (s := q.final)
      (fun A h => ite_eq_left (s.rest_sub (q.after s hs h))),zero_add]
    refine sum_congr rfl fun t ht => ?_
    have h₁ := (q.selected t ht).left
    have h₂ := (q.selected t ht).right
    by_cases hh : s.live ⊆ t.rest
    · have h₃ : t.U ∉ s.live := fun hu => (Step.rest_iff.mp (hh hu)).2 (mem_insert_self _ _)
      have h₄ : t.V ∉ s.live := fun hv => (Step.rest_iff.mp (hh hv)).2
        (mem_insert_of_mem (mem_singleton_self _))
      rw [ite_eq_left hh,ite_eq_right h₃,ite_eq_right h₄]
    · have hl : t.live ⊆ s.live := by
        by_cases he : s = t
        · rw [he]
        exact ((q.order s hs t ht he).resolve_right hh).trans s.rest_sub
      rw [ite_eq_right hh,ite_eq_left (hl h₁),ite_eq_left (hl h₂),zero_add]
  have hr : s.live = s.rest ∪ s.ends := by
    ext A
    rw [mem_union,Step.rest_iff]
    exact ⟨fun h => (Classical.em (A ∈ s.ends)).elim Or.inr (fun he => .inl ⟨h,he⟩),
      fun h => h.elim And.left (fun he => Step.ends_sub (q.selected s hs).toAvailable he)⟩
  have hh := sum_sdiff (f := f) (q.initial s hs)
  rw [← h,← hh,add_comm]
  congr 1
  rw [hr,sum_union s.disjoint_ends.symm,Step.ends,sum_pair (q.selected s hs).adj.ne]

theorem rest_partition (hs : s ∈ q.steps) (f : Piece n → ℝ) :
    (∑ A ∈ s.rest, f A) = (∑ A ∈ q.final, f A) +
      ∑ t ∈ q.steps, if t.live ⊆ s.rest then (f t.U + f t.V) else 0 := by
  have hsub := s.rest_sub.trans (q.initial s hs)
  have hm : R.children.filter (fun A => A ∈ s.rest) = s.rest := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr hsub]
  have h := q.decompose (fun A => if A ∈ s.rest then f A else 0)
  conv_lhs at h => rw [← sum_filter,hm]
  rw [h]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun A hA => ite_eq_left (q.after s hs hA)
  · refine sum_congr rfl fun t ht => ?_
    have ht' := q.selected t ht
    by_cases h : t.live ⊆ s.rest
    · rw [ite_eq_left h,ite_eq_left (h ht'.left),ite_eq_left (h ht'.right)]
    have h' : s.rest ⊆ t.rest ∨ s = t := by
      by_cases h'' : s = t
      · exact .inr h''
      exact .inl (s.rest_sub.trans ((q.order s hs t ht h'').resolve_left h))
    have hsub : s.rest ⊆ t.rest := h'.elim id (fun he => by rw [he])
    have hu : t.U ∉ s.rest := fun h => (Step.rest_iff.mp (hsub h)).2 (mem_insert_self _ _)
    have hv : t.V ∉ s.rest := fun h => (Step.rest_iff.mp (hsub h)).2
      (mem_insert_of_mem (mem_singleton_self _))
    rw [ite_eq_right h,ite_eq_right hu,ite_eq_right hv,zero_add]

end Schedule
end Reservations.Bands.Region
