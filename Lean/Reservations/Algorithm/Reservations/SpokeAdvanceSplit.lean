import Reservations.PairResidual

/-! Identify the later removal which separates two final children that
were together immediately after the charged step. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Step

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V : Piece n}

theorem later_separation (hs : s ∈ q.steps) (hU : U ∈ q.final) (hV : V ∈ q.final)
    (together : cluster R.graph s.rest U = cluster R.graph s.rest V)
    (apart : cluster R.graph q.final U ≠ cluster R.graph q.final V) :
    ∃ t ∈ q.steps, t.live ⊆ s.rest ∧ 0 < t.increase R ∧
      cluster R.graph t.live U = cluster R.graph t.live V ∧
      cluster R.graph t.rest U ≠ cluster R.graph t.rest V := by
  have sep : ∃ t ∈ q.steps, cluster R.graph t.live U = cluster R.graph t.live V ∧
      cluster R.graph t.rest U ≠ cluster R.graph t.rest V := by
    by_contra! no
    let g := fun B => if cluster R.graph B U = cluster R.graph B V then (1:ℝ) else 0
    have h : 0 ≤ ∑ t ∈ q.steps, (g t.rest - g t.live) := by
      refine sum_nonneg fun t ht => sub_nonneg.mpr ?_
      by_cases eq : cluster R.graph t.live U = cluster R.graph t.live V
      · simp [g,eq,no t ht eq]
      simp only [g,ite_eq_right eq]
      split <;> norm_num
    have all : cluster R.graph R.children U = cluster R.graph R.children V :=
      cluster_eq (mem_cluster.mpr ⟨q.final_sub hV,
        R.graph_connected _ (q.final_sub hU) _ (q.final_sub hV)⟩)
    rw [q.telescope] at h
    norm_num [g,apart,all] at h
  obtain ⟨t,ht,same,diff⟩ := sep
  have later : t.live ⊆ s.rest := by
    refine (q.order s hs t ht (by rintro rfl; exact diff together)).resolve_right ?_
    intro old
    have h : V ∈ cluster R.graph s.rest U := together.symm ▸ cluster_self _ (q.after _ hs hV)
    exact diff (cluster_eq (mem_cluster.mpr ⟨q.after _ ht hV,
      (mem_cluster.mp h).2.mono (Exposure.remaining_mono _ (s.rest_sub.trans old))⟩))
  refine ⟨t,ht,later,?_,same,diff⟩
  by_contra! low
  have hz := Nat.eq_zero_of_le_zero low
  have avail := (q.selected t ht).toAvailable
  have inj : Set.InjOn (previous R t) (clusters R.graph t.rest) := by
    apply card_image_iff.mp
    rw [avail.previous_image,avail.count,hz,add_zero]
  apply diff
  exact inj (mem_image_of_mem _ (q.after _ ht hU)) (mem_image_of_mem _ (q.after _ ht hV))
    (by rw [previous_eq (q.after _ ht hU),previous_eq (q.after _ ht hV),same])

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.later_separation
