import Reservations.PairIncidence

/-!
# Increasing missing incidence along the actual deletion sequence
For a final vertex, any live contact with a later removed child carries
only interval mass. A surviving adjacency carries all its label mass.
This convention accounts for the above-interval term exactly once.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {s t : Step n} {A B v a : Piece n} (q : Schedule R R.children)

def visible (v B : Piece n) :=
  if B ∈ q.final ∧ R.graph.Adj v B then pairSum x v B else R.link v B

def time (v : Piece n) (S : Finset (Piece n)) := cutSum x v - ∑ B ∈ S, q.visible v B

def rise (θ : ℝ) (v : Piece n) (s : Step n) :=
  Incidence.increase θ (q.time v s.live) (R.load s v)

theorem visible_zero (h : ¬R.graph.Adj v B) : q.visible v B = 0 := by
  simp [visible,h,R.link_zero h]

theorem visible_le (hx : x ∈ subtourLP n) (hv : v ∈ q.final) (hB : B ∈ R.children) :
    q.visible v B ≤ pairSum x v B := by
  unfold visible
  split
  · exact le_rfl
  · by_cases hh : v = B
    · subst B
      rw [R.diagonal]
      exact pairSum_nonneg hx.1 _ _
    have h := R.link_le hx (q.final_sub hv) hB
    rw [mass,ite_eq_right hh] at h
    exact h

theorem time_initial (hv : v ∈ q.final) :
    q.time v R.children = R.outer v + q.unpriced v := by
  have hv' : (∑ B ∈ R.children, q.visible v B) = (∑ B ∈ R.children, R.link v B) +
      ∑ B ∈ q.final.filter (R.graph.Adj v), R.above v B := by
    have hF : q.final.filter (R.graph.Adj v) =
        R.children.filter (fun B => B ∈ q.final ∧ R.graph.Adj v B) := by
      ext B
      simp only [mem_filter]
      exact ⟨fun h => ⟨q.final_sub h.1,h⟩,And.right⟩
    rw [hF,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun B _ => ?_
    unfold visible
    split
    · rename_i h
      rw [above,mass,ite_eq_right h.2.ne]
      ring
    · rw [add_zero]
  rw [time,R.split (q.final_sub hv),hv',unpriced]
  ring

theorem time_final (v : Piece n) : q.time v q.final = q.loss v := by
  rw [time,loss,sum_filter]
  congr 1
  refine sum_congr rfl fun B hb => ?_
  by_cases h : R.graph.Adj v B
  · rw [visible,ite_eq_left (And.intro hb h),ite_eq_left h]
  · rw [q.visible_zero h,ite_eq_right h]

theorem end_not_final (hs : s ∈ q.steps) (ha : A ∈ s.ends) : A ∉ q.final :=
  fun hh => (Step.rest_iff.mp (q.after s hs hh)).2 ha

theorem at_end (v : Piece n) (hs : s ∈ q.steps) (ha : A ∈ s.ends) :
    q.visible v A = R.link A v := by
  rw [visible,ite_eq_right (fun h => q.end_not_final hs ha h.1),R.link_symm]

theorem time_step (v : Piece n) (hs : s ∈ q.steps) :
    q.time v s.rest = q.time v s.live + R.load s v := by
  have he : s.live = s.rest ∪ s.ends := by
    ext A
    rw [mem_union,Step.rest_iff]
    constructor
    · intro ha
      by_cases h : A ∈ s.ends
      · exact .inr h
      · exact .inl ⟨ha,h⟩
    · exact fun h => h.elim And.left (fun hh => Step.ends_sub (q.selected s hs).toAvailable hh)
  unfold time load
  rw [he,sum_union s.disjoint_ends.symm,Step.ends,sum_pair (q.selected s hs).adj.ne,
    q.at_end v hs (mem_insert_self _ _ : s.U ∈ s.ends),
    q.at_end v hs (mem_insert_of_mem (mem_singleton_self _) : s.V ∈ s.ends)]
  ring

theorem time_decomposition (hs : s ∈ q.steps) (hv : v ∈ q.final) :
    q.time v s.live = R.outer v + q.unpriced v + q.prior s v := by
  have h := q.live_partition hs (q.visible v)
  have h' : (∑ t ∈ q.steps,
      if s.live ⊆ t.rest then q.visible v t.U + q.visible v t.V else 0) = q.prior s v := by
    refine sum_congr rfl fun t ht => ?_
    rw [q.at_end v ht (mem_insert_self _ _ : t.U ∈ t.ends),
      q.at_end v ht (mem_insert_of_mem (mem_singleton_self _) : t.V ∈ t.ends)]
    rfl
  rw [h',q.at_end v hs (mem_insert_self _ _ : s.U ∈ s.ends),
    q.at_end v hs (mem_insert_of_mem (mem_singleton_self _) : s.V ∈ s.ends)] at h
  have h₁ := q.time_step v hs
  have h₂ := q.time_initial hv
  unfold time at h₁ h₂ ⊢
  unfold load at h₁
  linarith only [h,h₁,h₂]

theorem vertex (hx : x ∈ subtourLP n) {θ : ℝ} (hn : 0 ≤ θ) (hl : θ < 1)
    (hv : v ∈ q.final) :
    Incidence.tau θ (q.loss v) ≤ Incidence.tau θ (R.outer v) + q.unpriced v +
      ∑ s ∈ q.steps, q.rise θ v s := by
  have h := q.telescope (fun A => Incidence.tau θ (q.time v A))
  rw [q.time_initial hv,q.time_final] at h
  have hh : (∑ s ∈ q.steps, (Incidence.tau θ (q.time v s.rest) -
      Incidence.tau θ (q.time v s.live))) ≤ ∑ s ∈ q.steps, q.rise θ v s := by
    refine sum_le_sum fun s hs => ?_
    rw [q.time_step v hs]
    exact le_max_right _ _
  linarith only [h,hh,Incidence.tau_slope hn hl (q.bounds_unpriced hx hv).1 (a := R.outer v)]

theorem tau_sum (hx : x ∈ subtourLP n) {θ : ℝ} (hn : 0 ≤ θ) (hl : θ < 1)
    (ordinary other candidates : Finset (Piece n)) (hd : Disjoint ordinary other)
    (hf : ordinary ∪ other ⊆ q.final) (hc : ordinary ∪ other ⊆ candidates)
    (hb : ∀ v ∈ candidates, R.outer v ≤ 1) :
    (∑ v ∈ ordinary, Incidence.tau θ (q.loss v)) +
      (∑ v ∈ other, Incidence.tau θ (q.loss v)) ≤
      (∑ v ∈ candidates, Incidence.tau θ (R.outer v)) + q.finalHigh +
      ∑ s ∈ q.steps, ∑ v ∈ ordinary ∪ other, q.rise θ v s := by
  rw [← sum_union hd]
  have h := sum_le_sum (s := ordinary ∪ other) (fun v hv => q.vertex hx hn hl (hf hv))
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s := ordinary ∪ other) (t := q.steps)] at h
  refine h.trans (add_le_add (add_le_add ?_ ?_) (le_refl _))
  · exact sum_le_sum_of_subset_of_nonneg hc fun v hv _ =>
      le_min (R.outer_nn hx v) (mul_nonneg (Incidence.odds_nonneg hn hl) (sub_nonneg.mpr (hb v hv)))
  · exact sum_le_sum_of_subset_of_nonneg hf fun v hv _ => (q.bounds_unpriced hx hv).1

end Reservations.Bands.Region.Schedule
