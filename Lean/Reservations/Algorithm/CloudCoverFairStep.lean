import CloudCoverFair
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The first greedy pass hits at least half the prescribed forms
without testing any masks other than the two continuations. -/
namespace Reservations.Paper.Fair
set_option maxHeartbeats 1400000
set_option maxRecDepth 7800

theorem partition (k : ℕ) (T : Rows) :
    (eligible k T ++ layer k T).Perm (eligible (k+1) T) := by
  have h := List.filter_append_perm (fun t : Bits => !t.contains k) (eligible (k+1) T)
  simp only [eligible,List.filter_filter,Bool.not_not] at h
  have low : (fun t : Bits => !t.contains k && settled (k+1) t) = settled k := by
    funext t
    apply Bool.eq_iff_iff.mpr
    simp [settled_iff]
    constructor
    · rintro ⟨hn,hl⟩ i hi
      exact Nat.lt_of_le_of_ne (hl i hi) (by rintro rfl;exact hn hi)
    intro ht
    exact ⟨fun h => lt_irrefl _ (ht k h),fun i hi => Nat.le_of_lt (ht i hi)⟩
  have high : (fun t : Bits => t.contains k && settled (k+1) t) =
      (fun t => settled (k+1) t && t.contains k) := by funext t; rw [Bool.and_comm]
  rw [low,high] at h
  exact h

theorem split_hits (x : Bits) (k : ℕ) (T : Rows) :
    hits x (eligible (k+1) T) = hits x (eligible k T) + hits x (layer k T) := by
  have h := ((partition k T).filter (hit x)).length_eq
  rw [List.filter_append,List.length_append] at h
  exact h.symm

theorem unchanged (T : Rows) (x : Bits) (k : ℕ) :
    hits (update T x k) (eligible k T) = hits x (eligible k T) := by
  simp only [update]
  split
  · apply congrArg List.length
    apply List.filter_congr
    intro t ht
    exact hit_ignore x k t (fun h => lt_irrefl _
      ((settled_iff k t).mp (List.mem_filter.mp ht).2 k h))
  rfl

theorem toggle_length (T : Rows) (x : Bits) (k : ℕ) (hx : k ∉ x)
    (hd : ∀ t ∈ T, t.Nodup) :
    hits (k::x) (layer k T) + hits x (layer k T) = (layer k T).length := by
  have eq : (layer k T).filter (hit (k :: x)) =
      (layer k T).filter (fun t => !hit x t) := by
    apply List.filter_congr
    intro t ht
    obtain ⟨h,hh⟩ := List.mem_filter.mp ht
    simp only [Bool.and_eq_true,List.contains_iff_mem] at hh
    exact hit_toggle x k t hx (hd t h) hh.2
  unfold hits
  rw [eq,add_comm,← List.length_append]
  exact (List.filter_append_perm ..).length_eq

theorem half_spec (T : Rows) (hd : ∀ t ∈ T, t.Nodup) (hn : ∀ t ∈ T, t ≠ []) (n : ℕ) :
    settled n (half n T) = true ∧ (eligible n T).length ≤ 2 * hits (half n T) (eligible n T) := by
  induction n with
  | zero =>
    have e : eligible 0 T = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      obtain ⟨h,hh⟩ := List.mem_filter.mp ht
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil t (hn t h)
      exact Nat.not_lt_zero _ ((settled_iff 0 t).mp hh i hi)
    rw [e]
    exact ⟨rfl,Nat.zero_le _⟩
  | succ k ih =>
    have hk := (settled_iff k (half k T)).mp ih.1
    have hn : k ∉ half k T := fun h => lt_irrefl _ (hk _ h)
    have eq : half (k+1) T = update T (half k T) k := by
      simp [half,List.range_succ]
    rw [eq]
    constructor
    · apply (settled_iff ..).mpr
      intro i hi
      simp only [update] at hi
      split at hi
      · rcases List.mem_cons.mp hi with rfl|h
        · exact Nat.lt_succ_self _
        exact Nat.lt_succ_of_lt (hk i h)
      exact Nat.lt_succ_of_lt (hk i hi)
    have L := (partition k T).length_eq
    rw [List.length_append] at L
    rw [← L,split_hits,unchanged]
    have hh := toggle_length T (half k T) k hn hd
    have prev := ih.2
    simp only [update]
    split <;> omega

theorem hit_half {n : ℕ} {T : Rows} (h : Valid n T) :
    T.length ≤ 2 * hits (half n T) T := by
  have eq : eligible n T = T := List.filter_eq_self.mpr fun t ht => (h t ht).2.2
  have he := (half_spec T (fun t ht => (h t ht).2.1) (fun t ht => (h t ht).1) n).2
  rwa [eq] at he

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.hit_half
