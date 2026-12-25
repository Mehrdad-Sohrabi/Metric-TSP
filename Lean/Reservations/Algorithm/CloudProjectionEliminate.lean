import CloudProjectionPivot
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Successive elimination preserves solvability, including repeated pivots -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Affine
open Finset Selection Selection.System TSPGap Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

variable {M base : Table} {u s : EqRow} {k : Key}

theorem source {s : EqRow} (h : s ∈ M) : s ⊆ allKeys M :=
  fun _ h₁ => List.mem_flatMap.mpr ⟨s,h,h₁⟩

theorem pivot_sub (hg : ∀ r ∈ M, r ⊆ u) : pivotRow M k ⊆ u := by
  by_cases yes : ∃ s ∈ M, k ∈ s
  · obtain ⟨s,h,hk⟩ := yes
    exact hg _ (pivot_good h hk).1
  have off : M.filter (·.contains k) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨m,t⟩ := List.mem_filter.mp ha
    exact yes ⟨a,m,List.contains_iff_mem.mp t⟩
  rw [pivotRow,off]
  exact List.nil_subset _

theorem adjust_sub (h : s ∈ M) :
    adjust u (pivotRow M k) k s ⊆ allKeys M := by
  intro i hi
  unfold adjust at hi
  split at hi
  next m =>
    have hp := pivot_good h (List.contains_iff_mem.mp m)
    rcases (cross_mem.mp hi).2 with a|b
    · exact source h a.1
    exact source hp.1 b.2
  exact source h hi

theorem removed (h : s ∈ M) : k ∉ adjust u (pivotRow M k) k s := by
  unfold adjust
  split
  next m =>
    have hk := List.contains_iff_mem.mp m
    have hp := (pivot_good h hk).2
    simp [cross_mem,hk,hp]
  next no => exact fun e => no (List.contains_iff_mem.mpr e)

theorem valid_sweep (hu : ∀ s ∈ M, s ⊆ u) (hk : k ≠ one) :
    Valid (sweep u M k) ↔ Valid M := by
  constructor
  · rintro ⟨v,fixed,ok⟩
    by_cases yes : ∃ s ∈ M, k ∈ s
    · obtain ⟨s,h,here⟩ := yes
      have hp := pivot_good h here
      let P := pivotRow M k
      let w := Function.update v k (v k + cost v P)
      have good : cost w P = 0 := cost_flip hp.2
      refine ⟨w,(Function.update_of_ne hk.symm _ _).trans fixed,?_⟩
      intro a ha
      have hh : cost w (adjust u P k a) = 0 := by
        exact (cost_change (removed ha) _).trans (ok _ (List.mem_map_of_mem ha))
      unfold adjust at hh
      split at hh
      · rwa [cross_cost (hu a ha) (hu P hp.1),good,add_zero] at hh
      exact hh
    refine ⟨v,fixed,?_⟩
    intro a ha
    have off : ¬ a.contains k = true := fun h => yes ⟨a,ha,List.contains_iff_mem.mp h⟩
    have hh := ok _ (List.mem_map_of_mem (f:=adjust u (pivotRow M k) k) ha)
    simpa only [adjust,ite_eq_right off] using hh
  rintro ⟨v,fixed,ok⟩
  refine ⟨v,fixed,?_⟩
  intro z hz
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
  unfold adjust
  split
  next m =>
    have hp := pivot_good hs (List.contains_iff_mem.mp m)
    rw [cross_cost (hu _ hs) (hu _ hp.1),ok _ hs,ok _ hp.1,zero_add]
  exact ok _ hs

theorem decide_aux (B : Table) (L : EqRow) (M : Table)
    (len : M.length = B.length)
    (hu : ∀ r ∈ M, r ⊆ allKeys B)
    (left : ∀ k ∈ allKeys M, k = one ∨ k ∈ L)
    (off : one ∉ L) :
    ((L.foldl (step B) M).all (fun r => !(r.contains one))) = true ↔ Valid M := by
  induction L generalizing M with
  | nil =>
    rw [List.foldl_nil,List.all_eq_true]
    constructor
    · intro done
      refine ⟨fun _ => 1,rfl,?_⟩
      intro r hr
      have emp : r = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro k hk
        rcases left k (source hr hk) with rfl|no
        · simpa [hk] using done r hr
        exact List.not_mem_nil no
      simp [emp,cost]
    rintro ⟨v,hv,ok⟩ r hr
    rw [Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
    intro h
    have eq : r.toFinset = {one} := by
      ext k
      rw [List.mem_toFinset,mem_singleton]
      exact ⟨fun m => (left k (source hr m)).resolve_right List.not_mem_nil,
        fun e => e.symm ▸ h⟩
    simpa only [cost,eq,sum_singleton,hv,one_ne_zero] using ok r hr
  | cons k L ih =>
    rw [List.mem_cons,not_or] at off
    obtain ⟨hne,off⟩ := off
    rw [List.foldl_cons,step,ite_eq_left len.le,← valid_sweep hu (Ne.symm hne)]
    apply ih
    · simpa [sweep] using len
    · intro r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      intro i hi
      obtain ⟨s,hm,hs⟩ := List.mem_flatMap.mp (adjust_sub ha hi)
      exact hu s hm hs
    · intro i hi
      obtain ⟨s,hm,hs⟩ := List.mem_flatMap.mp hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      rcases left i (adjust_sub ha hs) with h|h
      · exact .inl h
      exact .inr ((List.mem_cons.mp h).resolve_left (fun eq => removed ha (eq ▸ hs)))
    exact off

theorem feasible_spec (M : Table) : feasible M = true ↔ Valid M := by
  apply decide_aux M (free M) M rfl (fun _ => source)
  · intro k hk
    by_cases eq : k = one
    · exact .inl eq
    exact .inr (List.mem_filter.mpr ⟨hk,by simp [eq]⟩)
  simp [free]

end Reservations.Paper.Fair.Search.Affine
#print axioms Reservations.Paper.Fair.Search.Affine.feasible_spec
