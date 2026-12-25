import CloudCoverCompressionStep
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A positive pivot always exists for a nonzero dependence whose
sign was normalized. Its ratio keeps every revised mass nonnegative. -/
namespace Reservations.Paper.Fair.Search.Reduce
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400

open scoped Classical
variable (q : Pivot)

theorem criterion (i : ℕ) : wins q i = true ↔
    0 < pos q i ∧ ∀ j < q.1.length, wt q i * pos q j ≤ wt q j * pos q i := by
  simp [wins]

theorem pos_iff (i : ℕ) : 0 < pos q i ↔ 0 < diffAt q.2 i := by
  rw [diffAt,sub_pos,Nat.cast_lt,pos,coef]
  omega

theorem ratio_min (ex : ∃ j < q.1.length, 0 < diffAt q.2 j) :
    ∃ i < q.1.length, wins q i = true := by
  obtain ⟨j,hj,hp⟩ := ex
  let S := (range q.1.length).filter fun i => 0 < pos q i
  have he : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,(pos_iff q j).mpr hp⟩⟩
  obtain ⟨i,hi,low⟩ := exists_min_image S (fun k => (wt q k:ℝ)/pos q k) he
  obtain ⟨hb,hn⟩ := mem_filter.mp hi
  refine ⟨i,mem_range.mp hb,(criterion _ _).mpr ⟨hn,?_⟩⟩
  intro k hk
  by_cases h : 0 < pos q k
  · have e := (div_le_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr h)).mp
      (low k (mem_filter.mpr ⟨mem_range.mpr hk,h⟩))
    exact_mod_cast e
  rw [Nat.eq_zero_of_not_pos h,mul_zero]
  exact Nat.zero_le _

structure Proper : Prop where
  inside : best q < q.1.length
  positive : 0 < diffAt q.2 (best q)
  minimal : ∀ i < q.1.length, wt q (best q) * pos q i ≤ wt q i * pos q (best q)

theorem proper (ex : ∃ j < q.1.length, 0 < diffAt q.2 j) : Proper q := by
  obtain ⟨i,hi,h⟩ := ratio_min q ex
  let L := (List.range q.1.length).filter (wins q)
  have hm : i ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hi,h⟩
  have inL : best q ∈ L := by
    change L.headD 0 ∈ L
    cases he : L with
    | nil => rw [he] at hm; exact (List.not_mem_nil hm).elim
    | cons => simp
  obtain ⟨r,s⟩ := List.mem_filter.mp inL
  obtain ⟨p,t⟩ := (criterion _ _).mp s
  exact ⟨List.mem_range.mp r,(pos_iff _ _).mp p,t⟩

theorem cast_pos (i : ℕ) : (pos q i:ℝ) = max (diffAt q.2 i) 0 := by
  change (( (coef q i).1 - (coef q i).2 : ℕ):ℝ) =
    max (((coef q i).1:ℝ)-((coef q i).2:ℝ)) 0
  by_cases h : (coef q i).2 ≤ (coef q i).1
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  have e := (lt_of_not_ge h).le
  rw [Nat.sub_eq_zero_of_le e,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr e))]

variable {q}
theorem Proper.safe (h : Proper q) (i : ℕ) (hi : i < q.1.length) :
    (wt q (best q):ℝ)*diffAt q.2 i ≤ (wt q i:ℝ)*diffAt q.2 (best q) := by
  have a : (wt q (best q):ℝ)*pos q i ≤ (wt q i:ℝ)*pos q (best q) := by
    exact_mod_cast h.minimal i hi
  rw [cast_pos,cast_pos,max_eq_left h.positive.le] at a
  exact le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)) a

theorem Proper.revised_eq (h : Proper q) (i : ℕ) (hi : i < q.1.length) :
    (revised q (best q) i : ℝ) =
      diffAt q.2 (best q) * (wt q i:ℝ) - (wt q (best q):ℝ) * diffAt q.2 i := by
  have e := h.safe i hi
  let k := best q
  have b : wt q i * (coef q k).2 + wt q k * (coef q i).1 ≤
      wt q i * (coef q k).1 + wt q k * (coef q i).2 := by
    apply @Nat.cast_le ℝ _ _ _ _ |>.mp
    push_cast
    unfold k coef
    unfold diffAt at e
    linarith only [e]
  rw [revised,Nat.cast_sub b]
  push_cast
  unfold coef diffAt
  ring

theorem Proper.shrink (h : Proper q) : (reduce q).length < q.1.length := by
  have zero : revised q (best q) (best q) = 0 := by
    unfold revised
    rw [add_comm]
    exact Nat.sub_self _
  have less : (reduce q).length <
      ((List.range q.1.length).map (replace q (best q))).length := by
    refine List.length_filter_lt_length_iff_exists.mpr
      ⟨_,List.mem_map.mpr ⟨best q,List.mem_range.mpr h.inside,rfl⟩,?_⟩
    simp [replace,zero]
  simpa using less

end Reservations.Paper.Fair.Search.Reduce
#print axioms Reservations.Paper.Fair.Search.Reduce.Proper.revised_eq
#print axioms Reservations.Paper.Fair.Search.Reduce.Proper.shrink
