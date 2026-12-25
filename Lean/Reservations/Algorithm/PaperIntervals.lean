import Shift.SelectTime

/-!
# Rational representatives for the open intervals in §8

The parameter is z = 154η, so the endpoints of the sweep are 0 and 1.
We keep the midpoints of consecutive endpoints and remove duplicates.
Testing every ordered pair avoids any reliance on a real-number sorting oracle.
-/
namespace Reservations.Paper
open Turing Turing.MultiTapeTM ComputableInPolyTime ShiftMachine
set_option maxHeartbeats 1800000

abbrev Ends := ℚ × ℚ
abbrev endEnc := encPair encRat encRat

def brackets (ys : List ℚ) : List Ends :=
  ys.flatMap fun a => ys.map fun b => (a,b)

def adjacent (ys : List ℚ) (p : Ends) : Bool :=
  decide (0 ≤ p.1) && decide (p.1 < p.2) && decide (p.2 ≤ 1) &&
    (ys.filter fun t => decide (p.1 < t) && decide (t < p.2)).isEmpty

def intervals (ys : List ℚ) : List ℚ :=
  let zs := 0 :: 1 :: ys
  unique (((brackets zs).filter (adjacent zs)).map (fun p => mid p.1 p.2))

section
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem brackets_poly : ComputableInPolyTime brackets vectorEncoding (encList endEnc) := by
  have hi : ComputableInPolyTime (fun p : Ends => p) endEnc endEnc := id'
  have h := mapWith hi (snd vectorEncoding encRat) (fst vectorEncoding encRat)
  exact flatMapWith h id' id'

theorem adjacent_poly :
    ComputableInPolyTime (fun q : List ℚ × Ends => adjacent q.1 q.2)
      (encPair vectorEncoding endEnc) encBool := by
  have hl := fst vectorEncoding endEnc
  have hp := snd vectorEncoding endEnc
  have hb := bool_and' (bool_and' (rat_le' (const 0) hp.fst') (rat_lt' hp.fst' hp.snd'))
    (rat_le' hp.snd' (const 1))
  have he := fst endEnc encRat
  have ht := snd endEnc encRat
  have hf := filterWith (bool_and' (rat_lt' he.fst' ht) (rat_lt' ht he.snd')) hp hl
  exact bool_and' hb ((listIsEmpty' encRat).comp hf)

attribute [local irreducible] adjacent brackets unique

theorem intervals_poly : ComputableInPolyTime intervals vectorEncoding vectorEncoding := by
  have hc := ComputableInPolyTime.cons encRat
  have hm := rat_div' (rat_add' (fst encRat encRat) (snd encRat encRat)) (const 2)
  have hz : ComputableInPolyTime (fun ys : List ℚ => 0::1::ys) vectorEncoding vectorEncoding :=
    hc.comp ((const 0).prod (hc.comp ((const 1).prod id')))
  have hf := filterWith adjacent_poly hz (brackets_poly.comp hz)
  exact unique_poly.comp ((ComputableInPolyTime.map hm).comp hf)
end

open Finset
variable {ys : List ℚ} {a b m : ℚ}

theorem adjacent_iff : adjacent ys (a,b) = true ↔
    0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ t ∈ ys, ¬(a < t ∧ t < b) := by
  have hem (L : List ℚ) : L.isEmpty = true ↔ L = [] := by cases L <;> simp
  simp only [adjacent,Bool.and_eq_true,decide_eq_true_eq,hem,List.filter_eq_nil_iff]
  tauto

theorem intervals_iff : m ∈ intervals ys ↔
    ∃ a ∈ (0::1::ys), ∃ b ∈ (0::1::ys), adjacent (0::1::ys) (a,b) = true ∧ mid a b = m := by
  rw [intervals,(unique_spec _).2,List.mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨hh,ha⟩ := List.mem_filter.mp hp
    obtain ⟨a,haa,h⟩ := List.mem_flatMap.mp hh
    obtain ⟨b,hbb,rfl⟩ := List.mem_map.mp h
    exact ⟨a,haa,b,hbb,ha,rfl⟩
  · rintro ⟨a,ha,b,hb,h,rfl⟩
    exact ⟨(a,b),List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,h⟩,rfl⟩

theorem regular_interval (h : m ∈ intervals ys) :
    (m:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧ m ∉ ys := by
  obtain ⟨a,_,b,_,hab,rfl⟩ := intervals_iff.mp h
  obtain ⟨ha,hh,hb,hno⟩ := adjacent_iff.mp hab
  have lo : a < mid a b := by unfold mid; linarith
  have hi : mid a b < b := by unfold mid; linarith
  exact ⟨⟨Rat.cast_pos.mpr (ha.trans_lt lo),by exact_mod_cast hi.trans_le hb⟩,
    fun ht => hno _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)) ⟨lo,hi⟩⟩

/-- Every point before the rightmost endpoint has the same weak
threshold comparisons as the unique sample in its right-open interval.
The weak convention also handles equality at a breakpoint. -/
theorem represent (ys : List ℚ) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    ∃ m ∈ intervals ys, ∀ t ∈ ys, ((t:ℝ) ≤ z ↔ (t:ℝ) ≤ m) := by
  classical
  let S := (0::1::ys).toFinset
  let L := S.filter (fun t : ℚ => (t:ℝ) ≤ z)
  let H := S.filter (fun t : ℚ => z < (t:ℝ))
  have hl : 0 ∈ L := mem_filter.mpr ⟨by simp [S], by simpa using hz.1⟩
  have hh : 1 ∈ H := mem_filter.mpr ⟨by simp [S], by simpa using hz.2⟩
  let a := L.max' ⟨0,hl⟩
  let b := H.min' ⟨1,hh⟩
  have ha : a ∈ L := max'_mem _ _
  have hb : b ∈ H := min'_mem _ _
  have haa : 0 ≤ a := le_max' _ _ hl
  have hbb : b ≤ 1 := min'_le _ _ hh
  have haz := (mem_filter.mp ha).2
  have hzb := (mem_filter.mp hb).2
  have hab : a < b := by exact_mod_cast haz.trans_lt hzb
  have cut (t : ℚ) (ht : t ∈ 0::1::ys) : ((t:ℝ) ≤ z → t ≤ a) ∧ (z < (t:ℝ) → b ≤ t) :=
    ⟨fun h => le_max' L t (mem_filter.mpr ⟨List.mem_toFinset.mpr ht,h⟩),
     fun h => min'_le H t (mem_filter.mpr ⟨List.mem_toFinset.mpr ht,h⟩)⟩
  refine ⟨mid a b,intervals_iff.mpr ⟨a,List.mem_toFinset.mp (mem_filter.mp ha).1,
    b,List.mem_toFinset.mp (mem_filter.mp hb).1,adjacent_iff.mpr ⟨haa,hab,hbb,?_⟩,rfl⟩,?_⟩
  · intro t ht h
    rcases le_or_gt (t:ℝ) z with h'|h'
    · exact h.1.not_ge ((cut t ht).1 h')
    · exact h.2.not_ge ((cut t ht).2 h')
  · intro t ht
    have hc := cut t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
    have lo : a < mid a b := by unfold mid; linarith
    have hi : mid a b < b := by unfold mid; linarith
    refine ⟨fun h => ?_, fun h => le_of_not_gt fun h' => ?_⟩
    · exact_mod_cast (hc.1 h).trans lo.le
    · exact hi.not_ge ((hc.2 h').trans (by exact_mod_cast h))

end Reservations.Paper
