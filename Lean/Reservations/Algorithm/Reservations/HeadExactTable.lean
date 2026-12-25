import Reservations.TableFit

/-!
# Integrating a threshold need with jumps at finitely many cuts

On each interval that begins at one of the cuts, the need is antitone.
The lower bound here requires domination only at regular rational
thresholds. This matches the quantifiers in `PaperNeedOpen`.
-/

noncomputable section
namespace Reservations.Retention
open Finset MeasureTheory Filter
open scoped Classical
set_option maxHeartbeats 400000

def FallsBetween (B : Finset ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ z w, 0 ≤ z → z ≤ w → w ≤ 1 →
    (∀ b ∈ B, ¬ (z < b ∧ b ≤ w)) → f w ≤ f z

theorem FallsBetween.integrable {B : Finset ℝ} {f : ℝ → ℝ} (h : FallsBetween B f)
    {lo : ℝ} (hl : ∀ z ∈ Set.Icc (0:ℝ) 1, lo ≤ f z) :
    IntervalIntegrable f volume 0 1 := by
  induction B using Finset.induction_on generalizing f with
  | empty =>
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact fun _ hz _ hw hzw => h _ _ hz.1 hzw hw.2 (by simp)
  | @insert c B _ ih =>
    by_cases hc : c ∈ Set.Icc (0:ℝ) 1
    · let left := fun z => if z < c then f z else lo
      let right := fun z => if z < c then f c else f z
      let mid := fun z : ℝ => if z < c then f c else lo
      have hleft : IntervalIntegrable left volume 0 1 := by
        apply ih
        · intro z w hz hzw hw hf
          by_cases hwc : w < c
          · simp only [left, ite_eq_left hwc,ite_eq_left (hzw.trans_lt hwc)]
            apply h z w hz hzw hw
            intro b hb
            rcases mem_insert.mp hb with rfl|hb
            · exact fun h' => hwc.not_ge h'.2
            · exact hf _ hb
          · simp only [left,ite_eq_right hwc]
            split
            · exact hl z ⟨hz,hzw.trans hw⟩
            · exact le_rfl
        · intro z hz
          unfold left
          split
          · exact hl z hz
          · exact le_rfl
      have hright : IntervalIntegrable right volume 0 1 := by
        apply ih
        · intro z w hz hzw hw hf
          by_cases hwc : w < c
          · simp only [right, ite_eq_left hwc,ite_eq_left (hzw.trans_lt hwc),le_refl]
          · simp only [right,ite_eq_right hwc]
            split
            · rename_i hzc
              apply h c w hc.1 (le_of_not_gt hwc) hw
              intro b hb
              rcases mem_insert.mp hb with rfl|hb
              · exact fun h' => lt_irrefl _ h'.1
              · exact fun h' => hf b hb ⟨hzc.trans h'.1,h'.2⟩
            · rename_i hzc
              apply h z w hz hzw hw
              intro b hb
              rcases mem_insert.mp hb with rfl|hb
              · exact fun h' => hzc h'.1
              · exact hf _ hb
        · intro z hz
          unfold right
          split
          · exact hl c hc
          · exact hl z hz
      have hmid : Antitone mid := by
        intro z w hzw
        by_cases hwc : w < c
        · simp only [mid, ite_eq_left hwc,ite_eq_left (hzw.trans_lt hwc),le_refl]
        · simp only [mid,ite_eq_right hwc]
          split
          · exact hl c hc
          · exact le_rfl
      have heq : f = (fun z => left z + right z - mid z) := by
        funext z
        unfold left right mid
        split_ifs <;> ring
      rw [heq]
      exact (hleft.add hright).sub hmid.intervalIntegrable
    · apply ih _ hl
      intro z w hz hzw hw hf
      apply h z w hz hzw hw
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact fun h' => hc ⟨hz.trans h'.1.le,h'.2.trans hw⟩
      · exact hf _ hb

/-- A rational right neighbour without any intervening point of B. -/
theorem right_gap (B : Finset ℝ) {z : ℝ} (hz : z < 1) :
    ∃ q : ℚ, z < (q:ℝ) ∧ (q:ℝ) < 1 ∧ ∀ b ∈ B, z < b → (q:ℝ) < b := by
  let S := (insert 1 B).filter (fun b => z < b)
  have h1 : 1 ∈ S := mem_filter.mpr ⟨mem_insert_self _ _,hz⟩
  have hn : S.Nonempty := ⟨_,h1⟩
  have hlt := (mem_filter.mp (S.min'_mem hn)).2
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
  exact ⟨q,hq,hq'.trans_le (S.min'_le 1 h1),fun b hb h =>
    hq'.trans_le (S.min'_le b (mem_filter.mpr ⟨mem_insert_of_mem hb,h⟩))⟩

theorem left_gap (B : Finset ℝ) {z : ℝ} (hz : 0 < z) :
    ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < z ∧ ∀ b ∈ B, b < z → b < (q:ℝ) := by
  let S := (insert 0 B).filter (fun b => b < z)
  have h0 : 0 ∈ S := mem_filter.mpr ⟨mem_insert_self _ _,hz⟩
  have hn : S.Nonempty := ⟨_,h0⟩
  have hlt := (mem_filter.mp (S.max'_mem hn)).2
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
  exact ⟨q,(S.le_max' 0 h0).trans_lt hq,hq',fun b hb h =>
    (S.le_max' b (mem_filter.mpr ⟨mem_insert_of_mem hb,h⟩)).trans_lt hq⟩

theorem Table.left_value (t : Table) {z q : ℝ} (hq : q < z)
    (hf : ∀ b ∈ t.cuts, b < z → b < q) : t.value q = t.value z := by
  unfold value
  refine congrArg (t.finalValue + ·) (sum_congr rfl fun b hb => ?_)
  unfold part
  simp only [Set.indicator_apply,Set.mem_Iic]
  rcases lt_or_ge b z with h|h
  · rw [ite_eq_right (hf _ hb h).not_ge,ite_eq_right h.not_ge]
  · rw [ite_eq_left (hq.le.trans h),ite_eq_left h]

/-- No table supported only at regular rationals can evade the integral. -/
theorem FallsBetween.lower {B : Finset ℝ} {f : ℝ → ℝ} (h : FallsBetween B f)
    (hi : IntervalIntegrable f volume 0 1) (tab : Table)
    (reg : ∀ q : ℚ, (q:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (q:ℝ) ∉ tab.cuts → f q ≤ tab.value q) :
    (∫ z in (0:ℝ)..1, f z) ≤ tab.average := by
  rw [← tab.integral]
  apply intervalIntegral.integral_mono_ae_restrict zero_le_one hi tab.integrable
  rw [EventuallyLE,ae_restrict_iff' measurableSet_Icc]
  have hb : ∀ᵐ z : ℝ, z ∉ ((insert 0 B : Finset ℝ) : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp ((insert 0 B : Finset ℝ).finite_toSet.measure_zero volume)
  filter_upwards [hb] with z hz hi'
  have hne : z ≠ 0 := fun e => hz (mem_coe.mpr (mem_insert.mpr (.inl e)))
  obtain ⟨q,hq,hqz,hfree⟩ := left_gap (B ∪ tab.cuts) (lt_of_le_of_ne hi'.1 hne.symm)
  have ht : ∀ b ∈ tab.cuts, b < z → b < (q:ℝ) := fun b h' => hfree b (mem_union_right _ h')
  have hu := reg q ⟨hq,hqz.trans_le hi'.2⟩ (fun h' => lt_irrefl _ (ht _ h' hqz))
  rw [tab.left_value hqz ht] at hu
  refine le_trans (h q z hq.le hqz.le hi'.2 ?_) hu
  intro b h' h''
  have hbz := lt_of_le_of_ne h''.2 (fun e => hz (mem_coe.mpr (mem_insert_of_mem (e ▸ h'))))
  exact (hfree b (mem_union_left _ h') hbz).not_ge h''.1.le

end Reservations.Retention
