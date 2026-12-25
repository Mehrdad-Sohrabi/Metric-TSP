import Shift.Rationals

/-!
# Turning the finite layers of the analytic grid into an executable list

Only costs of off-diagonal edges are enumerated. Equal values are collapsed.
The second endpoint of a layer is the largest strictly smaller cost, or zero
when no strictly smaller cost occurs.
-/

namespace Reservations.ShiftMachine
open MetricTSP Finset Turing Turing.MultiTapeTM

def value (p : MatrixInput) (e : Prim.Pair) : ℚ :=
  (lookup (normalize p) e : ℚ) / multiplier p.2

def levels (p : MatrixInput) :=
  unique ((edgePairs (Prim.cities (normalize p))).map (value p))

def prev (ls : List ℚ) (t : ℚ) :=
  ((ls.filter fun b => decide (b < t)).insertionSort (· ≥ ·)).headD 0

variable {n : ℕ} {c : Prices n}

lemma value_correct (hc : Metric c) (i j : Fin n) :
    value (input c) (i.val,j.val) = c s(i,j) := by
  have hp : (multiplier (table c) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (multiplier_pos _).ne'
  rw [value,normalize_input,Prim.lookup_valid,intMatrix_eq hc]
  exact mul_div_cancel_left₀ _ hp

theorem levels_nodup (p : MatrixInput) : (levels p).Nodup := (unique_spec _).1

theorem levels_eq (hc : Metric c) :
    (levels (input c)).toFinset.image (fun q : ℚ => (q:ℝ)) = Grid.levels (realCost c) := by
  ext t
  rw [Finset.mem_image,Grid.levels,Finset.mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [List.mem_toFinset,levels,(unique_spec _).2,normalize_input,Prim.cities_correct,List.mem_map]
      at hq
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := hq
    obtain ⟨hab,hb⟩ := mem_edgePairs.mp hm
    let i : Fin n := ⟨a,hab.trans hb⟩
    let j : Fin n := ⟨b,hb⟩
    refine ⟨s(i,j),?_,?_⟩
    · exact mem_completeEdges_mk.mpr (fun h => hab.ne (congrArg Fin.val h))
    · exact congrArg (fun q : ℚ => (q:ℝ)) (value_correct hc i j).symm
  · rintro ⟨e,he,rfl⟩
    induction e using Sym2.ind with
    | _ i j =>
      have hne := mem_completeEdges_mk.mp he
      refine ⟨c s(i,j),?_,rfl⟩
      rw [List.mem_toFinset,levels,(unique_spec _).2,normalize_input,Prim.cities_correct,List.mem_map]
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨_,mem_edgePairs.mpr ⟨h,j.isLt⟩,value_correct hc i j⟩
      · exact ⟨_,mem_edgePairs.mpr ⟨h,i.isLt⟩,(value_correct hc j i).trans (congrArg c Sym2.eq_swap)⟩

lemma prev_spec (ls : List ℚ) (t : ℚ) :
    ((prev ls t = 0) ∧ (∀ b ∈ ls, ¬ b < t)) ∨
      (prev ls t ∈ ls ∧ prev ls t < t ∧ ∀ b ∈ ls, b < t → b ≤ prev ls t) := by
  let l := ls.filter fun q => decide (q < t)
  have hp := List.perm_insertionSort (· ≥ ·) l
  have hs := List.pairwise_insertionSort (· ≥ ·) l
  have hm (b : ℚ) : b ∈ l ↔ b ∈ ls ∧ b < t := by
    rw [List.mem_filter,decide_eq_true_eq]
  change ((l.insertionSort (· ≥ ·)).headD 0 = 0 ∧ _) ∨ _
  unfold prev
  change ((l.insertionSort (· ≥ ·)).headD 0 = 0 ∧ _) ∨
    ((l.insertionSort (· ≥ ·)).headD 0 ∈ ls ∧ (l.insertionSort (· ≥ ·)).headD 0 < t ∧
      ∀ b ∈ ls, b < t → b ≤ (l.insertionSort (· ≥ ·)).headD 0)
  cases h : l.insertionSort (· ≥ ·) with
  | nil =>
    rw [h] at hp
    exact .inl ⟨rfl,fun b hb hlt => List.not_mem_nil (hp.mem_iff.mpr ((hm b).mpr ⟨hb,hlt⟩))⟩
  | cons b bs =>
    rw [h] at hp hs
    obtain ⟨hb,hlt⟩ := (hm b).mp (hp.mem_iff.mp (List.mem_cons_self ..))
    refine .inr ⟨hb,hlt,fun z hz hzt => ?_⟩
    rcases List.mem_cons.mp (hp.mem_iff.mpr ((hm z).mpr ⟨hz,hzt⟩)) with rfl|hmem
    · exact le_rfl
    exact (List.pairwise_cons.mp hs).1 z hmem

lemma metric_gap (hc : Metric c) : TSPGap.IsMetric (realCost c) :=
  ⟨(real_metric hc).1,(real_metric hc).2⟩

lemma left_endpoint (hc : Metric c) {t : ℚ} (ht : t ∈ levels (input c)) :
    (prev (levels (input c)) t : ℝ) = (t:ℝ) - Grid.width (metric_gap hc) t := by
  let S := Grid.levels (realCost c)
  let w := Grid.width (metric_gap hc)
  have hw (a : ℝ) (ha : a ∈ S) : ∑ s ∈ S.filter (· ≤ a), w s = a := by
    rw [Finset.sum_filter]
    exact (Grid.hasWidth (metric_gap hc)).choose_spec.2 a ha
  have ht' : (t:ℝ) ∈ S := by
    rw [show S = _ from (levels_eq hc).symm]
    exact mem_image.mpr ⟨t,List.mem_toFinset.mpr ht,rfl⟩
  have hdecomp : insert (t:ℝ) (S.filter (· < (t:ℝ))) = S.filter (· ≤ (t:ℝ)) := by
    ext a
    simp only [mem_insert,mem_filter]
    constructor
    · rintro (rfl|⟨ha,hlt⟩)
      · exact ⟨ht',le_rfl⟩
      · exact ⟨ha,hlt.le⟩
    · rintro ⟨ha,hle⟩
      exact hle.eq_or_lt.imp_right (fun hlt => ⟨ha,hlt⟩)
  have hs := hw _ ht'
  rw [← hdecomp,sum_insert (by simp)] at hs
  have hmain : (t:ℝ) - Grid.width (metric_gap hc) t =
      ∑ s ∈ S.filter (· < (t:ℝ)),w s := by
    change (t:ℝ) - w t = _
    linarith only [hs]
  rw [hmain]
  rcases prev_spec (levels (input c)) t with ⟨hz,hmin⟩|⟨hm,hlt,hmax⟩
  · have he : S.filter (· < (t:ℝ)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro a ha
      rw [show S = _ from (levels_eq hc).symm] at ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact fun h => hmin b (List.mem_toFinset.mp hb) (Rat.cast_lt.mp h)
    rw [he,sum_empty,hz,Rat.cast_zero]
  · let z := prev (levels (input c)) t
    have hz : (z:ℝ) ∈ S := by
      rw [show S = _ from (levels_eq hc).symm]
      exact mem_image.mpr ⟨z,List.mem_toFinset.mpr hm,rfl⟩
    have he : S.filter (· < (t:ℝ)) = S.filter (· ≤ (z:ℝ)) := by
      ext a
      rw [mem_filter,mem_filter]
      refine and_congr_right fun ha => ?_
      rw [show S = _ from (levels_eq hc).symm] at ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact ⟨fun h => Rat.cast_le.mpr (hmax b (List.mem_toFinset.mp hb) (Rat.cast_lt.mp h)),
        fun h => h.trans_lt (Rat.cast_lt.mpr hlt)⟩
    rw [he,hw _ hz]

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem value_poly :
    ComputableInPolyTime (fun p : MatrixInput × Prim.Pair => value p.1 p.2)
      (encPair matrixEncoding Price.pairEnc) encRat := by
  have hp := fst matrixEncoding Price.pairEnc
  have he := snd matrixEncoding Price.pairEnc
  have hq := rat_natCast.comp (lookup_poly.comp ((normalize_poly.comp hp).prod he))
  exact rat_div' hq (rat_natCast.comp (multiplier_poly.comp hp.snd'))

theorem levels_poly : ComputableInPolyTime levels matrixEncoding vectorEncoding :=
  unique_poly.comp (mapWith value_poly id'
    (Join.labels_poly.comp (Prim.cities_poly.comp normalize_poly)))

theorem prev_poly : ComputableInPolyTime (fun p : List ℚ × ℚ => prev p.1 p.2)
    (encPair vectorEncoding encRat) encRat := by
  let E := encPair vectorEncoding encRat
  have hl := fst vectorEncoding encRat
  have ht := snd vectorEncoding encRat
  have hf := filterWith (rat_lt' (snd encRat encRat) (fst encRat encRat)) ht hl
  let r := fun _ : List ℚ × ℚ => fun a b : ℚ => a ≥ b
  have hrel : ComputableInPolyTime (fun p : ((List ℚ × ℚ) × ℚ) × ℚ =>
      decide (r p.1.1 p.1.2 p.2)) (encCapturedComparison E encRat) encBool :=
    rat_le' (snd (encPair E encRat) encRat) (fst (encPair E encRat) encRat).snd'
  have hs := insertionSortWithInput (r := r) hf hrel
  exact (ComputableInPolyTime.headD (encA := encRat) (encL := vectorEncoding) 0).comp hs

end
end Reservations.ShiftMachine
