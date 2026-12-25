import Reservations.SpokePremiumMargin

/-!
# Cost of replacing the internal tree after a reservation

The integral of the low-label counts in the smaller piece dominates
all its low LP mass. The only change in the full-list comparison is
therefore the excess rise, together with one omitted edge. The argument
uses actual prices and keeps labels cheaper than a band in both trees.
-/

noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Spokes.Windows
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {A J K : Piece n} {j : ℤ} {h : ℝ} {O Z M : Labels n}

theorem lower_inside (hx : x ∈ subtourLP n) (sub : J ⊆ K) (t : ℝ) :
    (∑ e ∈ insideLow c t K, x e) ≤ (∑ e ∈ insideLow c t J, x e) +
      (K.card - (J.card : ℝ) + (cutSum x J - cutSum x K)/2) := by
  have mono : insideEdges J ⊆ insideEdges K := by
    intro e he
    obtain ⟨ne,hin⟩ := mem_insideEdges.mp he
    exact mem_insideEdges.mpr ⟨ne,fun v hv => sub (hin v hv)⟩
  have sub' : insideLow c t J ⊆ insideLow c t K := filter_subset_filter _ mono
  have diff : insideLow c t K \ insideLow c t J ⊆ insideEdges K \ insideEdges J := by
    intro e he
    obtain ⟨he,hm⟩ := mem_sdiff.mp he
    obtain ⟨hi,hlt⟩ := mem_filter.mp he
    exact mem_sdiff.mpr ⟨hi, fun h' => hm (mem_filter.mpr ⟨h',hlt⟩)⟩
  have h := mass_sub hx diff
  rw [sum_sdiff_eq_sub sub', sum_sdiff_eq_sub mono, sum_insideEdges_eq hx, sum_insideEdges_eq hx] at h
  linarith only [h]

theorem width_full (d : Bands c x) (j : ℤ) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204) :
    d.compress (ceiling d j h) - d.compress (d.s j) = floorPrice d j * h := by
  have hu : ceiling d j h < d.s (j+1) := inside_band d j hh.2
  have hm := floor_ceiling d j hh.1.le
  have hl := (floor_ge d j).trans hm
  have hu' : d.adjusted (ceiling d j h) = ceiling d j h := by
    rw [d.adjusted_eq, d.base_eq hl hu]
    exact max_eq_left hm
  have hl' : d.adjusted (d.s j) = floorPrice d j := by
    rw [d.adjusted_eq,d.base_at]
    exact max_eq_right (floor_ge d _)
  rw [d.compress_edge hl hu,d.compress_edge (le_refl (d.s j)) (hl.trans_lt hu),
    sub_sub_sub_cancel_right,hu',hl',ceiling]
  ring

theorem integrated_lower (P : Schedules d hx)
    (hc : IsMetric c) (hh : h ∈ Set.Ioc 0 0.07204)
    (sub : J ⊆ K) (hin : Z ⊆ insideEdges J)
    (span : ∀ t, d.s j ≤ t → t ≤ ceiling d j h →
      (∑ e ∈ insideLow c t J, x e) ≤ ((Z.filter (fun e => c e < t)).card : ℝ)) :
    (∑ e ∈ insideEdges K, widthLeft d j h e * x e) ≤
      (∑ e ∈ Z, widthLeft d j h e) +
        floorPrice d j*h * (K.card - (J.card : ℝ) + (cutSum x J - cutSum x K)/2) := by
  let S := insert (d.s j) (insert (ceiling d j h) P.points)
  have sub' : P.points ⊆ S := (subset_insert _ _).trans (subset_insert _ _)
  have hl : d.s j ∈ S := mem_insert_self _ _
  have hr : ceiling d j h ∈ S := mem_insert_of_mem (mem_insert_self _ _)
  have nn : ∀ t ∈ S, 0 ≤ t := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact (d.positive _).le
    rcases mem_insert.mp ht with rfl|ht
    · exact (floor_pos d j).le.trans (floor_ceiling d j hh.1.le)
    exact P.nonneg_points hc _ ht
  obtain ⟨w,hw,-,hs⟩ := d.weights S nn
  have lowZ := width_sum sub' hs hc j hh hl hr (hin.trans (insideEdges_subset _)) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at lowZ
  rw [← width_sum sub' hs hc j hh hl hr (insideEdges_subset K) x,← lowZ,
    ← width_full d j hh, ← d.layer_interval hs hl hr ((floor_ge d j).trans (floor_ceiling d j hh.1.le)),
    sum_mul,← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  by_cases ha : d.s j < t ∧ t ≤ ceiling d j h
  · simp only [ite_eq_left ha,← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((lower_inside (c := c) hx sub t).trans (add_le_add_left (span t ha.1.le ha.2) _))
      (hw t ht)
  · simp [ha]

/-- The reduction from raising an older, cheaper edge to the level price. -/
def rebate (d : Bands c x) (j : ℤ) (e : Label n) :=
  max 0 (floorPrice d j - clipped d e)

theorem old_width (d : Bands c x) (j : ℤ) (h : ℝ) (O : Labels n) :
    O.card * ceiling d j h ≤ (∑ e ∈ O, clipped d e) +
      (∑ e ∈ O, widthLeft d j h e) + (∑ e ∈ O, rebate d j e) := by
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  unfold widthLeft rebate
  rcases le_total (floorPrice d j) (clipped d e) with h'|h'
  · rw [max_eq_right h',max_eq_left (sub_nonpos.mpr h')]
    linarith only [le_max_right 0 (ceiling d j h - clipped d e)]
  · rw [max_eq_left h',max_eq_right (sub_nonneg.mpr h')]
    linarith only [le_max_right 0 (ceiling d j h - floorPrice d j)]

theorem new_width (d : Bands c x) (j : ℤ) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204)
    (hc : IsMetric c) (Z : Labels n) (low : ∀ e ∈ Z, c e ≤ ceiling d j h) :
    (∑ e ∈ Z, clipped d e) + (∑ e ∈ Z, widthLeft d j h e) + (∑ e ∈ Z, rebate d j e)
      = Z.card * ceiling d j h := by
  have hm := floor_ceiling d j hh.1.le
  have hu : d.adjusted (ceiling d j h) = ceiling d j h := by
    rw [d.adjusted_eq,d.base_eq ((floor_ge d j).trans hm) (inside_band d j hh.2)]
    exact max_eq_left hm
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have hl : clipped d e ≤ ceiling d j h := (d.adjusted_mono (hc.nonneg e) (low e he)).trans_eq hu
  unfold widthLeft rebate
  rw [max_eq_right (sub_nonneg.mpr (max_le hm hl))]
  rcases le_total (floorPrice d j) (clipped d e) with h'|h'
  · rw [max_eq_right h',max_eq_left (sub_nonpos.mpr h')]
    ring
  · rw [max_eq_left h',max_eq_right (sub_nonneg.mpr h')]
    ring

theorem rebates_kept (kept : ∀ e ∈ O, c e < d.s j → e ∈ M ∪ Z) :
    (∑ e ∈ O, rebate d j e) ≤ (∑ e ∈ M, rebate d j e) + ∑ e ∈ Z, rebate d j e := by
  have nn (e) : 0 ≤ rebate d j e := le_max_left _ _
  have hh : (∑ e ∈ O, rebate d j e) = ∑ e ∈ O.filter (fun e => c e < d.s j), rebate d j e := by
    symm
    refine sum_subset (filter_subset _ _) fun e he hm => ?_
    have hl := le_of_not_gt fun h' => hm (mem_filter.mpr ⟨he,h'⟩)
    have ha : d.adjusted (d.s j) = floorPrice d j := by
      rw [d.adjusted_eq,d.base_at]
      exact max_eq_right (floor_ge d _)
    unfold rebate clipped
    rw [← ha]
    exact max_eq_left (sub_nonpos.mpr (d.adjusted_mono (d.positive _).le hl))
  rw [hh]
  have sub : O.filter (fun e => c e < d.s j) ⊆ M ∪ Z :=
    fun _ he => kept _ (mem_filter.mp he).1 (mem_filter.mp he).2
  refine (sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => nn e)).trans ?_
  exact le_of_le_of_eq (le_add_of_nonneg_right
    (show 0 ≤ ∑ e ∈ M ∩ Z, rebate d j e from sum_nonneg fun e _ => nn e)) sum_union_inter

end Reservations.Bands.Schedules
