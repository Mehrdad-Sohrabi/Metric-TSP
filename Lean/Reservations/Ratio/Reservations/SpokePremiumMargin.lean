import Reservations.SpokeIntegrated

/-!
# Reached-piece budgets for all selected levels at once

For a spoke premium interval the contribution of each e to the integral
is the width remaining above its adjusted price, truncated at the interval
ends. This gives a finite expression even for edges cheaper than the
level. Different levels have disjoint physical price intervals.
-/

noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Spokes.Windows
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T K : Labels n} {S : Finset ℝ} {w : ℝ → ℝ}

/-- The physical upper endpoint of a spoke window. -/
def ceiling (d : Bands c x) (j : ℤ) (h : ℝ) := floorPrice d j * (1+h)

theorem floor_ceiling (d : Bands c x) (j : ℤ) {h : ℝ} (hh : 0 ≤ h) :
    floorPrice d j ≤ ceiling d j h :=
  le_mul_of_one_le_right (floor_pos d j).le (by linarith)

/-- Width left in the window after the adjusted price of e. -/
def widthLeft (d : Bands c x) (j : ℤ) (h : ℝ) (e : Label n) :=
  max 0 (ceiling d j h - max (floorPrice d j) (clipped d e))

theorem width_identity (hc : IsMetric c) (j : ℤ) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204)
    (e : Label n) :
    max 0 (d.compress (ceiling d j h) - d.compress (max (d.s j) (c e))) =
      widthLeft d j h e := by
  have hu : ceiling d j h < d.s (j+1) := inside_band d j hh.2
  have hm := floor_ceiling d j hh.1.le
  have hl := (floor_ge d j).trans hm
  have hp := (d.positive j).le.trans hl
  unfold widthLeft clipped
  rcases le_total (c e) (ceiling d j h) with h₁ | h₁
  · have hb : d.s j ≤ max (d.s j) (c e) := le_max_left _ _
    have hb' := (max_le hl h₁).trans_lt hu
    rw [d.compress_edge hl hu,d.compress_edge hb hb', sub_sub_sub_cancel_right]
    have hu' : d.adjusted (ceiling d j h) = ceiling d j h := by
      rw [d.adjusted_eq, d.base_eq hl hu]
      exact max_eq_left hm
    have he : d.adjusted (max (d.s j) (c e)) = max (floorPrice d j) (d.adjusted (c e)) := by
      have hs' : d.adjusted (d.s j) = floorPrice d j := by
        rw [d.adjusted_eq, d.base_at]
        exact max_eq_right (floor_ge d j)
      rcases le_total (c e) (d.s j) with h₂|h₂
      · rw [max_eq_left h₂,hs', max_eq_left (show d.adjusted (c e) ≤ floorPrice d j by
          rw [← hs']
          exact d.adjusted_mono (hc.nonneg _) h₂)]
      · rw [max_eq_right h₂, max_eq_right (show floorPrice d j ≤ d.adjusted (c e) by
          rw [← hs']
          exact d.adjusted_mono (d.positive _).le h₂)]
    rw [hu', he]
  · rw [max_eq_left (sub_nonpos.mpr (d.compress_mono hp (h₁.trans (le_max_right _ _)))),
        max_eq_left (sub_nonpos.mpr ((h₁.trans (d.adjusted_ge _)).trans (le_max_right _ _)))]

section Integral
variable (sub : P.points ⊆ S)
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s)
    (hc : IsMetric c) (j : ℤ) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204)
    (hl : d.s j ∈ S) (hr : ceiling d j h ∈ S)

include sub hs hc hh hl hr

theorem width_sum {E : Labels n} (he : E ⊆ edgeFinset n) (y : Vec n) :
    (∑ t ∈ S, w t * (if d.s j < t ∧ t ≤ ceiling d j h then
      ∑ e ∈ E.filter (fun e => c e < t), y e else 0)) =
    ∑ e ∈ E, widthLeft d j h e * y e := by
  have h₁ : (∑ t ∈ S, w t * (if d.s j < t ∧ t ≤ ceiling d j h then
      ∑ e ∈ E.filter (fun e => c e < t), y e else 0)) =
      ∑ t ∈ S, ∑ e ∈ E, (if max (d.s j) (c e) < t ∧ t ≤ ceiling d j h then w t else 0) * y e := by
    apply sum_congr rfl
    intro t _
    rw [sum_filter]
    by_cases ha : d.s j < t ∧ t ≤ ceiling d j h
    · rw [ite_eq_left ha,mul_sum]
      refine sum_congr rfl fun e _ => ?_
      simp only [max_lt_iff,ha.1,ha.2,true_and,and_true]
      split <;> simp
    · rw [ite_eq_right ha,mul_zero]
      symm
      apply sum_eq_zero
      intro e _
      rw [ite_eq_right (show ¬ (max (d.s j) (c e) < t ∧ t ≤ ceiling d j h) by
        exact fun z => ha ⟨(max_lt_iff.mp z.1).1,z.2⟩),zero_mul]
  rw [h₁, sum_comm]
  refine sum_congr rfl fun e he' => ?_
  have bk : max (d.s j) (c e) ∈ S := (max_choice _ _).elim
    (fun h' => h'.symm ▸ hl) (fun h' => h'.symm ▸ sub (P.edge_point (he he')))
  rw [← sum_mul,d.layer_positive hs bk hr
    ((d.positive _).le.trans (le_max_left _ _)) ((floor_pos d j).le.trans (floor_ceiling d j hh.1.le)),
    width_identity hc j hh]

/-- Integrated retained credit in all selected pieces at one level. -/
def windowRent (d : Bands c x) (j : ℤ) (h : ℝ) (𝒦 : Finset (Piece n))
    (O : Piece n → Labels n) : ℝ :=
  ∑ K ∈ 𝒦, ((∑ e ∈ O K, widthLeft d j h e) -
    ∑ e ∈ insideEdges K, widthLeft d j h e * x e)

theorem windowRent_eq (𝒦 : Finset (Piece n)) (O : Piece n → Labels n)
    (inside : ∀ K ∈ 𝒦, O K ⊆ insideEdges K) :
    (∑ t ∈ S, w t * (if d.s j < t ∧ t ≤ ceiling d j h then prefixRent c x t 𝒦 O else 0)) =
      windowRent d j h 𝒦 O := by
  unfold windowRent
  have l (K : Piece n) (hK : K ∈ 𝒦) :=
    width_sum sub hs hc j hh hl hr ((inside K hK).trans (insideEdges_subset K)) (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at l
  have r (K : Piece n) := width_sum sub hs hc j hh hl hr (insideEdges_subset K) x
  rw [← sum_congr rfl (fun K hK => congrArg₂ (·-·) (l K hK) (r K))]
  simp_rw [← sum_sub_distrib]
  rw [sum_comm (s := 𝒦)]
  refine sum_congr rfl fun t _ => ?_
  unfold prefixRent insideLow
  split <;> simp [mul_sum,mul_sub]

end Integral


/-- Static family of selected windows, with their pieces in the initial
tree. Repetitions of the same level are consolidated in its one family.
Only the portions below each cut price need to lie in the prefix. -/
structure WindowFamily (P : Schedules d hx) (T : Labels n) where
  levels : Finset ℤ
  h : ℤ → ℝ
  pieces : ℤ → Finset (Piece n)
  old : ℤ → Piece n → Labels n
  widths : ∀ j ∈ levels, h j ∈ Set.Ioc 0 0.07204
  valid : ∀ j ∈ levels, ∀ t, d.s j < t → t ≤ ceiling d j (h j) →
    P.PrefixPieces T t (pieces j) (old j)

namespace WindowFamily
variable (W : WindowFamily P T)

def layerSet := P.points ∪ W.levels.image d.s ∪ W.levels.image (fun j => ceiling d j (W.h j))

def atPrice (t : ℝ) :=
  ∑ j ∈ W.levels, if d.s j < t ∧ t ≤ ceiling d j (W.h j)
    then prefixRent c x t (W.pieces j) (W.old j) else 0

def earned := ∑ j ∈ W.levels, windowRent d j (W.h j) (W.pieces j) (W.old j)

theorem no_overlap (j k : ℤ) (hj : j ∈ W.levels) (hk : k ∈ W.levels)
    (t : ℝ) (u : d.s j < t ∧ t ≤ ceiling d j (W.h j))
    (v : d.s k < t ∧ t ≤ ceiling d k (W.h k)) : j = k := by
  have upper {a b : ℤ} (ha : a ∈ W.levels) (hab : a < b) :
      ceiling d a (W.h a) ≤ d.s b :=
    (inside_band d a (W.widths _ ha).2).le.trans (d.monotone (by omega))
  rcases lt_trichotomy j k with h|h|h
  · exact (v.1.not_ge (u.2.trans (upper hj h))).elim
  · exact h
  · exact (u.1.not_ge (v.2.trans (upper hk h))).elim

theorem atPrice_covered (t : ℝ) :
    ∃ 𝒦 O, P.PrefixPieces T t 𝒦 O ∧ W.atPrice t ≤ prefixRent c x t 𝒦 O := by
  by_cases active : ∃ j ∈ W.levels, d.s j < t ∧ t ≤ ceiling d j (W.h j)
  · obtain ⟨j,hj,u⟩ := active
    refine ⟨W.pieces j,W.old j,W.valid j hj t u.1 u.2, le_of_eq ?_⟩
    unfold atPrice
    rw [sum_eq_single_of_mem j hj, ite_eq_left u]
    intro k hk hne
    exact ite_eq_right fun v => hne (W.no_overlap k j hk hj t v u)
  · refine ⟨∅,fun _ => ∅, by constructor <;> simp, ?_⟩
    have hzero : W.atPrice t = 0 := sum_eq_zero fun j hj =>
      ite_eq_right fun u => active ⟨j,hj,u⟩
    simp [hzero,prefixRent]

theorem points_subset : P.points ⊆ W.layerSet :=
  subset_trans subset_union_left subset_union_left

theorem layer_nonneg (hc : IsMetric c) : ∀ t ∈ W.layerSet, 0 ≤ t := by
  intro t ht
  rcases mem_union.mp ht with h|h
  · rcases mem_union.mp h with h|h
    · exact P.nonneg_points hc t h
    · obtain ⟨j,-,rfl⟩ := mem_image.mp h
      exact (d.positive _).le
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (floor_pos d j).le.trans (floor_ceiling d j (W.widths _ hj).1.le)

theorem valid_top (j : ℤ) (hj : j ∈ W.levels) :
    P.PrefixPieces T (ceiling d j (W.h j)) (W.pieces j) (W.old j) :=
  W.valid j hj _ ((floor_ge d j).trans_lt
    (lt_mul_of_one_lt_right (floor_pos d j) (by linarith [(W.widths _ hj).1]))) le_rfl

theorem sum_atPrice (hc : IsMetric c) (hs : ∀ s ∈ W.layerSet,
    (∑ t ∈ W.layerSet, if t ≤ s then w t else 0) = d.compress s) :
    (∑ t ∈ W.layerSet, w t * W.atPrice t) = W.earned := by
  unfold atPrice earned
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  exact windowRent_eq W.points_subset hs hc j (W.widths j hj)
    (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem d.s hj)))))
    (mem_union.mpr (.inr (mem_image_of_mem (fun j => ceiling d j (W.h j)) hj))) _ _
    (W.valid_top j hj).inside

/-- The reached-piece savings for the whole family survive the ordinary
list's site charges. Each selected level is charged exactly once. -/
theorem price (Q : Realized P T)
    (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K) (hT : Greedy P.priorityKey T) :
    cost (clipped d) Q.plan.full + W.earned + (∑ i, Q.balance i) ≤
      1 + (Grid.metricData hn hc hx unit hK).D d.u -
      (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u + ∑ i, Q.debit i := by
  obtain ⟨w,hw,h0,hs⟩ := d.weights _ (W.layer_nonneg hc)
  rw [← W.sum_atPrice hc hs]
  exact Q.price_with_pieces W.points_subset hw h0 hs (fun t _ _ => W.atPrice_covered t)
    hn hc unit hK hT

end WindowFamily
end Reservations.Bands.Schedules
