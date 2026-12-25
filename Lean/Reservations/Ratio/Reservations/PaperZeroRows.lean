import Reservations.PaperZeroChart

/-!
# The entries of the local chart and their neighboring capacities
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M : J} {r : J × Bool}

theorem base_iff : band D j = .base ↔ tripleRate D j ≤ 1/4 := by
  unfold band
  split_ifs <;> simp_all

theorem base_min (t : ℝ) (n : Prop) : 2 ≤ baseCap t n := by
  unfold baseCap
  split_ifs <;> norm_num

theorem base_extra {t : ℝ} (n : Prop) (h : t ≤ 7/32) : 25/12 ≤ baseCap t n := by
  rw [baseCap]
  split_ifs <;> norm_num

theorem base_next {t : ℝ} {n : Prop} (a : n) (h : t ≤ 7/32) : 17/8 ≤ baseCap t n := by
  simp only [baseCap,a,h,↓reduceIte]
  split_ifs <;> norm_num

theorem base_pay {t : ℝ} {n : Prop} (h : t ≤ 1/4) (off : ¬(1/8 < t ∧ t ≤ 7/32 ∧ n)) :
    8*t + 3*baseCap t n ≤ 8 := by
  unfold baseCap
  split_ifs <;> first | linarith | exact (off ⟨by linarith,by assumption,by assumption⟩).elim

theorem band_base (Z : D.Family) (η : J → ℝ) (z : zeroOwner D j) (t : tripleRate D j ≤ 1/4) :
    (chart Z η).scale j = 3 ∧ (chart Z η).room j = baseCap (tripleRate D j) (nextE Z j) := by
  rw [chart_d,chart_c Z η z,base_iff.mpr t]
  simp [Band.scale,Band.cap]

def focus (B : Band) := B = .E ∨ B = .H ∨ B = .star ∨ B = .M ∨ B = .B2

def farEdge (Z : D.Family) (j k : J) := zeroOwner D k ∧ band D k = .E ∧
    ∃ r,siteEdge D k j r ∧ 5/2 < cost Z k j r

structure Neighbor (Z : D.Family) : Prop where
  low : ∀ j k,zeroOwner D j → zeroOwner D k → adj D j k → focus (band D j) →
    tripleRate D k ≤ 7/32
  far : ∀ j k,zeroOwner D j → farEdge Z j k → tripleRate D j = 0
  few : ∀ j,zeroOwner D j → (univ.filter (farEdge Z j)).card ≤ 2
  star : ∀ j k r,zeroOwner D j → zeroOwner D k → siteEdge D j k r →
    band D j = .star → cost Z j k r ≤ 11/4

theorem rows_chart (Z : D.Family) (η : J → ℝ) (z : zeroOwner D j) :
    (chart Z η).row j := by
  rw [row,chart_d,chart_c Z η z]
  have low := base_min (tripleRate D j) (nextE Z j)
  cases band D j <;> simp [Band.scale,Band.cap] <;> (try split_ifs) <;> norm_num [low] <;> tauto

theorem chart_E (Z : D.Family) (η : J → ℝ) (z : zeroOwner D j)
    (e : (chart Z η).Eentry j) : band D j = .E := by
  rw [Eentry,chart_d,chart_c Z η z] at e
  have low := base_min (tripleRate D j) (nextE Z j)
  cases a : band D j <;> rw [a] at e <;>
    simp [Band.scale,Band.cap] at e <;> (try split_ifs at e) <;> norm_num at e
  linarith

theorem chart_star (Z : D.Family) (η : J → ℝ) (s : (chart Z η).scale j = 9/4)
    (no : ¬doubleSide D j) : band D j = .star := by
  rw [chart_d] at s
  cases a : band D j <;> rw [a] at s <;>
    simp [Band.scale,no] at s <;> (try split_ifs at s) <;> norm_num at s

theorem unusual_chart (Z : D.Family) (η : J → ℝ) (z : zeroOwner D j)
    (e : (chart Z η).unusual j) : focus (band D j) := by
  rw [unusual,chart_d,chart_c Z η z] at e
  have low := base_min (tripleRate D j) (nextE Z j)
  cases a : band D j <;> simp [focus]
  all_goals rw [a] at e; simp [Band.scale,Band.cap] at e; (try split_ifs at e) <;> norm_num at e
  linarith

theorem deficit_special (Z : D.Family) (η : J → ℝ) (z : zeroOwner D j)
    (h : (chart Z η).room j < 2) : (chart Z η).specialNode j := by
  rw [chart_special]
  by_contra off
  rw [chart_c Z η z,Band.cap.eq_def,ite_eq_right off] at h
  split at h
  · exact (not_lt.mpr (base_min _ _)) h
  exact (lt_irrefl _) h

theorem pair_reverse (T : ZeroData Z) (h : T.tightPair j k) : T.tightPair k j :=
  ⟨h.2.1,h.1,adj_symm h.2.2.1,by rw [pair_comm k j]; exact h.2.2.2⟩

theorem special_capacity (η : J → ℝ) (G : Neighbor Z)
    (h : (chart Z η).tightPair j k) : (chart Z η).specialEnd j k := by
  have u := (chart_tight Z η j k).mp h
  have a : (seed Z).specialNode j := ⟨k,u⟩
  rw [specialEnd,chart_d,chart_c Z η h.1,Band.scale.eq_def,ite_eq_left a]
  by_cases e : band D j = .E
  swap
  · exact .inl (ite_eq_right e)
  have t := G.low j k h.1 h.2.1 h.2.2.1 (.inl e)
  have n : nextE Z k := ⟨j,pair_reverse _ u,e⟩
  right
  rw [(band_base Z η h.2.1 (by linarith only [t])).2]
  exact ⟨ite_eq_left e,by simp [Band.cap,e,a],base_next n t⟩

theorem jump_far (hh : D.Distinct) (Z : D.Family) (η : J → ℝ)
    (z : zeroOwner D j) (y : zeroOwner D k) (jump : (chart Z η).jump j k) :
    farEdge Z j k := by
  have e := chart_E Z η y jump.2.2.1
  obtain ⟨r,a⟩ := adj_symm jump.1
  refine ⟨y,e,r,a,?_⟩
  have bad := jump.2.2.2
  rw [(chart Z η).bill_symm,(chart Z η).internal_at hh y z a,penalty,chart_d,chart_c Z η y,e] at bad
  have three : (chart Z η).scale j = 3 := by
    have c := jump.2.1
    rw [chart_c Z η z] at c
    rw [chart_d]
    cases u : band D j <;> rw [u] at c <;>
      simp [Band.cap,Band.scale] at c ⊢ <;> (try split_ifs at c) <;> norm_num at c
  rw [three] at bad
  by_contra! le
  by_cases sp : (seed Z).specialNode k
  · have cap : max (cost Z k j r / ((5:ℝ)/2)) (cost Z k j r / 3) ≤ 1 :=
      max_le (by linarith only [le]) (by linarith only [le])
    have pen : max ((2:ℝ)-19/10) 0 = 1/10 := by norm_num
    have cut : Band.E.cap ((seed Z).specialNode k) (tripleRate D k) (nextE Z k) = 19/10 :=
      by simp [Band.cap,sp]
    have scale : Band.E.scale ((seed Z).specialNode k) (doubleSide D k) = 5/2 := by simp [Band.scale,sp]
    rw [cut,scale,pen] at bad
    linarith only [bad,cap]
  have cap : max (cost Z k j r / 2) (cost Z k j r / 3) ≤ 5/4 :=
    max_le (by linarith only [le]) (by linarith only [le])
  simp [Band.scale,Band.cap,sp] at bad
  rcases bad with x|x <;> linarith

theorem chart_edges (hh : D.Distinct) (η : J → ℝ) (G : Neighbor Z) :
    (chart Z η).Edges where
  rows _ := rows_chart Z η
  low j k z y e u := by
    have t := G.low j k z y e (unusual_chart _ _ z u)
    obtain ⟨d,c⟩ := band_base Z η y (by linarith only [t])
    exact ⟨d,by rw [extra,c]; exact base_extra _ t⟩
  eHigh j k r z y e u a := by
    have t := G.far k j y ⟨z,chart_E Z η z u,r,e,a⟩
    rw [(band_base Z η y (by linarith only [t])).2,baseCap,ite_eq_left t]
  eCount j z := by
    refine (card_le_card ?_).trans (G.few j z)
    intro k hk
    obtain ⟨_,y,h⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_univ _,jump_far hh Z η z y h⟩
  star j k r z y e s no := G.star j k r z y e (chart_star Z η s no)

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.chart_edges
