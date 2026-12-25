import Reservations.SiteLowAssignment

/-! # Contact counts at low rates (§12, chosen attachments)
The principal and secondary limits use the exact mass of each chosen
assignment. The first member has no assignments outside the principal
component. For the other member, four assignments are impossible.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price Incidence Grid
set_option maxHeartbeats 1500000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V : Piece n}

theorem left_secondary_mass (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hv : V ∈ s.rest) (hn : V ∉ s.C) : R.link s.U V ≤ (s.trial x).b := by
  have h := (q.selected s hs).toAvailable
  have hu := h.sub h.left
  have hw := h.sub h.right
  have hv' := h.sub (s.rest_sub hv)
  have hcv := h.C_sub.trans (s.rest_sub.trans h.sub)
  have hne : s.U ≠ V := fun eq => (Step.rest_iff.mp hv).2
    (eq ▸ (show s.U ∈ s.ends from mem_insert_self ..))
  have ho : s.V ≠ V := fun eq => (Step.rest_iff.mp hv).2
    (eq ▸ (show s.V ∈ s.ends from mem_insert_of_mem (mem_singleton_self _)))
  have huc : s.U ∉ s.C := fun hm => (Step.rest_iff.mp (h.C_sub hm)).2 (mem_insert_self ..)
  have hwc : s.V ∉ s.C := fun hm => (Step.rest_iff.mp (h.C_sub hm)).2
    (mem_insert_of_mem (mem_singleton_self _))
  let S := insert s.V (insert V s.C)
  have sub : S ⊆ R.children := insert_subset hw (insert_subset hv' hcv)
  have hnot : s.U ∉ S := by simp [S,hne,h.adj.ne,huc]
  have hd : Disjoint s.U (S.biUnion id) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨A,hA,ha'⟩ := mem_biUnion.mp hb
    exact disjoint_left.mp (R.children_disjoint hu (sub hA)
      (fun eq => hnot (eq.symm ▸ hA))) ha ha'
  have hc : betweenEdges s.U (S.biUnion id) ⊆ cutEdges s.U := by
    intro e he
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
    exact mem_cutEdges_pair.mpr (.inl ⟨ha,disjoint_left.mp hd.symm hb⟩)
  have hp := Schedules.mass_sub hx hc
  rw [sum_betweenEdges x hd,← R.union_mass _ sub] at hp
  change (∑ W ∈ insert s.V (insert V s.C), pairSum x s.U W) ≤ cutSum x s.U at hp
  rw [sum_insert (by simp [ho,hwc]),sum_insert hn,R.union_mass s.U hcv] at hp
  have hl := R.link_le hx hu hv'
  rw [mass,ite_eq_right hne] at hl
  change R.link s.U V ≤ cutSum x s.U - pairSum x s.U s.V - pairSum x s.U (s.C.biUnion id)
  linarith only [hl,hp]

theorem low_left_principal (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) : q.assignedLow s s.U ⊆ s.C := by
  intro V hv
  by_contra hn
  have hf := (mem_filter.mp (mem_filter.mp hv).1).1
  have hl := q.left_secondary_mass hx hs (q.after s hs hf) hn
  obtain ⟨ha,hb,_⟩ := q.low_pool_floor hx hq hs hz hv
  have hθ : (Column.theta:ℝ) < (Sites.aStar:ℝ) := by
    exact_mod_cast (by decide +kernel : Column.theta < Sites.aStar)
  exact hθ.not_ge ((ha.le.trans hb).trans (hl.trans (q.selected s hs).eligible.2.1))

theorem low_excess_le (hs : s ∈ q.steps) (hz : (s.trial x).z < (Column.k0:ℝ))
    (hu : U ∈ s.ends) : cutSum x U-2 ≤ (Column.aH:ℝ) := by
  have h := (q.selected s hs).eligible.2.2
  have ha : (s.trial x).large ≤ paperPolicy.aH := by
    by_contra hn
    rw [Policy.threshold,ite_eq_right hn] at h
    by_cases he : (s.trial x).large ≤ 1
    · rw [ite_eq_left he] at h
      exact hz.not_ge h
    rw [ite_eq_right he] at h
    exact hz.not_ge (paperPolicy.ordered'.trans h)
  rcases mem_insert.mp hu with rfl|hu
  · exact (le_max_left _ _).trans ha
  rw [mem_singleton.mp hu]
  exact (le_max_right _ _).trans ha

def sideAdd (s : Step n) (U : Piece n) : ℝ :=
  if q.assignedLow s U ⊆ s.C then 0 else (Column.theta:ℝ)

theorem low_mass_upper (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (hu : U ∈ s.ends) :
    (∑ B ∈ q.assignedLow s U, R.link U B) ≤
      1 + (s.trial x).z + (cutSum x U-2) + q.sideAdd s U := by
  rw [sideAdd]
  split
  next hp =>
    have hh := sum_le_sum_of_subset_of_nonneg (f := R.link U) hp (fun _ _ _ => R.link_nn hx _ _)
    have he : (s.trial x).z = 1 - pairSum x s.U s.V - (s.trial x).b := rfl
    linarith only [hh,he,q.principal_links hx hs hu,(q.selected s hs).dual hu]
  next _ =>
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => R.link_nn hx _ _)).trans ((q.member_capacity hx hs hu).trans ?_)
    refine add_le_add_right ?_ _
    rw [sideRoom]
    split
    · exact paperPolicy.theta_nn
    exact le_rfl

theorem low_time_capacity (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) (hu : U ∈ s.ends) :
    ((q.assignedLow s U).card:ℝ)*(1-(s.trial x).z) -
      (1+(s.trial x).z+(cutSum x U-2)+q.sideAdd s U) ≤ q.assignmentTime s U := by
  have h := sum_le_sum (s := q.assignedLow s U) (fun _ hv => (q.low_pool_floor hx hq hs hz hv).2.1)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  rw [assignmentTime]
  linarith only [h,q.low_mass_upper hx hs hu]

theorem low_count (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) (hu : U ∈ s.ends) :
    (q.assignedLow s U).card ≤ 3 ∧
      (q.assignedLow s U ⊆ s.C → (q.assignedLow s U).card ≤ 2) := by
  have h : ((q.assignedLow s U).card:ℝ)*(Sites.aStar:ℝ) ≤
      1+(s.trial x).z+(cutSum x U-2)+q.sideAdd s U := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum fun _ hv =>
      (q.low_pool_floor hx hq hs hz hv).1.le.trans (q.low_pool_floor hx hq hs hz hv).2.1).trans
      (q.low_mass_upper hx hs hu)
  have h1 := q.low_excess_le hs hz hu
  have h2 : q.sideAdd s U ≤ (Column.theta:ℝ) := by
    rw [sideAdd]
    split
    · exact paperPolicy.theta_nn
    exact le_rfl
  have ha : (0:ℝ) ≤ Sites.aStar := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.aStar)
  constructor
  · by_contra! ht
    have hh : (4:ℝ) ≤ (q.assignedLow s U).card := by exact_mod_cast ht
    have hm := mul_le_mul_of_nonneg_right hh ha
    have h4 : 1+(Column.k0:ℝ)+(Column.theta:ℝ)+(Column.aH:ℝ) < 4*(Sites.aStar:ℝ) := by
      exact_mod_cast (by decide +kernel : 1+Column.k0+Column.theta+Column.aH < 4*Sites.aStar)
    linarith only [h,h1,h2,hm,h4,hz]
  intro hp
  rw [sideAdd,ite_eq_left hp] at h
  by_contra! ht
  have hh : (3:ℝ) ≤ (q.assignedLow s U).card := by exact_mod_cast ht
  have hm := mul_le_mul_of_nonneg_right hh ha
  have h3 : 1+(Column.k0:ℝ)+(Column.aH:ℝ) < 3*(Sites.aStar:ℝ) := by
    exact_mod_cast (by decide +kernel : 1+Column.k0+Column.aH < 3*Sites.aStar)
  linarith only [h,h1,hm,h3,hz]

end Reservations.Bands.Region.Schedule
