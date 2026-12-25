import Reservations.SitePaper
import Reservations.SiteLowBalance

/-!
# Assigning all the positive increments of a low step (pair:inc)

Each contributing terminal with positive rise chooses a single end.
The chosen end must really have an interval contact and satisfies both
the mass and the prior-incidence bounds. Each increment enters the sum
exactly once.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price Incidence Grid
set_option maxHeartbeats 1500000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V : Piece n}

def lowResponsible (s : Step n) (V U : Piece n) : Prop :=
  U ∈ s.ends ∧ q.canAssign s U V ∧
    q.rise thresholdQ V s ≤ (scQ:ℝ)*(s.trial x).z - q.time V s.live

def lowOwner (s : Step n) (V : Piece n) :=
  if q.canAssign s s.U V then s.U else s.V

def assignedLow (s : Step n) (U : Piece n) :=
  q.contributes.filter fun V => 0 < q.rise thresholdQ V s ∧ q.lowOwner s V = U

def assignmentTime (s : Step n) (U : Piece n) :=
  ∑ V ∈ q.assignedLow s U, q.time V s.live

def assignedInc (s : Step n) (U : Piece n) :=
  ∑ V ∈ q.assignedLow s U, q.rise thresholdQ V s

theorem low_exists (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) (hv : V ∈ q.contributes)
    (hr : 0 < q.rise thresholdQ V s) : ∃ U, q.lowResponsible s V U := by
  obtain ⟨_,_,_,⟨_,ha⟩,he,_⟩ := mem_filter.mp hv
  obtain ⟨U,hu,hadj,hm,_,ht⟩ := ha.increase_contact hx hq he hs hr
  have hc : (Column.k0:ℝ) < 1-thresholdQ := by
    change (Column.k0:ℝ) < 1-(Column.theta:ℝ)
    exact_mod_cast (by decide +kernel : Column.k0 < 1-Column.theta)
  obtain ⟨h1,h2⟩ := ht (hz.trans hc)
  have hz1 : (s.trial x).z < 1 := by linarith only [hz,hc,paperPolicy.theta_nn]
  have ho : Incidence.odds paperPolicy.θ = (scQ:ℝ) := by
    change (Column.theta:ℝ)/(1-(Column.theta:ℝ)) = ((Column.theta/(1-Column.theta):ℚ):ℝ)
    push_cast
    rfl
  rw [Incidence.alpha,ite_eq_right hz1.ne,ho] at h2
  rw [ho] at h1
  exact ⟨U,hu,⟨hv,hr,hadj.symm,hm,h1.trans h2⟩,h1⟩

theorem low_owner_valid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) (hv : V ∈ q.contributes)
    (hr : 0 < q.rise thresholdQ V s) : q.lowResponsible s V (q.lowOwner s V) := by
  obtain ⟨W,hw,ha,hm⟩ := q.low_exists hx hq hs hz hv hr
  rw [lowOwner]
  split
  next h => exact ⟨mem_insert_self ..,h,hm⟩
  next h =>
    rcases mem_insert.mp hw with rfl|hw
    · exact (h ha).elim
    rw [mem_singleton.mp hw] at ha
    exact ⟨mem_insert_of_mem (mem_singleton_self _),ha,hm⟩

theorem low_assigned (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) (hv : V ∈ q.assignedLow s U) :
    q.lowResponsible s V U := by
  obtain ⟨hv,hr,hU⟩ := mem_filter.mp hv
  rw [← hU]
  exact q.low_owner_valid hx hq hs hz hv hr

theorem low_disjoint (s : Step n) (hne : U ≠ V) :
    Disjoint (q.assignedLow s U) (q.assignedLow s V) := by
  refine disjoint_left.mpr fun B hu hv => hne ?_
  exact (mem_filter.mp hu).2.2.symm.trans (mem_filter.mp hv).2.2

theorem low_partition (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) :
    q.assignedInc s s.U + q.assignedInc s s.V =
      ∑ B ∈ q.contributes, q.rise thresholdQ B s := by
  rw [assignedInc,assignedInc,← sum_union (q.low_disjoint s (q.selected _ hs).adj.ne)]
  refine sum_subset (union_subset (filter_subset _ _) (filter_subset _ _)) fun B hb hn => ?_
  refine le_antisymm (not_lt.mp fun hr => hn ?_) (le_max_left _ _)
  have ho := (q.low_owner_valid hx hq hs hz hb hr).1
  rcases mem_insert.mp ho with hu|hv
  · exact mem_union_left _ (mem_filter.mpr ⟨hb,hr,hu⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hb,hr,mem_singleton.mp hv⟩)

theorem low_assignment_cost (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) (U : Piece n) :
    q.assignedInc s U + q.assignmentTime s U ≤
      ((q.assignedLow s U).card:ℝ) * ((scQ:ℝ)*(s.trial x).z) := by
  rw [assignedInc,assignmentTime,← sum_add_distrib,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hb => le_sub_iff_add_le.mp (q.low_assigned hx hq hs hz hb).2.2

theorem low_pool_floor (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) (hv : V ∈ q.assignedLow s U) :
    (Sites.aStar:ℝ) < 1-(s.trial x).z-q.time V s.live ∧
    1-(s.trial x).z-q.time V s.live ≤ R.link U V ∧
    1-(s.trial x).z-q.time V s.live ≤ 1 := by
  obtain ⟨_,⟨hm,hr,_,hl,_⟩,ht⟩ := q.low_assigned hx hq hs hz hv
  have hq0 : (0:ℝ) ≤ scQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ scQ)
  have hq1 := mul_le_mul_of_nonneg_left hz.le hq0
  have hh : (Sites.aStar:ℝ) = 1-(Column.k0:ℝ)-(scQ:ℝ)*(Column.k0:ℝ) := by
    change ((1-Column.k0-scQ*Column.k0 : ℚ):ℝ) = _
    push_cast
    rfl
  have hz0 := paperPolicy.nonneg.trans
    ((paperPolicy.threshold_min _).trans (q.selected s hs).eligible.2.2)
  have htime := q.time_nn hx (mem_filter.mp hm).1 hs
  exact ⟨by linarith only [hh,hq1,hz,ht,hr],by linarith only [hl],by linarith only [hz0,htime]⟩

/-- The contact of least prior incidence gives an actual pool and
its shortfall is at most the average prior incidence. -/
theorem low_choose (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) (hu : (q.assignedLow s U).Nonempty) :
    ∃ V ∈ q.assignedLow s U, (∀ B ∈ q.assignedLow s U, q.time V s.live ≤ q.time B s.live) ∧
      ((q.assignedLow s U).card:ℝ)*q.time V s.live ≤ q.assignmentTime s U ∧
      (Sites.aStar:ℝ) < 1-(s.trial x).z-q.time V s.live ∧
      1-(s.trial x).z-q.time V s.live ≤ R.link U V ∧
      1-(s.trial x).z-q.time V s.live ≤ 1 := by
  obtain ⟨V,hv,hm⟩ := exists_min_image (q.assignedLow s U) (fun B => q.time B s.live) hu
  refine ⟨V,hv,hm,?_,q.low_pool_floor hx hq hs hz hv⟩
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum hm

end Reservations.Bands.Region.Schedule
