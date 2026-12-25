import Reservations.LinkReduction

/-!
# An explicit sufficient condition independent of the remaining constructions

In normalized units a price sum of 0.004259 at eligible low and medium
sites suffices at a regular shift with low clipping cost. Such a shift
always exists. The price condition need not hold. At high sites with
total excess at most two the same argument gives a larger coefficient.
-/
noncomputable section
namespace Reservations.SiteTest
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 2500000

theorem choose {ι : Type} [Fintype ι] {Δ : ℝ} (m : Data ι Δ) :
    ∃ s : ℚ, (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ) ∧ (s:ℝ) ∉ m.shifts.events ∧
      m.D s < 0.000000769 := by
  let q : Data ι 0 := ⟨m.a,m.lo,m.hi,fun _ => 0,m.mass,fun _ => 0,
    by simp,le_rfl,m.unit,by simp⟩
  obtain ⟨s,hs,he,ho⟩ := q.rational_shift
  have heq : q.D s = m.D s := rfl
  have hz : q.H s = 0 := by simp [Data.H,q]
  have hr : q.residual s = 0 := by simp [Data.residual,q]
  rw [gridObjective,hr,hz,heq,mul_zero,zero_add,sub_zero] at ho
  have hb : shiftLimit 0 < (P:ℝ)*0.000000769 := by
    norm_num [shiftLimit,Hrho,z,rho,P,u]
  exact ⟨s,hs,he,lt_of_mul_lt_mul_left (ho.trans hb) P_pos.le⟩

variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  {T K₀ : Finset (Label n)} (L : D.Schedules hx)

def mild := univ.filter (fun i => (L.trial i).z < (fH:ℝ))
def strong := univ.filter (fun i => (fH:ℝ) ≤ (L.trial i).z ∧ L.excess i ≤ 2)
def price := 0.023764 * (∑ i ∈ mild L, L.price i) + 0.0657 * (∑ i ∈ strong L, L.price i)

theorem mild_score {i : Fin L.m} (h : (L.trial i).z < (fH:ℝ)) : 0.023764 ≤ L.score i := by
  have he := small_excess L i h
  have hz := (L.valid i).2.2.2
  unfold score
  norm_num [f,Column.u,ds,rho,y] at he hz ⊢
  linarith only [he,hz]

theorem strong_score {i : Fin L.m} (h : (fH:ℝ) ≤ (L.trial i).z) (he : L.excess i ≤ 2) :
    0.0657 ≤ L.score i := by
  unfold score
  norm_num [fH,Column.u,ds,rho] at h ⊢
  linarith only [he,h]

variable {L}
theorem captured (W : Realized L T) : price L ≤ ∑ i, max 0 (W.gain i) := by
  unfold price mild strong
  rw [sum_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hpos : 0 ≤ L.price i := (D.positive _).le
  have hg : ∀ a, a ≤ L.score i → a * L.price i ≤ max 0 (W.gain i) := by
    intro a ha
    rw [W.gain_eq,mul_comm a]
    exact (mul_le_mul_of_nonneg_left (ha.trans (le_add_of_nonneg_right (reserve_nn W i))) hpos).trans
      (le_max_right _ _)
  rcases lt_or_ge (L.trial i).z (fH:ℝ) with lt|le
  · simpa only [lt,lt.not_ge,false_and,ite_true,ite_false,mul_zero,add_zero] using
      (show 0.023764 * L.price i ≤ max 0 (W.gain i) from hg _ (mild_score L lt))
  · rw [ite_eq_right le.not_gt,mul_zero,zero_add]
    split
    · rename_i h
      exact hg _ (strong_score L le h.2)
    rw [mul_zero]
    exact le_max_left _ _

theorem defect_nonnegative (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K₀) (D : Bands c x) :
    0 ≤ (metricData hn hc hx unit ht).H D.u := by
  let r : Fin n := ⟨0,by omega⟩
  let w := weights hc hx (shift_ok D) r ∅
  have h : 0 ≤ w.sum := by
    unfold Weights.sum
    linarith only [w.nn0,w.nn1,w.nn2,w.nn3,w.nnrem,w.nnint,w.nnroot,w.nngap]
  rw [show w.sum = _ from exact_total hc hx (shift_ok D) r ∅ hn unit ht] at h
  linarith only [h]

theorem score_bound (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) :
    price L ≤ 3/2-tourOpt c + (metricData hn hc hx unit ht).D D.u := by
  refine le_trans ?_ (LinkReduction.score_bound hn hc unit ht W)
  exact (captured W).trans (le_add_of_nonneg_left
    (mul_nonneg Bands.u_pos.le (defect_nonnegative hn hc hx unit ht D)))

theorem target (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (L : D.Schedules hx)
    (cond : (Column.margin:ℝ) + (metricData hn hc hx unit ht).D D.u ≤ price L) :
    DraftTour c x := by
  obtain ⟨T',hT'⟩ := Bands.exists_greedy (by omega : 1 ≤ n) L.priorityKey
  obtain ⟨W⟩ := L.construct hT'
  apply LinkReduction.target_of_score hn hc unit ht W
  exact cond.trans ((captured W).trans (le_add_of_nonneg_left
    (mul_nonneg Bands.u_pos.le (defect_nonnegative hn hc hx unit ht D))))

theorem regular (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K₀) :
    let m := metricData hn hc hx unit ht
    ∃ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ m.shifts.events ∧
      m.D s < 0.000000769 ∧
      let L := make (ProjectionBound.band c x s hs) hx
      (0.004259 ≤ ∑ i ∈ mild L, L.price i ∨ 0.001541 ≤ ∑ i ∈ strong L, L.price i) →
        DraftTour c x := by
  intro m
  obtain ⟨s,hs,hev,small⟩ := choose m
  let D := ProjectionBound.band c x s hs
  let L := make D hx
  refine ⟨s,hs,hev,small,?_⟩
  intro L' h
  apply target hn hc unit ht L
  change (Column.margin:ℝ) + m.D s ≤ _
  have h₁ : 0 ≤ ∑ i ∈ mild L, L.price i := sum_nonneg fun i _ => (D.positive _).le
  have h₂ : 0 ≤ ∑ i ∈ strong L, L.price i := sum_nonneg fun i _ => (D.positive _).le
  have h₃ : (Column.margin:ℝ) < 0.000100438 := by norm_num [Column.margin,lower,upper]
  unfold price
  change (0.004259 ≤ ∑ i ∈ mild L, L.price i ∨ 0.001541 ≤ ∑ i ∈ strong L, L.price i) at h
  rcases h with h|h <;> linarith only [h,h₁,h₂,h₃,small]

end Reservations.SiteTest
