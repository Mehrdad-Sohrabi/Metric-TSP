import Reservations.SiteTest

/-! # A rational shift balancing removed excess and clipping -/
noncomputable section
namespace Reservations.SiteTest
open Finset Classical TSPGap RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 2400000

theorem weighted_shift {ι : Type} [Fintype ι] {Δ : ℝ} (m : Data ι Δ)
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ s : ℚ, (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ) ∧ (s:ℝ) ∉ m.shifts.events ∧
      k*m.H s + m.D s < (Hrho:ℝ)*(k*Δ+(u:ℝ)^2/2) := by
  let C₀ := (P:ℝ)*k/(Q:ℝ)
  have hc : 0 ≤ C₀ := div_nonneg (mul_nonneg P_pos.le hk) Q_pos.le
  have eq : (Q:ℝ)*C₀ = (P:ℝ)*k := mul_div_cancel₀ _ Q_pos.ne'
  let q : Data ι (C₀*Δ) := ⟨m.a,m.lo,m.hi,fun i => C₀*m.defect i,m.mass,fun _ => 0,
    by rw [← mul_sum,m.sumDefect],mul_nonneg hc m.nn,m.unit,by simp⟩
  obtain ⟨s,hs,he,ho⟩ := q.rational_shift
  have heq : q.D s = m.D s := rfl
  have hz : q.H s = C₀*m.H s := by
    simp only [Data.H,q,mul_assoc,← mul_sum]
  have hr : q.residual s = 0 := by simp [Data.residual,q]
  rw [gridObjective,hr,hz,heq,sub_zero,shiftLimit,← mul_assoc,eq,← mul_assoc,eq] at ho
  refine ⟨s,hs,he,lt_of_mul_lt_mul_left ?_ P_pos.le⟩
  linear_combination ho

def rate : ℝ := (ds:ℝ)-u
def lowRate : ℝ := 0.0700544
def highRate : ℝ := 0.1378599

variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
    {T K₀ : Finset (Label n)} (L : D.Schedules hx)

def floorRate (i : Fin L.m) :=
  if (fH:ℝ) ≤ (L.trial i).z then highRate else lowRate
def floorTotal := ∑ i, L.price i * floorRate L i

theorem rate_le (i : Fin L.m) :
    floorRate L i ≤ L.score i + (ds:ℝ)*L.excess i/2 := by
  have hz := (L.valid i).2.2.2
  unfold floorRate score
  split
  · rename_i h
    norm_num [highRate,Column.u,ds,rho,fH] at h ⊢
    linarith only [h]
  norm_num [lowRate,Column.u,ds,rho,f] at hz ⊢
  linarith only [hz]

variable {L}
theorem credited (W : Realized L T) :
    floorTotal L ≤ (∑ i, max 0 (W.gain i)) + (ds:ℝ)/2*∑ i, L.price i * L.excess i := by
  unfold floorTotal
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hp : 0 ≤ L.price i := (D.positive _).le
  apply le_trans _ (add_le_add (le_max_right _ _) le_rfl)
  rw [W.gain_eq]
  linear_combination (mul_le_mul_of_nonneg_left (rate_le L i) hp) +
    (mul_nonneg hp (reserve_nn W i))

theorem excess_paid (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (L : D.Schedules hx) :
    (∑ i, L.price i * L.excess i) ≤ 2*(metricData hn hc hx unit ht).H D.u := by
  let r : Fin n := ⟨0,by omega⟩
  let w := weights hc hx (shift_ok D) r L.removals
  rw [← L.removal_total hc,← exact_total hc hx (shift_ok D) r L.removals hn unit ht]
  change w.removed ≤ w.sum
  unfold Weights.sum
  linarith only [w.nn0,w.nn1,w.nn2,w.nn3,w.nnint,w.nnroot,w.nngap]

theorem floor_bound (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (L : D.Schedules hx) :
    let m := metricData hn hc hx unit ht
    floorTotal L ≤ 3/2-tourOpt c + (rate*m.H D.u+m.D D.u) := by
  intro m
  obtain ⟨T',hT'⟩ := Bands.exists_greedy (by omega : 1 ≤ n) L.priorityKey
  obtain ⟨W⟩ := L.construct hT'
  have h := LinkReduction.score_bound hn hc unit ht W
  have hp : 0 ≤ (ds:ℝ)/2 := by norm_num [ds,rho,u]
  dsimp only [m,LinkReduction.score,rate] at h ⊢
  linear_combination (credited W) + h +
    (mul_le_mul_of_nonneg_left (excess_paid hn hc unit ht L) hp)

theorem regular_floor (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K₀)
    (tight : 1-(Column.margin:ℝ) < ∑ e ∈ K₀, c e) :
    let m := metricData hn hc hx unit ht
    ∃ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ m.shifts.events ∧
      rate*m.H s+m.D s < 0.0002043-(Column.margin:ℝ) ∧
      (∀ L : (ProjectionBound.band c x s hs).Schedules hx,
        0.0002043 ≤ floorTotal L → DraftTour c x) := by
  intro m
  have hr : 0 ≤ rate := by norm_num [rate,ds,rho,u]
  have hρ : 0 ≤ (Hrho:ℝ) := by norm_num [Hrho,z,rho]
  obtain ⟨s,hs,he,co⟩ := weighted_shift m rate hr
  have heq : (Hrho:ℝ)*(rate*(Column.margin:ℝ)+(u:ℝ)^2/2) <
      0.0002043-(Column.margin:ℝ) := by
    norm_num [Hrho,z,rho,rate,ds,u,Column.margin,lower,upper]
  have hΔ : 1-(∑ e ∈ K₀, c e) ≤ (Column.margin:ℝ) := by linarith only [tight]
  have limit := co.trans (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hΔ hr) le_rfl) hρ) heq)
  refine ⟨s,hs,he,limit,?_⟩
  intro L enough
  have h := floor_bound hn hc unit ht L
  change floorTotal L ≤ 3/2-tourOpt c + (rate*m.H s+m.D s) at h
  obtain ⟨v,w,hw,hw'⟩ := attained hn hc hx
  apply strict_of_uniform hc hx
  rw [unit,mul_one]
  exact ⟨v,w,hw,by unfold uniform; linarith only [hw',enough,h,limit]⟩

theorem mass_floor (L : D.Schedules hx) :
    lowRate * Nsites L ≤ floorTotal L := by
  rw [Nsites,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (D.positive _).le
  unfold floorRate
  split <;> norm_num [lowRate,highRate]

theorem large_list (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (L : D.Schedules hx)
    (clip : let m := metricData hn hc hx unit ht
            rate*m.H D.u + m.D D.u ≤ 0.0002043-(Column.margin:ℝ))
    (mass : 0.002917 ≤ Nsites L) : DraftTour c x := by
  have cost := floor_bound hn hc unit ht L
  have gain := mass_floor L
  unfold lowRate at gain
  dsimp only at cost clip
  obtain ⟨v,w,hw,hw'⟩ := attained hn hc hx
  apply strict_of_uniform hc hx
  rw [unit,mul_one]
  exact ⟨v,w,hw,by unfold uniform; linarith only [hw',gain,cost,mass,clip]⟩

end Reservations.SiteTest
