import Reservations.PairLayers

/-!
# The integrated high-link count in compressed costs
The exceptional interval is absorbed by the actual reservation premium.
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1400000

variable {n : ℕ} {c x : Vec n} (d : Bands c x) {a b : ℝ} {i : ℤ}

def surcharge (a b : ℝ) :=
  max 0 (b/a-1-(Column.u:ℝ)) / (1+(Column.u:ℝ))

theorem adjusted_edge (h : d.s i ≤ b) (h' : b < d.s (i+1)) :
    d.adjusted b = (1+(Column.u:ℝ))*d.s i*(1+surcharge (d.s i) b) := by
  have hpos := d.positive i
  have hu : 0 < 1+(Column.u:ℝ) := by linarith [u_pos]
  rw [d.adjusted_eq,d.base_eq h h',surcharge]
  rcases le_total b ((1+(Column.u:ℝ))*d.s i) with he|he
  · have hh := (div_le_iff₀ hpos).mpr he
    rw [max_eq_right he,max_eq_left (by linarith only [hh] : b/d.s i-1-(Column.u:ℝ) ≤ 0)]
    ring
  · have hh := (le_div_iff₀ hpos).mpr he
    rw [max_eq_left he,max_eq_right (by linarith only [hh] : 0 ≤ b/d.s i-1-(Column.u:ℝ))]
    field_simp
    ring

theorem compress_tail (h : d.s i ≤ b) (h' : b < d.s (i+1)) :
    d.compress (d.s (i+1)) - d.compress b =
    (1+(Column.u:ℝ))*d.s i*(ratio-surcharge (d.s i) b) := by
  have hu : 0 < 1+(Column.u:ℝ) := by linarith [u_pos]
  rw [d.compress_at,d.upper,d.compress_edge h h',d.adjusted_edge h h',← top_eq,ratio]
  have heq : (Column.mu:ℝ) = 1+(Column.u:ℝ)+(Column.ds:ℝ) := by
    norm_num [Column.mu,Column.ds,Column.rho,Column.u]
  generalize surcharge (d.s i) b = z
  rw [heq]
  field_simp
  ring

theorem compress_min (h : d.s i ≤ a) (h' : a < d.s (i+1))
    (g : d.s i ≤ b) (g' : b < d.s (i+1)) :
    d.compress (min a b) =
      min (d.adjusted a) (d.adjusted b) - (Column.u:ℝ)*(d.s i/(1-1/(Column.mu:ℝ))) := by
  rcases le_total a b with hl|hl
  · rw [min_eq_left hl,min_eq_left (d.adjusted_mono ((d.positive _).le.trans h) hl)]
    exact d.compress_edge h h'
  · rw [min_eq_right hl,min_eq_right (d.adjusted_mono ((d.positive _).le.trans g) hl)]
    exact d.compress_edge g g'

namespace Schedules.Realized
variable {d} {hx : x ∈ subtourLP n} {P : Schedules d hx} {T : Labels n} (Q : Realized P T)
  {w : ℝ → ℝ}

def pairPrice (i : Fin P.m) := surcharge (P.price i) (c (Q.plan.a i))
def extra (i : Fin P.m) := max 0 (min (d.adjusted (c (Q.plan.a i))) (d.adjusted (c (Q.plan.b i))) -
    d.adjusted (c (Q.plan.alt i)))
def debit (i : Fin P.m) :=
  (Column.ds:ℝ) * P.price i * (1+2*(P.trial i).z+P.excess i/2) + Q.extra i -
    (1+(Column.u:ℝ))*P.price i*(P.trial i).z*(ratio-Q.pairPrice i)

theorem prices (i : Fin P.m) :
    (d.s (P.site i).level ≤ c (Q.plan.a i) ∧ c (Q.plan.a i) < d.s ((P.site i).level+1)) ∧
    (d.s (P.site i).level ≤ c (Q.plan.b i) ∧ c (Q.plan.b i) < d.s ((P.site i).level+1)) ∧
    (d.s (P.site i).level ≤ c (Q.plan.alt i) ∧ c (Q.plan.alt i) < d.s ((P.site i).level+1)) :=
  ⟨d.band_eq.mp (P.stage_spec (Q.mate i).1).1.1,
    d.band_eq.mp (P.stage_spec (Q.second i).1).1.1,
    (P.U_cell i).price (P.avail i).leftC (Q.repair i).1,(Q.repair i).2.1⟩

theorem covered (i : Fin P.m) :
    Q.extra i ≤ Incidence.premium ((1+(Column.u:ℝ))*P.price i) (Q.plan.rate x i)
      (d.adjusted (c (Q.plan.alt i))) (d.adjusted (c (Q.plan.a i))) (d.adjusted (c (Q.plan.b i))) := by
  have hh {b : ℝ} (h : d.s (P.site i).level ≤ b ∧ b < d.s ((P.site i).level+1)) :
      (1+(Column.u:ℝ))*P.price i ≤ d.adjusted b := by
    rw [d.adjusted_eq,d.base_eq h.1 h.2]
    exact le_max_right _ _
  obtain ⟨ha,hb,hp⟩ := Q.prices i
  rw [Q.rate]
  exact Incidence.premium_lower (P.nonnegative i).1 (hh ha) (hh hb) (hh hp)

theorem integrate_site (hs : ∀ s ∈ P.points,
    (∑ t ∈ P.points, if t ≤ s then w t else 0) = d.compress s) (i : Fin P.m) :
    (∑ t ∈ P.points, w t * (if i ∈ P.active t then Q.charge t i else 0)) = Q.debit i := by
  obtain ⟨ha,hb,hp⟩ := Q.prices i
  have hl : d.s (P.site i).level ∈ P.points :=
    mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem P.price (mem_univ i)))))
  have hr : d.s ((P.site i).level+1) ∈ P.points :=
    mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ i)))
  have hA : c (Q.plan.a i) ∈ P.points :=
    P.edge_point (mem_filter.mpr ⟨mem_univ _,Q.plan.no_loop i (.inl rfl)⟩)
  have hB : c (Q.plan.b i) ∈ P.points :=
    P.edge_point (mem_filter.mpr ⟨mem_univ _,Q.plan.no_loop i (.inr (.inl rfl))⟩)
  have hP : c (Q.plan.alt i) ∈ P.points :=
    P.edge_point (mem_filter.mpr ⟨mem_univ _,Q.plan.no_loop i (.inr (.inr rfl))⟩)
  simp only [active,mem_filter,mem_univ,true_and,price,← d.succ,charge]
  rw [d.layer_charge hs _ _ hl hr hA hB hP (d.positive _).le
    ⟨ha.1,ha.2.le⟩ ⟨hb.1,hb.2.le⟩ ⟨hp.1,hp.2.le⟩,
    d.compress_width,d.compress_min ha.1 ha.2 hb.1 hb.2,d.compress_edge hp.1 hp.2,
    sub_sub_sub_cancel_right,d.compress_tail ha.1 ha.2]
  unfold debit pairPrice extra price
  ring

theorem integrated (hc : IsMetric c) (hT : Greedy P.priorityKey T) :
    (∑ e ∈ T, d.compress (c e)) ≤ lpCost (fun e => d.compress (c e)) x + ∑ i, Q.debit i := by
  obtain ⟨w,hw,h0,hs⟩ := d.weights _ (P.nonneg_points hc)
  have htree := d.layer_exchange (c := c) hs
    (fun _ h => P.edge_point (subset_edgeFinset_of_isSpanningTree hT.tree h)) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at htree
  have hlp := d.layer_exchange (c := c) hs (fun _ h => P.edge_point h) x
  have hh (t : ℝ) (ht : t ∈ P.points) :
      w t * (T.filter (fun e => t ≤ c e)).card ≤
      w t * ((∑ e ∈ levelSet c t, x e) + ∑ i ∈ P.active t, Q.charge t i) := by
    by_cases hp : 0 < t
    · exact mul_le_mul_of_nonneg_left (Q.high_count hT hp) (hw t ht)
    · simp only [h0 _ ht (le_of_not_gt hp),zero_mul,le_refl]
  have h := sum_le_sum hh
  simp only [mul_add,sum_add_distrib,levelSet] at h
  rw [htree,hlp] at h
  have hsite : (∑ t ∈ P.points, w t * ∑ i ∈ P.active t, Q.charge t i) = ∑ i, Q.debit i := by
    simp_rw [← Q.integrate_site hs]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sum]
    congr 1
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hsite] at h
  exact h

end Schedules.Realized
end Reservations.Bands
