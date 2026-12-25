import Reservations.PairSkip

/-!
# The positive-part comparison, Section 3
The site price is defined on steps before purchasing any tree. Therefore
the thinning decision and the transfer of its gain are independent of all
ties in the ordered Kruskal construction.
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x}

def least (c : Vec n) (E : Labels n) : ℝ :=
  if h : E.Nonempty then c (E.exists_min_image c h).choose else 0

theorem least_le {E : Labels n} {e} (he : e ∈ E) : least c E ≤ c e := by
  have hn : E.Nonempty := ⟨e,he⟩
  rw [least,dite_eq_left hn]
  exact (E.exists_min_image c hn).choose_spec.2 _ he

theorem least_eq {E : Labels n} {e} (he : e ∈ E) (h : ∀ f ∈ E, c e ≤ c f) : least c E = c e := by
  refine le_antisymm (least_le he) ?_
  have hn : E.Nonempty := ⟨e,he⟩
  rw [least,dite_eq_left hn]
  exact h _ (E.exists_min_image c hn).choose_spec.1

theorem surcharge_bound {a b : ℝ} (ha : 0 < a) (h : b ≤ (Column.mu:ℝ)*a) :
    surcharge a b ≤ ratio := by
  refine div_le_div_of_nonneg_right (max_le ?_ ?_) (by linarith [u_pos])
  · norm_num [Column.ds,Column.rho,Column.u]
  · have hh := (div_le_iff₀ ha).mpr h
    have hds : (Column.ds:ℝ) = (Column.mu:ℝ) - 1 - (Column.u:ℝ) := by
      norm_num [Column.ds,Column.mu,Column.rho,Column.u]
    linarith only [hh,hds]

namespace Region
variable (R : Region d) {s t : Step n}

def value (s : Step n) :=
  R.price * Incidence.sitePrice (Column.u:ℝ) (Column.ds:ℝ) ratio
    (s.trial x).z ((s.trial x).left + (s.trial x).right)
    (surcharge R.price (least c (betweenEdges s.U s.V)))

theorem value_mono (h : s.Available R) (he : t.ends = s.ends)
    (hz : (s.trial x).z ≤ (t.trial x).z) : R.value s ≤ R.value t := by
  obtain ⟨_,_,he',he''⟩ := Step.alt_pair he x
  obtain ⟨e,he⟩ := h.adj.2
  obtain ⟨hm,hf⟩ := mem_inter.mp he
  have hp : 0 < R.price := d.positive _
  have hu : c e ≤ (Column.mu:ℝ)*R.price := by
    rw [price,← d.upper]
    exact (mem_filter.mp hf).2.le
  rw [value,value,he',he'']
  exact mul_le_mul_of_nonneg_left
    (Incidence.price_mono (by linarith [u_pos]) (by norm_num [Column.ds,Column.rho,Column.u])
      (surcharge_bound hp ((least_le hm).trans hu)) hz) hp.le

variable (q : Schedule R R.children)

def Schedule.positive := q.steps.filter fun s => 0 ≤ R.value s

theorem Schedule.positive_subset : q.positive R ⊆ q.steps := filter_subset _ _

theorem Schedule.positive_sum (p : Schedule.Replay q (q.positive R)) :
    (∑ s ∈ q.steps, max 0 (R.value s)) ≤ ∑ s ∈ p.plan.steps, R.value s := by
  have hi : Set.InjOn p.move (q.positive R) := by
    intro s hs t ht he
    exact q.unique_ends (q.positive_subset R hs) (q.positive_subset R ht)
      ((p.ends s hs).symm.trans ((congrArg Step.ends he).trans (p.ends t ht)))
  have hh : (∑ s ∈ q.steps, max 0 (R.value s)) = ∑ s ∈ q.positive R, R.value s := by
    unfold Schedule.positive
    rw [sum_filter]
    refine sum_congr rfl fun s _ => ?_
    split
    · rename_i h
      exact max_eq_right h
    · rename_i h
      exact max_eq_left (le_of_not_ge h)
  rw [hh,p.steps,sum_image hi]
  exact sum_le_sum fun s hs =>
    R.value_mono (q.selected s (q.positive_subset R hs)).toAvailable (p.ends _ hs) (p.rate _ hs)

end Region

namespace Schedules
variable {hx : x ∈ subtourLP n} (P : Schedules d hx) {T K : Labels n}

theorem by_region (f : (R : d.Region) → Region.Step n → ℝ) :
    (∑ i, f (P.site i) (P.step i)) =
      ∑ R, ∑ s ∈ (P.localPlan R).steps, f R s := by
  have hh := P.enum.sum_comp (fun i : P.Site => f i.1 i.2.val)
  rw [Fintype.sum_sigma] at hh
  refine hh.trans (sum_congr rfl fun R _ => ?_)
  exact (sum_subtype (P.localPlan R).steps (fun _ => Iff.rfl) (f R)).symm

variable {P} (Q : Realized P T)

theorem Realized.step_gain (i : Fin P.m) :
    Q.gain i = (P.site i).value (P.step i) := by
  have h : least c (betweenEdges (P.step i).U (P.step i).V) = c (Q.plan.a i) :=
    least_eq ((P.kind_zero (Q.mate i).1).mp (Q.mate i).2.1) (Q.mate i).2.2
  have he : ((P.step i).trial x).left + ((P.step i).trial x).right = P.excess i := by
    change cutSum x (P.U i)-2+(cutSum x (P.V i)-2) = _
    unfold excess
    ring
  rw [Region.value,h,he]
  rfl

theorem Realized.positive_part (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K) :
    TourAt c (3/2 + (Grid.metricData hn hc hx unit hK).D d.u -
      (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u -
      ∑ i, max 0 (Q.gain i)) := by
  let p (R : d.Region) := ((P.localPlan R).thin _ hx ((P.localPlan R).positive_subset R)).some
  let P' : Schedules d hx := ⟨fun R => (p R).plan⟩
  obtain ⟨A,hA⟩ := exists_greedy (by omega : 1 ≤ n) P'.priorityKey
  obtain ⟨B⟩ := P'.construct hA
  have h : (∑ i, max 0 (Q.gain i)) ≤ ∑ i, B.gain i := by
    simp_rw [Q.step_gain,B.step_gain]
    rw [P.by_region (fun R s => max 0 (R.value s)),P'.by_region (fun R s => R.value s)]
    exact sum_le_sum fun R _ => (P.localPlan R).positive_sum R (p R)
  obtain ⟨v,w,hw,he⟩ := B.comparison hn hc unit hK hA
  exact ⟨v,w,hw,he.trans (sub_le_sub_left h _)⟩

theorem both_lists (d : Bands c x) (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (hK : IsKruskal (-c) K) :
    let P := make d hx
    let base := 3/2 + (Grid.metricData hn hc hx unit hK).D d.u -
      (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u
    (∀ R, (P.localPlan R).Full) ∧
    ∃ T, Greedy P.priorityKey T ∧ ∃ Q : Realized P T,
      TourAt c (base - ∑ i, Q.gain i) ∧ TourAt c (base - ∑ i, max 0 (Q.gain i)) := by
  obtain ⟨h,T,hT,Q,hQ⟩ := full_list d hn hc hx unit hK
  exact ⟨h,T,hT,Q,hQ,Q.positive_part hn hc unit hK⟩

end Schedules
end Reservations.Bands
