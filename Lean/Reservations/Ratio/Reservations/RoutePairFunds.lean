import Reservations.RoutePairRate

/-! # Paying for the retained link and the reserve independently -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  {w₀ w₁ : d.Region → Vec n} {P : d.Region → ℝ} {Y : Finset d.Region} {f : d.Region → Dispatch n}
namespace Schedules

open Grid Paths.Search
open Region.Step
variable {s : Region.Step n}

theorem pair_payment (hc : IsMetric c) (hs : s ∈ (L.localPlan R).steps) :
    Bands.least (L.pairTariff R) (betweenEdges s.U s.V) - R.price ≤
      (∑ e ∈ betweenEdges s.U s.V, L.funds e) +
        spreadCost (s.trial x).x * R.price * (1 - (s.trial x).x) := by
  have h := (L.localPlan R).selected _ hs
  have a := h.toAvailable
  let E := betweenEdges s.U s.V
  let p := Bands.least (L.pairTariff R) E - R.price
  have hi : ∀ e ∈ E, Internal R.children e :=
    fun _ he => ⟨_,a.sub a.left,_,a.sub a.right,a.adj.ne,he⟩
  have hs' : E ⊆ owners R := fun _ he => Schedules.owner hc (hi _ he)
  have he (e) (hb : e ∈ E) : p ≤ c e - R.price + L.tax e := by
    dsimp only [p]
    have h' := (least_le (c := L.pairTariff R) hb).trans (L.track_pair hs hb)
    linarith only [h']
  have hu : (s.trial x).x ≤ 1 := by
    linarith only [(h.bounds hx).2.1,(h.admissible hx).2.1]
  have eq : (s.trial x).x = ∑ e ∈ E, x e := a.trial_fields.1
  obtain ⟨b,hb,hb'⟩ := find_label a.adj
  have nonneg : 0 ≤ p :=
    sub_nonneg.mpr (least_lower ⟨b,hb⟩ hi (L.pair_tag _))
  unfold spreadCost
  split
  next hz =>
    have ht := L.fund_full hs' he nonneg (eq ▸ hz)
    rw [← eq,min_eq_right hu] at ht
    exact ht
  have cap : p ≤ ((Column.rho:ℝ)+2*toll)*R.price := by
    have h' := (least_le (c := L.pairTariff R) hb).trans ((L.pair_tag R).low _)
    rw [Grid.mu_eq] at hb'
    dsimp only [p,E]
    linarith only [h',hb']
  rw [eq]
  exact L.fund_weak hs' he cap (eq ▸ hu)

theorem repair_payment (hc : IsMetric c) (hs : s ∈ (L.localPlan R).steps) :
    (Bands.least c (offers s.U s.C) - R.price)*((s.trial x).x+(s.trial x).b) ≤
      ∑ e ∈ offers s.U s.C, L.funds e := by
  have h := (L.localPlan R).selected _ hs
  have a := h.toAvailable
  have hi : ∀ e ∈ offers s.U s.C, Internal R.children e :=
    fun _ he => (a.C_internal s.on_left he).weaken a.sub
  have sub : offers s.U s.C ⊆ owners R := fun _ he => Schedules.owner hc (hi _ he)
  obtain ⟨b,hb,_⟩ := to_cell a s.on_left
  obtain ⟨_,le,ge⟩ := h.admissible hx
  refine (mul_le_mul_of_nonneg_left (le.trans ge) (sub_nonneg.mpr
    (least_label hi ⟨b,hb⟩))).trans (L.fund_linear sub ?_)
  exact fun _ he => le_add_of_le_of_nonneg (sub_le_sub (least_le he) le_rfl) (L.tax_nn _)

theorem quote_paid (hc : IsMetric c) (hs : s ∈ (L.localPlan R).steps) :
    quote R s (L.pairTariff R) + R.price*s.profit x ≤
      2*R.price + ∑ e ∈ picked s, L.funds e := by
  have h := (L.localPlan R).selected _ hs
  have h0 : 0 ≤ R.price := (d.positive _).le
  have a := h.toAvailable
  rw [quote,← max_add_add_right]
  apply max_le
  · have t := mul_le_mul_of_nonneg_left (min_le_left
      ((s.trial x).z - spreadCost (s.trial x).x*(1-(s.trial x).x))
      (2-Region.Step.ceiling-(Column.mu:ℝ)*(s.trial x).b)) h0
    rw [picked,sum_union (picked_disjoint a),profit]
    rw [Incidence.Trial.z] at t ⊢
    linarith only [t,L.pair_payment hc hs,L.repair_payment hc hs]
  have t := mul_le_mul_of_nonneg_left (min_le_right
      ((s.trial x).z - spreadCost (s.trial x).x*(1-(s.trial x).x))
      (2-Region.Step.ceiling-(Column.mu:ℝ)*(s.trial x).b)) h0
  have hn : 0 ≤ ∑ e ∈ picked s, L.funds e :=
    sum_nonneg fun _ he => L.funds_nn hc (mem_filter.mp (Schedules.owner hc
      ((picked_internal a he).weaken a.sub))).1
  rw [profit]
  linarith only [t,hn]

end Schedules

end Reservations.Bands
