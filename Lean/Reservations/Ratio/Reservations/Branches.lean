import Reservations.Pricing
import Reservations.Accounting
import RecursiveTSP.Threshold

/-!
# Unconditional branches
A threshold gap can pay for the entire improvement. This includes arbitrary
numbers of cities if the Kruskal tree has at most 9955 positive edges.
-/
noncomputable section
namespace Reservations
open Finset TSPGap RecursiveTSP RecursiveTSP.Price
variable {n : ℕ} {c x : Vec n}

def uniform : ℝ := 3/2 - (Column.margin:ℝ)
/-- The approximation factor in Theorem 1.1 (`thm:main`), written as an exact rational. -/
def advertised : ℝ := 1499899562692/1000000000000

theorem uniform_lt : uniform < advertised := by
  have h := (Rat.cast_lt (K := ℝ)).mpr
    (by decide +kernel : (3:ℚ)/2 - Column.margin < 1499899562692/1000000000000)
  push_cast at h
  exact h

theorem uniform_pos : 0 < uniform := by
  have h := (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel : (0:ℚ) < 3/2 - Column.margin)
  push_cast at h
  exact h

theorem margin_small : (Column.margin:ℝ)*9956 < 1 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel : Column.margin*9956 < 1)
  push_cast at h
  exact h

theorem lp_nn (hc : IsMetric c) (hx : x ∈ subtourLP n) : 0 ≤ lpCost c x :=
  sum_nonneg fun e _ => mul_nonneg (hc.nonneg e) (hx.1 e)

theorem TourAt.mono {a b : ℝ} (h : TourAt c a) (hab : a ≤ b) : TourAt c b := by
  obtain ⟨v,w,hw,hle⟩ := h
  exact ⟨v,w,hw,hle.trans hab⟩

/-- The tour conclusion of Theorem 1.1 (`thm:main`) for a fixed cost vector and
subtour point. The caller supplies feasibility for (1.1) (`eq:lp`). The inequality
is strict when the point has positive cost. This predicate concerns existence only. -/
def DraftTour (c x : Vec n) : Prop :=
  ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v), w.IsHamiltonianCycle ∧
    tourCost c w ≤ advertised * lpCost c x ∧
    (0 < lpCost c x → tourCost c w < advertised * lpCost c x)

theorem strict_of_uniform (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (h : TourAt c (uniform * lpCost c x)) : DraftTour c x := by
  obtain ⟨v,w,hw,b⟩ := h
  exact ⟨v,w,hw,b.trans (mul_le_mul_of_nonneg_right uniform_lt.le (lp_nn hc hx)),
    fun hp => b.trans_lt (mul_lt_mul_of_pos_right uniform_lt hp)⟩

theorem cheap (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {T : Finset (Label n)} (ht : IsSpanningTree n T)
    (save : (∑ e ∈ T, c e) + (Column.margin:ℝ) * lpCost c x ≤ lpCost c x) :
    TourAt c (uniform * lpCost c x) := by
  obtain ⟨v,w,hw,b⟩ := tour_of_tree hn hc hx ht
  exact ⟨v,w,hw,by unfold uniform; linarith⟩

theorem zero_cost (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hz : lpCost c x = 0) : TourAt c (uniform * lpCost c x) := by
  obtain ⟨v,w,hw,b⟩ := finite_bound hn hc hx
  exact ⟨v,w,hw, by simpa only [hz, mul_zero] using b⟩

theorem small_uniform (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (size : n ≤ 9956) : TourAt c (uniform * lpCost c x) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : (n:ℝ) ≤ 9956 := by exact_mod_cast size
  have hp : (0:ℝ) ≤ Column.margin := by
    exact_mod_cast (Column.division.1.trans Column.division.2.1).le
  have h : (Column.margin:ℝ) ≤ 1/(n:ℝ) :=
    (le_div_iff₀ hn').mpr ((mul_le_mul_of_nonneg_left hs hp).trans margin_small.le)
  exact TourAt.mono (finite_bound hn hc hx)
    (mul_le_mul_of_nonneg_right (sub_le_sub_left h _) (lp_nn hc hx))

theorem small_tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (size : n ≤ 9956) : DraftTour c x :=
  strict_of_uniform hc hx (small_uniform hn hc hx size)

theorem disconnected_tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {u v : Fin n}
    (hd : ¬ (edgeGraph (low c ((Column.margin:ℝ) * lpCost c x))).Reachable u v) :
    DraftTour c x := by
  obtain ⟨T,ht⟩ := exists_isKruskal (by omega : 2 ≤ n) (-c)
  have hp : (0:ℝ) ≤ Column.margin := by
    exact_mod_cast (Column.division.1.trans Column.division.2.1).le
  exact strict_of_uniform hc hx (cheap hn hc hx ht.1
    (bottleneck_saving ht hc.nonneg hx (mul_nonneg hp (lp_nn hc hx)) hd))

/-- One unit of slack appears up to the price of every selected edge.
Summing over positive tree edges removes any dependence on free vertices. -/
theorem sparse_uniform (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {T : Finset (Label n)} (ht : IsKruskal (-c) T)
    (hs : (T.filter fun e => 0 < c e).card ≤ 9955) :
    TourAt c (uniform * lpCost c x) := by
  let U := T.filter fun e => 0 < c e
  let Δ := lpCost c x - ∑ e ∈ T, c e
  have ub (e) (he : e ∈ T) : c e ≤ Δ := by
    have b := mst_edge_bound ht hc.nonneg hx he
    unfold Δ
    linarith
  have eq : ∑ e ∈ U, c e = ∑ e ∈ T, c e := by
    refine Finset.sum_subset (filter_subset _ _) ?_
    intro e he he'
    exact le_antisymm (le_of_not_gt fun h => he' (mem_filter.mpr ⟨he,h⟩)) (hc.nonneg e)
  have s : (∑ e ∈ T, c e) ≤ (U.card:ℝ)*Δ := by
    rw [← eq, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun e he => ub e (mem_filter.mp he).1
  have nn : 0 ≤ Δ := by
    obtain ⟨e,he⟩ : T.Nonempty := card_pos.mp (by rw [ht.1.2.1]; omega)
    exact (hc.nonneg e).trans (ub e he)
  have card : (U.card:ℝ) ≤ 9955 := by exact_mod_cast hs
  have hl : lpCost c x ≤ 9956*Δ := by
    have s' := s.trans (mul_le_mul_of_nonneg_right card nn)
    unfold Δ at *
    linarith
  have h := mul_le_mul_of_nonneg_right margin_small.le (lp_nn hc hx)
  apply cheap hn hc hx ht.1
  unfold Δ at hl
  linarith

theorem sparse_tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {T : Finset (Label n)} (ht : IsKruskal (-c) T)
    (hs : (T.filter fun e => 0 < c e).card ≤ 9955) : DraftTour c x :=
  strict_of_uniform hc hx (sparse_uniform hn hc hx ht hs)

end Reservations
