import RecursiveTSP.GridTotals
import RecursiveTSP.Reduction

/-!
# Building a grid plan from local removal and block data

The merge indices are in bijection with *all* actual mergers at the chosen
shift. Each site belongs to one such region. Discarded, surviving and removed
child excess is checked locally. The selected pairs are specified as grid cells,
with no separate sibling or price-floor assumption.
-/

noncomputable section
namespace RecursiveTSP
open TSPGap Finset Price
variable {n : ℕ} {c x y : Sym2 (Fin n) → ℝ}

/-- Accounting data before any of the geometric-grid bounds are invoked.
The structural inputs here include the removal decisions, their allocation
to regions, and the post-removal block estimates of `Price.Merge`. -/
structure GridAccounts (c x : Sym2 (Fin n) → ℝ) (T : Labels n) (d : Grid c x)
    (hx : x ∈ subtourLP n) (r : Fin n) where
  family : Finset (Labels n)
  level : Labels n → ℤ
  chosen : ∀ h ∈ family, ∃ A B, d.Selected r (level h) A B ∧ h = betweenEdges A B
  data : Accounts (lpCost c x) ((d.marking r family level chosen).bundles hx).floors
  e : Fin data.n ≃ d.Region
  price : ∀ i, (data.u i).s = d.s (e i).level
  mst : ∀ i, (data.u i).mst = ∑ f ∈ (e i).buys T, c f
  equality : ∀ i, (data.u i).e = cutSum x (e i).P - 2
  root : ∀ i, (data.u i).root = if r ∈ (e i).P then 1 else 0
  gridCost : data.H = d.H
  layerCost : data.S₀ = ∑ i ∈ d.layers T, d.s i
  high : data.Mplus = 2 * ∑ R : d.Region, R.price * R.highMass
  upperCharge : data.G = ∑ R : d.Region, R.price * R.upperCharge r
  site : Fin data.m → Fin data.n
  site_price : ∀ j, (data.p j).s = (data.u (site j)).s
  discarded : Fin data.n → ℝ
  disc : data.Edis = ∑ i, (data.u i).s * discarded i
  local_excess : ∀ i, (data.u i).E₀ + (data.u i).E₁ +
      (∑ j ∈ univ.filter (fun j => site j = i), (data.p j).e) + discarded i ≤
    (e i).lowerExcess

namespace GridAccounts
variable {T : Labels n} {d : Grid c x} {hx : x ∈ subtourLP n} {r : Fin n}
  (a : GridAccounts c x T d hx r)

def marks : Marking c x r := d.marking r a.family a.level a.chosen

theorem treeCost (hc : IsMetric c) (hT : IsKruskal (-c) T) :
    (∑ i, (a.data.u i).mst) = ∑ f ∈ T, c f := by
  rw [← Grid.Region.total_cost (d := d) hT hc.nonneg]
  exact Fintype.sum_equiv a.e _ _ a.mst

theorem site_sum : (∑ j, (a.data.p j).s * (a.data.p j).e) =
    ∑ i, (a.data.u i).s *
      ∑ j ∈ univ.filter (fun j => a.site j = i), (a.data.p j).e := by
  rw [← sum_fiberwise univ a.site (fun j => (a.data.p j).s * (a.data.p j).e)]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl (fun j hj => by rw [a.site_price, (mem_filter.mp hj).2])

theorem child_budget :
    total a.data.u Merge.E₀ + total a.data.u Merge.E₁ +
    (∑ j, (a.data.p j).s * (a.data.p j).e) + a.data.Edis ≤
    ∑ R : d.Region, R.price * R.lowerExcess := by
  rw [a.site_sum, a.disc]
  unfold total
  simp only [← sum_add_distrib]
  refine le_trans ?_ (Fintype.sum_equiv a.e
      (fun i => (a.data.u i).s * (a.e i).lowerExcess)
      (fun R => R.price * R.lowerExcess) (fun i => by rw [a.price]; rfl)).le
  refine sum_le_sum (fun i _ => ?_)
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (a.local_excess i) (a.data.u i).hs

theorem lower (hT : IsKruskal (-c) T) :
    total a.data.u Merge.E₀ + total a.data.u Merge.E₁ +
    (∑ j, (a.data.p j).s * (a.data.p j).e) + a.data.Edis + a.data.Mplus + 2*a.data.S₀ ≤
    (∑ i ∈ d.layers T, d.s i * (2*d.overMass i + d.excess i)) + 2*(∑ i ∈ d.layers T, d.s i) := by
  rw [a.layerCost, a.high]
  have h := Grid.total_lowerExcess (d := d) hx hT
  have h' := Grid.total_highMass (d := d) hx hT
  have hsplit : (∑ i ∈ d.layers T, d.s i * (2*d.overMass i + d.excess i)) =
      2*(∑ i ∈ d.layers T, d.s i * d.overMass i) + ∑ i ∈ d.layers T, d.s i * d.excess i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsplit]
  linarith only [a.child_budget,h,h']

theorem upper (hT : IsKruskal (-c) T) :
    a.data.G + a.data.Mplus ≤ ∑ i ∈ d.layers T, d.s i * (d.cut r (i+1) + 2*d.overMass i) := by
  rw [a.upperCharge, a.high]
  refine le_trans (add_le_add (Grid.total_upperCharge hx hT r)
    (mul_le_mul_of_nonneg_left (Grid.total_highMass hx hT) (by norm_num : (0:ℝ) ≤ 2))) ?_
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

/-- Combine the geometric grid, the block accounting and the two deletion plans. -/
def toPlan (hc : IsMetric c) (hT : IsKruskal (-c) T) (μ : TreeDist n y)
    (exterior : ∀ T', μ.prob T' ≠ 0 → ExteriorPlan c x T')
    (score : total a.data.u Merge.q ≤ ExteriorPlan.meanScore μ exterior)
    (removal : Pricing.ForestPlan c x a.data.p) : GridPlan c x T d μ hx r where
  marks := a.marks
  data := a.data
  levels := d.layers T
  treeCost := a.treeCost hc hT
  gridCost := a.gridCost
  lower := a.lower hT
  upper := a.upper hT
  exterior := exterior
  score := score
  removal := removal

end GridAccounts
end RecursiveTSP
