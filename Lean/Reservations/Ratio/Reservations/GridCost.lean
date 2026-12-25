import Reservations.GridList
import Reservations.ExteriorCost

/-!
# Charging the exterior comparison to the original shifted grid

Physical above-interval labels are assigned to disjoint merger cells.
Their regional price agrees with the price of the first grid merger
of their two endpoints. The total allowance is therefore bounded by
the same missing mass that occurs in the grid inequalities.
-/
noncomputable section
namespace Reservations.Bands
open Finset TSPGap RecursiveTSP.Pricing
open Exterior.Exchange Exterior.Trees
open scoped Classical
set_option maxHeartbeats 1600000

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {R : Region d} {A B : Piece (n+1)} {lam δ : ℝ}

theorem merge_crosses {e : Label (n+1)} (he : e ∈ mergeLabels d.nodes R.P) :
    ∃ A ∈ R.children, ∃ B ∈ R.children, A ≠ B ∧ e ∈ betweenEdges A B := by
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨hi,hmin⟩ := mem_filter.mp he
    obtain ⟨ne,h1,h2⟩ := mem_internalEdges_pair.mp hi
    obtain ⟨A,ha,hia⟩ := R.children_cover h1
    obtain ⟨B,hb,hjb⟩ := R.children_cover h2
    refine ⟨A,ha,B,hb,?_,mem_betweenEdges_pair.mpr (.inl ⟨hia,hjb⟩)⟩
    intro eq
    subst B
    obtain ⟨hc,sub⟩ := R.mem_children.mp ha
    have lt : A ⊂ R.P :=
      Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => R.not_lower le_rfl (e ▸ hc)⟩
    exact hmin A (node_child R ha) lt (mem_internalEdges_pair.mpr ⟨ne,hia,hjb⟩)

namespace Schedules
variable (H : Schedules d hx)

theorem above_incident (hc : IsMetric c) (R : Region d) {e : Label (n+1)}
    (he : e ∈ H.regionList.above R.P) :
    e ∈ Grid.owners R ∧ R.price * x e = Grid.latePay d e := by
  obtain ⟨hm,hcst⟩ := mem_filter.mp he
  obtain ⟨A,ha,B,hb,ne,hab⟩ := merge_crosses (R := R) hm
  have hprice : (1+(Column.rho:ℝ))*R.price ≤ c e := by
    rw [← H.region_price R]
    exact hcst
  have he' : e ∉ d.F (R.level+1) := by
    intro h
    have lt := (mem_filter.mp h).2
    change c e < d.s (R.level+1) at lt
    rw [d.succ] at lt
    have hh : 1.07248769684326 = 1+(Column.rho:ℝ) := by norm_num [Column.rho]
    rw [hh] at lt
    exact lt.not_ge hprice
  have he'' : e ∈ R.children.biUnion (Grid.links R A) := by
    refine mem_biUnion.mpr ⟨B,hb,?_⟩
    rw [Grid.links,ite_eq_right ne]
    exact mem_sdiff.mpr ⟨hab,he'⟩
  have h := Grid.incident hc ha he''
  exact ⟨(mem_inter.mp h.1).1,h.2⟩

theorem above_region (hc : IsMetric c) (R : Region d) :
    R.price * H.regionList.heavyMass R.P ≤ ∑ e ∈ Grid.owners R, Grid.latePay d e := by
  have sub : H.regionList.above R.P ⊆ Grid.owners R :=
    fun _ he => (H.above_incident hc R he).1
  rw [RegionList.heavyMass,mul_sum]
  refine le_trans (sum_congr rfl (fun e he => (H.above_incident hc R he).2)).le ?_
  exact sum_le_sum_of_subset_of_nonneg sub fun e he _ =>
    Grid.latePay_nn hc hx (mem_filter.mp he).1

theorem above_total (hc : IsMetric c) :
    H.regionList.totalHeavy ≤ Grid.missingMass c x d.u := by
  let f := fun R : Region d => R.price * H.regionList.heavyMass R.P
  have eq (P) : H.regionList.price P * H.regionList.heavyMass P = d.atNode f P := by
    by_cases h : ∃ R : Region d, R.P = P
    · obtain ⟨R,rfl⟩ := h; rw [atNode_eq,H.region_price]
    · change d.atNode Region.price P * _ = _
      simp [atNode,h]
  rw [RegionList.totalHeavy,sum_congr rfl (fun P _ => eq P),atNode_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum (s := univ)
    (fun R _ => H.above_region hc R)) ?_) (by norm_num)
  rw [← sum_biUnion Grid.separated_owners]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun e he _ => Grid.latePay_nn hc hx he)
  intro e he
  obtain ⟨R,_,he⟩ := mem_biUnion.mp he
  exact (mem_filter.mp he).1

theorem grid_cost (hn : 2 ≤ n) (hc : IsMetric c) (hl : 0 ≤ lam)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (z : Region d → ℝ)
    (hrow : ∀ R, H.regionList.Row hx hl δ μ R.P (z R)) :
    TourAt c (3/2 * lpCost c x - (∑ R, z R) + δ*lam*Grid.missingMass c x d.u/42) := by
  have rows (P) (_ : P ∈ d.nodes) : H.regionList.Row hx hl δ μ P (d.atNode z P) := by
    by_cases h : ∃ R : Region d, R.P = P
    · obtain ⟨R,rfl⟩ := h
      rw [atNode_eq]
      exact hrow R
    · exact .inl (by simp [atNode,h])
  have hr : H.regionList.ρ ≤ 0.073 := by
    change (Column.rho:ℝ) ≤ _
    norm_num [Column.rho]
  have h := H.regionList.ext_cost hx hl hn hc hd hd' hr
    (fun Q _ => H.price_nonneg Q) μ hμ (d.atNode z) rows
  rw [atNode_sum] at h
  exact h.mono (add_le_add_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (H.above_total hc)
      (mul_nonneg hd hl)) (by norm_num)) _)

end Schedules
end Reservations.Bands
