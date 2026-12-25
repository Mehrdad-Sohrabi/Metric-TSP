/-
Adapted from PairPrefix in this project and the earlier ordered low forest
proof in [GST26a] (`GSTmetric`), RecursiveTSP, commit 70eaf8c0, Apache-2.0. Keep the extra component
contribution while summing charges over the endpoints.
-/
import Reservations.GapIntegral
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    (P : Schedules d hx) {T : Labels n} {t : ℝ}

theorem endpoint_clear (hT : Greedy P.priorityKey T) (ht : 0 < t) (r : Fin n) :
    (∑ e ∈ withinCells (T ∩ P.lowPrefix t), x e) +
      (∑ i ∈ P.active t, P.excess i) / 2 +
       P.clearPrice t/2 ≤ (T ∩ P.lowPrefix t).card + 1 := by
  let u (i : Fin P.m) := P.atCell T t (P.U_cell i).nonempty
  let v (i : Fin P.m) := P.atCell T t (P.V_cell i).nonempty
  have h₁ (i : Fin P.m) (hi : i ∈ P.active t) : compVerts (u i) = P.U i :=
    P.prefix_cell hT ht hi (P.U_cell i) subset_union_left
  have h₂ (i : Fin P.m) (hi : i ∈ P.active t) : compVerts (v i) = P.V i :=
    P.prefix_cell hT ht hi (P.V_cell i) subset_union_right


  let R := T ∩ P.lowPrefix t
  have edges : R ⊆ edgeFinset n := inter_subset_left.trans (subset_edgeFinset_of_isSpanningTree hT.tree)
  have acyclic : (edgeGraph R).IsAcyclic :=
    isAcyclic_of_subset inter_subset_left (isAcyclic_edgeGraph_of_isSpanningTree hT.tree)
  have separate (i) (hi : i ∈ P.active t) : u i ≠ v i :=
    fun h => (P.avail i).adj.ne ((h₁ i hi).symm.trans ((congrArg compVerts h).trans (h₂ i hi)))
  let F := fun i => ({u i, v i} : Finset (edgeGraph R).ConnectedComponent)
  let D := fun j : (edgeGraph R).ConnectedComponent => cellCharge x r (compVerts j)
  have hsum : (∑ i ∈ P.active t, P.excess i) ≤ ∑ j ∈ (P.active t).biUnion F, D j := by
    calc
      _ ≤ ∑ i ∈ P.active t, ∑ j ∈ F i, D j := by
        refine sum_le_sum fun i hi => ?_
        rw [excess]
        unfold F D
        rw [sum_pair (separate i hi), h₁ i hi, h₂ i hi]
        unfold cellCharge
        split_ifs <;> linarith
      _ = ∑ j ∈ (P.active t).biUnion F, D j := (sum_biUnion (P.endpoint_disjoint h₁ h₂)).symm
  have more := P.prices_and_endpoints hT ht h₁ h₂ r
  change (∑ j ∈ (P.active t).biUnion F, D j) +
       P.clearPrice t ≤ ∑ j, D j at more
  have total := le_trans (add_le_add hsum le_rfl) more
  have hrank := congrArg (Nat.cast : ℕ → ℝ) (card_add_numComp_of_isAcyclic edges acyclic)
  rw [Nat.cast_add] at hrank
  unfold D at total
  linarith only [hrank, total, sum_cellCharge hx r R]


theorem threshold_clear (hT : Greedy P.priorityKey T) (ht : 0 < t)
    (charge : Fin P.m → ℝ) (h : ∀ i ∈ P.active t,
      (∑ e ∈ P.billing t i, x e) ≤ (P.bought T t i).card + P.excess i / 2 + charge i) :
    ((T.filter fun e => t ≤ c e).card : ℝ) +
      P.clearPrice t/2 ≤ (∑ e ∈ levelSet c t, x e) +
      ∑ i ∈ P.active t, charge i := by
  let r := Classical.choice hT.tree.2.2.nonempty
  have h1 := (mass_sub hx (P.prefix_cover hT ht)).trans
    ((union_mass hx _ _).trans (add_le_add_right (many_mass hx _ _) _))
  have h2 := sum_le_sum h
  rw [sum_add_distrib, sum_add_distrib, ← sum_div] at h2
  have h3 := P.endpoint_clear hT ht r
  have hp := P.purchased T t
  have hc := card_filter_add_card_filter_not (s := T) (fun e => c e < t)
  have heq : T.filter (fun e => ¬ c e < t) = T.filter (fun e => t ≤ c e) := by
    exact filter_congr fun _ _ => not_lt
  rw [heq] at hc
  have hs := hT.tree.2.1
  have hn := Fin.pos r
  have hp' : ((T ∩ P.lowPrefix t).card : ℝ) +
      (∑ i ∈ P.active t, ((P.bought T t i).card : ℝ)) + 1 +
      ((T.filter fun e => t ≤ c e).card : ℝ) ≤ n := by
    exact_mod_cast (by omega :
      (T ∩ P.lowPrefix t).card + (∑ i ∈ P.active t, (P.bought T t i).card) + 1 +
        (T.filter fun e => t ≤ c e).card ≤ n)
  rw [high_eq, sum_sdiff_eq_sub (low_subset c t), sum_edgeFinset_eq hx]
  linarith only [h1,h2,h3,hp']


namespace Realized
variable (Q : Realized P T)

theorem high_count_clear (hT : Greedy P.priorityKey T) (ht : 0 < t) :
    ((T.filter fun e => t ≤ c e).card : ℝ) +
      P.clearPrice t/2 ≤
    (∑ e ∈ levelSet c t, x e) + ∑ i ∈ P.active t, Q.charge t i :=
  P.threshold_clear hT ht _ fun i _ => Q.local_bill hT t i

end Realized
end Reservations.Bands.Schedules
