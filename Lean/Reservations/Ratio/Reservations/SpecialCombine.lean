import Reservations.SpecialRules

/-!
# Combining the purchases of several special walls

* `advance_union`: advance vectors for finitely many walls, each covering its own rows within its
  own budget, add up to one vector covering all these rows within the sum of the budgets.
* `Special.cand_of_sides`: at a row of the node of a special wall whose inner set contains the
  first direction's opposite cell and whose outer set misses the second's, the special wall's
  auxiliary column is an entering column (the input `cand` of `paperSpecialFlows_walls` for rules
  (i) and (ii)).
* `Special.col_cost_parent`: when both directions of a special wall carry the price `s⁺` of the
  wall's parent and the arm labels cost at most `μ s⁺`, the auxiliary column costs at most
  `2Js⁺`, the base price of rule (ii).
-/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical

/-- Advance vectors of finitely many walls, each with its own covered rows and budget, add up. -/
theorem advance_union {ρ κ T : Type} [Fintype κ] [Fintype T] (M : ρ → κ → ℝ)
    (hM : ∀ r j, 0 ≤ M r j) (cost : κ → ℝ) (base : ρ → ℝ) (R : T → Set ρ) (bound : T → ℝ)
    (h : ∀ t, ∃ v : κ → ℝ, 0 ≤ v ∧ (∀ r ∈ R t, 1 ≤ base r + ∑ j, M r j * v j) ∧
      ∑ j, cost j * v j ≤ bound t) :
    ∃ v : κ → ℝ, 0 ≤ v ∧ (∀ t, ∀ r ∈ R t, 1 ≤ base r + ∑ j, M r j * v j) ∧
      ∑ j, cost j * v j ≤ ∑ t, bound t := by
  choose v vnn cover cost_le using h
  obtain ⟨tot_nn,tot_cover,tot_cost⟩ := advance_sum M hM cost univ v (fun t _ => vnn t) base R
    (fun t _ => cover t)
  refine ⟨fun j => ∑ t, v t j,tot_nn,fun t r hr => tot_cover t (mem_univ t) r hr,?_⟩
  rw [tot_cost]
  exact sum_le_sum fun t _ => cost_le t

variable {n : ℕ} {I P C Aux : Type} [PartialOrder P] [Fintype P] {V : P → Type}
  {H : Cells (Cities n) V} {F : Offer n I P C} {D : Diagram F H}

/-- An entering column at a row of a special wall's node: the inner set contains the first
direction's opposite cell and the outer set misses the second's. -/
theorem Special.cand_of_sides (sps : Aux → Special D) (c : Edge n → ℝ)
    {S : ∀ q, Finset (Test (V q))} (r : Rows S) (a : Aux) (hq : r.fst = (sps a).q)
    (hin : ∀ u ∈ D.region ((sps a).dir false).1 (!((sps a).dir false).2), u ∈ inner H r)
    (hout : ∀ u ∈ D.region ((sps a).dir true).1 (!((sps a).dir true).2), u ∉ outer H r)
    {price : ℝ} (hc : Diagram.costs (F.withAux fun a => (sps a).col c) c (.inr a) ≤ price) :
    ∃ j, incidence S ((F.withAux fun a => (sps a).col c).arcs H)
        (F.withAux fun a => (sps a).col c).target (.inl r) j = 1 ∧
      Diagram.costs (F.withAux fun a => (sps a).col c) c j ≤ price := by
  obtain ⟨q,X⟩ := r
  exact ⟨.inr a,Special.enters_family sps c a X hq hin hout,hc⟩

/-- Both directions at the parent's price `s⁺`: the auxiliary column costs at most `2Js⁺`. -/
theorem Special.col_cost_parent (sps : Aux → Special D) (c : Edge n → ℝ) (a : Aux) (s : I → ℝ)
    (sP : ℝ) (parent : ∀ b, s ((sps a).dir b).1 = sP)
    (cheap : ∀ b v, c s(((sps a).arm b v).1,((sps a).arm b v).2) ≤ (Column.mu:ℝ) * sP) :
    Diagram.costs (F.withAux fun a => (sps a).col c) c (.inr a) ≤ 2 * (Column.J:ℝ) * sP := by
  have h := Special.col_cost_le sps c a s (fun b v => by rw [parent b]; exact cheap b v)
  rw [parent false,parent true] at h
  linarith

end Reservations.Purchase.Offer
