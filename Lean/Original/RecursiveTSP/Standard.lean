import RecursiveTSP.Main
import RecursiveTSP.Attainment
import RecursiveTSP.Nonempty

/-!
# The box-constrained formulation

This file expresses the result directly with the usual compact subtour
polytope. It also provides a statement using only Mathlib definitions.
-/
noncomputable section
namespace RecursiveTSP
open Finset TSPGap

theorem bounded_subtour_ratio :
    sSup {q : ℝ | ∃ n : ℕ, 3 ≤ n ∧ ∃ c : Sym2 (Fin n) → ℝ, IsMetric c ∧
      0 < sInf (lpCost c '' boundedSubtour n) ∧
      tourOpt c / sInf (lpCost c '' boundedSubtour n) = q} ≤ 3 / 2 - 1 / 10 ^ 7 := by
  have eq : {q : ℝ | ∃ n : ℕ, 3 ≤ n ∧ ∃ c : Sym2 (Fin n) → ℝ, IsMetric c ∧
      0 < sInf (lpCost c '' boundedSubtour n) ∧
      tourOpt c / sInf (lpCost c '' boundedSubtour n) = q} = ratios Set.univ := by
    ext q
    constructor
    · rintro ⟨n, hn, c, hc, hp, he⟩
      rw [← lpOpt_eq_bounded hn] at hp he
      exact ⟨n, Set.mem_univ _, hn, c, hc, hp, he⟩
    · rintro ⟨n, _, hn, c, hc, hp, he⟩
      rw [lpOpt_eq_bounded hn] at hp he
      exact ⟨n, hn, c, hc, hp, he⟩
  rw [eq]
  exact subtour_integrality_ratio

/-- The pointwise version with the off-diagonal edge set, cuts, metric,
LP constraints and both objectives expanded. -/
theorem explicit_subtour_bound {n : ℕ} (hn : 3 ≤ n) (c x : Sym2 (Fin n) → ℝ)
    (hc : ∀ e, 0 ≤ c e)
    (htri : ∀ u v w : Fin n, c s(u,w) ≤ c s(u,v) + c s(v,w))
    (hx : ∀ e, 0 ≤ x e)
    (hdeg : ∀ v : Fin n,
      (∑ e ∈ univ.filter (fun e : Sym2 (Fin n) =>
        ∃ i ∈ ({v} : Finset (Fin n)), ∃ j ∈ ({v} : Finset (Fin n))ᶜ, e = s(i,j)), x e) = 2)
    (hcut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      2 ≤ ∑ e ∈ univ.filter (fun e : Sym2 (Fin n) => ∃ i ∈ S, ∃ j ∈ Sᶜ, e = s(i,j)), x e) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ (w.edges.map c).sum ≤
        ((3 : ℝ)/2 - 10 ^ (-7 : ℤ)) *
          ∑ e ∈ univ.filter (fun e : Sym2 (Fin n) => ¬e.IsDiag), c e * x e := by
  rw [zpow_neg, zpow_ofNat, ← one_div]
  exact subtour_polytope_rounding hn hc htri hx hdeg hcut

/-- In particular an actual tour satisfies the bound against the minimum LP cost. -/
theorem tour_at_lp_optimum {n : ℕ} (hn : 3 ≤ n) {c : Sym2 (Fin n) → ℝ} (hc : IsMetric c) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ (3 / 2 - 1 / 10 ^ 7) * lpOpt c := by
  obtain ⟨x,hx,he⟩ := lpOpt_attained hn c
  rw [← he]
  exact metric_tsp_tour_bound hn hc (boundedSubtour_subset n hx)

end RecursiveTSP
