import RecursiveTSP.Bundles
import RecursiveTSP.Dual
import TSPGap.MaxEntropyExistence
import TSPGap.Split

/-!
# The ordinary tree and join branch

First choose one optimal cut packing per supported tree, before auxiliary
coins. Then turn an expected net discount into a Hamiltonian cycle. This part
applies to any tree distribution of expected cost at most the LP value.
-/
noncomputable section
namespace RecursiveTSP
open TSPGap Finset

variable {n : ℕ} {c x y : Sym2 (Fin n) → ℝ} {μ : TreeDist n y}

/-- A Hamiltonian cycle of cost at most b in the complete graph. -/
def TourLE (c : Sym2 (Fin n) → ℝ) (b : ℝ) : Prop :=
  ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
    w.IsHamiltonianCycle ∧ tourCost c w ≤ b

theorem TourLE.mono {s t : ℝ} (h : TourLE c s) (hst : s ≤ t) : TourLE c t := by
  obtain ⟨v,w,hw,hs⟩ := h
  exact ⟨v,w,hw,hs.trans hst⟩

theorem expect_le_on_support {f g : Labels n → ℝ}
    (h : ∀ T, μ.prob T ≠ 0 → f T ≤ g T) : μ.expect f ≤ μ.expect g := by
  apply sum_le_sum
  intro T _
  by_cases h0 : μ.prob T = 0
  · simp [h0]
  exact mul_le_mul_of_nonneg_left (h T h0) (μ.prob_nonneg T)

theorem expect_sub (μ : TreeDist n y) (f g : Labels n → ℝ) :
    μ.expect (fun T => f T - g T) = μ.expect f - μ.expect g := by
  simp only [TreeDist.expect, mul_sub, sum_sub_distrib]

/-- The dual prices can be fixed before any discount is chosen. -/
theorem sample_dual (hn : 3 ≤ n) (hc : IsMetric c) (μ : TreeDist n y) :
    ∃ p : Labels n → Finset (Fin n) → ℝ,
      (∀ T, μ.prob T ≠ 0 → CutPacking c (oddVerts T) (p T)) ∧
      TourLE c (lpCost c y + μ.expect (fun T => ∑ S, p T S)) := by
  classical
  have hlocal (T : Labels n) :
      ∃ p : Finset (Fin n) → ℝ, μ.prob T ≠ 0 →
      CutPacking c (oddVerts T) p ∧ TourLE c ((∑ e ∈ T, c e) + ∑ S, p S) := by
    by_cases hs : μ.prob T = 0
    · exact ⟨0, fun h => (h hs).elim⟩
    have hT := μ.support_spanningTree T hs
    obtain ⟨J,p,hJ,hpar,hpack,hcost⟩ :=
      exists_join_packing hc.nonneg _ (even_card_oddVerts T hT.1)
    have heven : ∀ v, Even (degreeIn T v + degreeIn J v) := by
      intro v
      have h : v ∈ oddVerts J ↔ v ∈ oddVerts T := by rw [show oddVerts J = _ from hpar]
      simp only [oddVerts, mem_filter, mem_univ, true_and] at h
      rw [Nat.even_add, ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, h]
    obtain ⟨v,W,hall,hw⟩ := exists_spanning_closed_walk (c := c) hT hJ heven
    obtain ⟨w,ham,hshort⟩ := exists_hamiltonianCycle_le_of_spanning_walk hc hn W hall
    exact ⟨p,fun _ => ⟨hpack, v,w,ham,hshort.trans (hw.trans (add_le_add le_rfl hcost))⟩⟩
  choose p hp using hlocal
  refine ⟨p,fun T ht => (hp T ht).1,?_⟩
  obtain ⟨T,hT,hcost⟩ := μ.exists_le_expect
    (fun T => (∑ e ∈ T, c e) + ∑ S, p T S)
  rw [μ.expect_add (fun T => ∑ e ∈ T, c e) (fun T => ∑ S, p T S),
    μ.expect_sum_eq] at hcost
  exact (hp T hT).2.mono hcost

/-- This is the exact net saving required of an arbitrary system of discounts. -/
theorem sampled_tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (μ : TreeDist n y) (htree : lpCost c y ≤ lpCost c x) {gain : ℝ}
    (test : ∀ p : Labels n → Finset (Fin n) → ℝ,
      (∀ T, μ.prob T ≠ 0 → CutPacking c (oddVerts T) (p T)) →
      ∃ σ : Labels n → Sym2 (Fin n) → ℝ, (∀ T e, σ T e ≤ beta * x e) ∧
        μ.expect (fun T => payment x (σ T) (p T)) + gain ≤
          μ.expect (fun T => lpCost c (σ T))) :
    TourLE c (3 / 2 * lpCost c x - gain) := by
  obtain ⟨p,hp,hcycle⟩ := sample_dual hn hc μ
  obtain ⟨σ,hσ,hsave⟩ := test p hp
  have hsum : μ.expect (fun T => ∑ S, p T S) ≤
      μ.expect (fun T => lpCost c x / 2 - lpCost c (σ T) + payment x (σ T) (p T)) :=
    expect_le_on_support fun T ht => (hp T ht).discount hx
      (even_card_oddVerts T (μ.support_spanningTree T ht).1) (hσ T)
  rw [μ.expect_add (fun T => lpCost c x / 2 - lpCost c (σ T))
    (fun T => payment x (σ T) (p T)), expect_sub μ (fun _ => lpCost c x / 2)
    (fun T => lpCost c (σ T)), μ.expect_const] at hsum
  exact hcycle.mono (by linarith only [htree, hsum, hsave])

/-- The conclusion of Lemma 7.1 given the local assignment of charges. -/
theorem near_integral_tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (μ : TreeDist n y) (htree : lpCost c y ≤ lpCost c x) (B : Bundles c x)
    (hfloor : 0.936 * lpCost c x ≤ B.floors)
    (a : Acceptance μ B)
    (h : ∀ p : Labels n → Finset (Fin n) → ℝ,
      (∀ T, μ.prob T ≠ 0 → CutPacking c (oddVerts T) (p T)) →
        Nonempty (ChargeData a p)) :
    TourLE c ((3 / 2 - 1.01e-7) * lpCost c x) := by
  rw [sub_mul]
  apply sampled_tour hn hc hx μ htree
  intro p hp
  obtain ⟨d⟩ := h p hp
  exact ⟨a.discount, a.discount_le hx, d.saving hc hx hfloor⟩

/-- Restricting to the tree marginals changes no cost on a free root edge. -/
theorem free_root_cost (x : Sym2 (Fin n) → ℝ) (r : RootEdge n) (hr : c r.edge = 0) :
    lpCost c (r.restrict x) = lpCost c x := by
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e = r.edge
  · simp [he, hr]
  simp [RootEdge.restrict, he]

end RecursiveTSP
