import TSPGap.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Passing a uniform tour estimate from rational data to real data

Approximate the identity by ℚ-linear maps to ℚ, then normalize by the image
of 1. This preserves every active rational linear constraint exactly. There
are finitely many strict constraints, which hold simultaneously eventually.
The last step uses only finitely many edge sets.
-/
noncomputable section
namespace Reservations
open Finset TSPGap Topology Filter
set_option maxHeartbeats 900000

abbrev Label (n : ℕ) := Sym2 (Fin n)
abbrev Vec (n : ℕ) := Label n → ℝ
def RationalData {n : ℕ} (c : Vec n) : Prop := ∀ e, ∃ q : ℚ, c e = q

def TourAt {n : ℕ} (c : Vec n) (bound : ℝ) : Prop :=
  ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
     w.IsHamiltonianCycle ∧ tourCost c w ≤ bound

theorem approx_linear :
    ∃ F : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x : ℝ, Tendsto (fun k => (F k x : ℝ)) atTop (𝓝 x) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  choose seq _ _ hseq using fun i => Real.exists_seq_rat_strictMono_tendsto (B i)
  refine ⟨fun k => B.constr ℚ (fun i => seq i k), fun x => ?_⟩
  have eq : ∑ i ∈ (B.repr x).support, ((B.repr x i : ℚ) : ℝ) * B i = x := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def] using
      B.linearCombination_repr x
  simp only [Module.Basis.constr_apply, Finsupp.sum, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
  conv => rhs; rw [← eq]
  exact tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.mul (hseq i))

variable {n : ℕ}

theorem approx_data {c x : Vec n} (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    ∃ d y : ℕ → Vec n,
      (∀ e, Tendsto (fun k => d k e) atTop (𝓝 (c e))) ∧
      (∀ e, Tendsto (fun k => y k e) atTop (𝓝 (x e))) ∧
      ∀ᶠ k in atTop, IsMetric (d k) ∧ y k ∈ subtourLP n ∧ RationalData (d k) ∧ RationalData (y k) := by
  obtain ⟨F,hF⟩ := approx_linear
  let A (k : ℕ) (z : ℝ) := (F k z : ℝ) / (F k 1 : ℝ)
  have lim (z : ℝ) : Tendsto (fun k => A k z) atTop (𝓝 z) := by
    simpa only [A, Pi.div_def, div_one] using (hF z).div (hF 1) one_ne_zero
  have nn (z : ℝ) (hz : 0 ≤ z) : ∀ᶠ k in atTop, 0 ≤ A k z := by
    rcases hz.eq_or_lt with rfl|h
    · simp [A]
    · exact (tendsto_const_nhds.eventually_lt (lim z) h).mono fun _ h' => h'.le
  have htwo : ∀ᶠ k in atTop, A k 2 = 2 := by
    filter_upwards [tendsto_const_nhds.eventually_lt (hF 1) zero_lt_one] with k hk
    have ft : F k 2 = F k 1 + F k 1 := by rw [← map_add, one_add_one_eq_two]
    simp only [A, ft, Rat.cast_add, add_div, div_self (ne_of_gt hk), one_add_one_eq_two]
  have cpos := eventually_all.mpr (fun e => nn (c e) (hc.nonneg e))
  have xpos := eventually_all.mpr (fun e => nn (x e) (hx.1 e))
  have tri := eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun l =>
    nn _ (sub_nonneg.mpr (hc.triangle i j l))
  have cut : ∀ᶠ k in atTop, ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      0 ≤ A k (cutSum x S - 2) := by
    refine eventually_all.mpr fun S => ?_
    by_cases h : S.Nonempty ∧ S ≠ univ
    · exact (nn _ (sub_nonneg.mpr (hx.2.2 S h.1 h.2))).mono fun _ h' _ _ => h'
    · exact Eventually.of_forall fun _ a b => (h ⟨a,b⟩).elim
  have sumA (k : ℕ) (S : Finset (Fin n)) :
      cutSum (fun e => A k (x e)) S = A k (cutSum x S) := by
    simp only [cutSum, A, map_sum, Rat.cast_sum, sum_div]
  have rat (k : ℕ) (z : ℝ) : ∃ q : ℚ, A k z = q := by
    exact ⟨F k z / F k 1, by rw [Rat.cast_div]⟩
  refine ⟨fun k e => A k (c e), fun k e => A k (x e), fun e => lim _, fun e => lim _, ?_⟩
  filter_upwards [cpos, xpos, tri, cut, htwo] with k ck xk tk sk two
  refine ⟨⟨ck, ?_⟩, ⟨xk, ?_, ?_⟩, fun e => rat k _, fun e => rat k _⟩
  · intro i j l
    have h := tk i j l
    simpa only [A, map_sub, map_add, Rat.cast_add, Rat.cast_sub, sub_div, add_div,
      sub_nonneg] using h
  · intro i
    rw [sumA, hx.2.1, two]
  · intro S hs hu
    rw [sumA, ← two]
    simpa only [A, map_sub, Rat.cast_sub, sub_div, sub_nonneg] using sk S hs hu

/-- Closure of a uniform bound at a fixed number of vertices. In the
contrapositive all possible Hamiltonian edge sets violate the bound
eventually and simultaneously. -/
theorem real_of_rational (r : ℝ)
    (hr : ∀ d y : Vec n, IsMetric d → y ∈ subtourLP n → RationalData d →
      RationalData y → TourAt d (r * lpCost d y))
    {c x : Vec n} (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    TourAt c (r * lpCost c x) := by
  classical
  obtain ⟨d,y,hd,hy,hdy⟩ := approx_data hc hx
  have hcost : Tendsto (fun k => r * lpCost (d k) (y k)) atTop (𝓝 (r * lpCost c x)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum _ (fun e _ => (hd e).mul (hy e)))
  by_contra bad
  have all : ∀ᶠ k in atTop, ∀ E : Finset (Label n), r * lpCost c x < ∑ e ∈ E, c e →
      r * lpCost (d k) (y k) < ∑ e ∈ E, d k e := by
    refine eventually_all.mpr fun E => ?_
    by_cases h : r * lpCost c x < ∑ e ∈ E, c e
    · have lim : Tendsto (fun k => ∑ e ∈ E, d k e) atTop (𝓝 (∑ e ∈ E, c e)) :=
        tendsto_finsetSum E (fun e _ => hd e)
      exact (hcost.eventually_lt lim h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨k, ⟨h₁,h₂,h₃,h₄⟩, hh⟩ := (hdy.and all).exists
  obtain ⟨v,w,hw,hu⟩ := hr (d k) (y k) h₁ h₂ h₃ h₄
  have hnd := hw.isCycle.isTrail.edges_nodup
  have hlt : r * lpCost c x < tourCost c w := lt_of_not_ge fun h => bad ⟨v,w,hw,h⟩
  have he := hh w.edges.toFinset
  rw [List.sum_toFinset _ hnd, List.sum_toFinset _ hnd] at he
  exact (he hlt).not_ge hu

end Reservations
