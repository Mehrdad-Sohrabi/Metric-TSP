import TSPGap.OJoin
import RecursiveTSP.Packing
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith

/-!
# Exact prices for odd cuts

A minimum integer join has a half-integral packing by Seymour's theorem,
as formalized by TSPGap. Apply this result at arbitrarily fine scales,
rounding edge costs upwards. Minimize the residual capacity error on a
compact box of prices. The minimum is zero, even if some edges are free.
-/

namespace RecursiveTSP
open TSPGap Finset

variable {n : ℕ}

private theorem close_packing {c : Sym2 (Fin n) → ℝ} {O : Finset (Fin n)}
    {m B : ℝ}
    (approx : ∀ q : ℝ, 0 < q → q ≤ 1 → ∃ p : Finset (Fin n) → ℝ,
      (∀ S, 0 ≤ p S) ∧ (∀ S, p S ≤ B) ∧
      (∀ S, ¬Odd (S ∩ O).card → p S = 0) ∧
      (∀ e ∈ edgeFinset n,
        (∑ S : Finset (Fin n), if e ∈ cutEdges S then p S else 0) ≤ c e + q) ∧
      m ≤ ∑ S, p S) :
    ∃ p : Finset (Fin n) → ℝ, CutPacking c O p ∧ m ≤ ∑ S, p S := by
  let box : Set (ℝ × (Finset (Fin n) → ℝ)) :=
    Set.Icc (0, fun _ => 0) (1, fun _ => B)
  let constraints : Set (ℝ × (Finset (Fin n) → ℝ)) := {z |
    (∀ S, ¬Odd (S ∩ O).card → z.2 S = 0) ∧
    (∀ e ∈ edgeFinset n,
      (∑ S : Finset (Fin n), if e ∈ cutEdges S then z.2 S else 0) ≤ c e + z.1) ∧
    m ≤ ∑ S, z.2 S}
  have hclosed : IsClosed constraints := by
    simp only [constraints, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun S => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply S).comp continuous_snd) continuous_const) ?_
    refine IsClosed.inter (isClosed_iInter fun e => isClosed_iInter fun _ =>
      isClosed_le ?_ (continuous_const.add continuous_fst)) (isClosed_le continuous_const ?_)
    · refine continuous_finsetSum _ fun S _ => ?_
      by_cases h : e ∈ cutEdges S
      · simp only [ite_eq_left h]
        exact (continuous_apply S).comp continuous_snd
      · simp only [ite_eq_right h]
        exact continuous_const
    · exact continuous_finsetSum _ fun S _ => (continuous_apply S).comp continuous_snd
  have hcompact : IsCompact (box ∩ constraints) := isCompact_Icc.inter_right hclosed
  have hwit (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) : ∃ p, (q,p) ∈ box ∩ constraints := by
    obtain ⟨p, hp, hp', ho, hcap, hm⟩ := approx q hq hq'
    exact ⟨p, ⟨⟨hq.le, hp⟩, ⟨hq', hp'⟩⟩, ho, hcap, hm⟩
  obtain ⟨p₁, hp₁⟩ := hwit 1 zero_lt_one le_rfl
  obtain ⟨⟨q,p⟩, ⟨⟨⟨hq,hp⟩,hq'⟩, ho, hcap, hm⟩, hmin⟩ :=
    hcompact.exists_isMinOn ⟨(1,p₁), hp₁⟩ continuous_fst.continuousOn
  change 0 ≤ q at hq
  have hzero : q = 0 := by
    by_contra hne
    obtain ⟨p', hp'⟩ := hwit (q / 2) (half_pos (lt_of_le_of_ne hq (Ne.symm hne)))
      ((half_le_self hq).trans hq'.1)
    have : q ≤ q / 2 := hmin hp'
    exact (not_lt_of_ge this) (half_lt_self (lt_of_le_of_ne hq (Ne.symm hne)))
  refine ⟨p, ⟨hp, fun S hS => Classical.byContradiction fun h => hS (ho S h), ?_⟩, hm⟩
  intro e he
  simpa [hzero] using hcap e he

private abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Count repeated shores, then divide all multiplicities by a common scale. -/
private noncomputable def prices {k : ℕ} (A : Fin k → Finset (Fin n))
    (d : ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ i, if A i = S then (1 : ℝ) else 0) / d

private theorem prices_sum {k : ℕ} (A : Fin k → Finset (Fin n))
    (d : ℝ) (U : Finset (Finset (Fin n))) :
    ∑ S ∈ U, prices A d S = ((univ.filter fun i => A i ∈ U).card : ℝ) / d := by
  unfold prices
  rw [← sum_div, sum_comm]
  simp only [sum_ite_eq, sum_boole]

private theorem packing_for_minimum {c : Sym2 (Fin n) → ℝ} (hc : ∀ e, 0 ≤ c e)
    (O : Finset (Fin n)) (J : Finset (Edge n)) (hJ : (knGraph n).IsJoin O J)
    (hmin : ∀ K, (knGraph n).IsJoin O K → ∑ e ∈ J, c e.1 ≤ ∑ e ∈ K, c e.1) :
    ∃ p : Finset (Fin n) → ℝ, CutPacking c O p ∧ ∑ e ∈ J, c e.1 ≤ ∑ S, p S := by
  classical
  refine close_packing (B := ∑ e ∈ J, (c e.1 + 1)) ?_
  intro q hq hq1
  let K : ℝ := 2 / q
  have hK : 0 < K := div_pos zero_lt_two hq
  have hKq : q * K = 2 := mul_div_cancel₀ _ hq.ne'
  let w : Edge n → ℕ := fun e => ⌈K * c e.1⌉₊ + 1
  have hpos : ∀ e, 1 ≤ w e := fun e => by simp [w]
  have hlo (e : Edge n) : c e.1 * K ≤ (w e : ℝ) := by
    simp only [w, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (K * c e.1)]
  have hhi (e : Edge n) : (w e : ℝ) ≤ (c e.1 + q) * K := by
    simp only [w, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (mul_nonneg hK.le (hc e.1))]
  obtain ⟨J₀, hJ₀, hm₀⟩ := exists_min_image (univ.filter fun F => (knGraph n).IsJoin O F)
    (fun F => ∑ e ∈ F, w e) ⟨J, by simpa using hJ⟩
  have hJw : (knGraph n).IsJoin O J₀ := (mem_filter.mp hJ₀).2
  have hmw (F) (hF : (knGraph n).IsJoin O F) : ∑ e ∈ J₀, w e ≤ ∑ e ∈ F, w e :=
    hm₀ F (by simpa using hF)
  obtain ⟨k, A, hk, hA, hcount⟩ := (knGraph n).exists_packing_of_weights w hpos hJw hmw
  let p := prices A (2 * K)
  have hd : 0 < 2 * K := mul_pos zero_lt_two hK
  have htotal : (∑ S, p S) = (∑ e ∈ J₀, (w e : ℝ)) / K := by
    unfold p
    rw [prices_sum]
    simp only [mem_univ, filter_true, card_univ, Fintype.card_fin, hk, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_sum]
    exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
  have hp (S) : 0 ≤ p S := by
    unfold p prices
    rw [sum_boole]
    exact div_nonneg (Nat.cast_nonneg _) hd.le
  refine ⟨p, hp, ?_, ?_, ?_, ?_⟩
  · intro S
    apply le_trans (single_le_sum (fun S _ => hp S) (mem_univ S))
    rw [htotal, div_le_iff₀ hK, sum_mul]
    have hwJ : (∑ e ∈ J₀, (w e : ℝ)) ≤ ∑ e ∈ J, (w e : ℝ) := by
      exact_mod_cast hmw J hJ
    exact le_trans hwJ (sum_le_sum fun e _ =>
      (hhi e).trans (mul_le_mul_of_nonneg_right (add_le_add_right hq1 _) hK.le))
  · intro S hS
    unfold p prices
    have hn (i) : A i ≠ S := by
      intro he
      apply hS
      rw [← he]
      convert hA i using 3
      congr
      exact Subsingleton.elim _ _
    simp [hn]
  · intro e he
    let f : Edge n := ⟨e, (mem_filter.mp he).2⟩
    have heq (i) : e ∈ cutEdges (A i) ↔ f ∈ (knGraph n).cut (A i) := by
      rw [← map_cut_kn]
      exact mem_map' (Function.Embedding.subtype _) (a := f)
    rw [← sum_filter, prices_sum, div_le_iff₀ hd]
    simp only [mem_filter, mem_univ, true_and, heq]
    have hct : ((univ.filter fun i => f ∈ (knGraph n).cut (A i)).card : ℝ) ≤ 2 * w f := by
      have hc₀ := Nat.cast_le (α := ℝ) |>.mpr (hcount f)
      rw [Nat.cast_mul, Nat.cast_ofNat] at hc₀
      convert hc₀ using 1
      congr
    change _ ≤ (c f.1 + q) * (2 * K)
    linarith [hhi f]
  · rw [htotal]
    apply le_trans (hmin J₀ hJw)
    rw [le_div_iff₀ hK, sum_mul]
    exact sum_le_sum fun e _ => hlo e

/-- A join and a feasible dual packing of odd cuts of at least its cost.
The edge cost may be any nonnegative real function. -/
theorem exists_join_packing {c : Sym2 (Fin n) → ℝ} (hc : ∀ e, 0 ≤ c e)
    (O : Finset (Fin n)) (hO : Even O.card) :
    ∃ (J : Finset (Sym2 (Fin n))) (p : Finset (Fin n) → ℝ),
      (∀ e ∈ J, ¬e.IsDiag) ∧ IsJoin O J ∧ CutPacking c O p ∧
        (∑ e ∈ J, c e) ≤ ∑ S, p S := by
  classical
  obtain ⟨J₁, hJ₁⟩ := exists_join_kn O hO
  obtain ⟨J, hJ, hm⟩ := exists_min_image (univ.filter fun F => (knGraph n).IsJoin O F)
    (fun F => ∑ e ∈ F, c e.1) ⟨J₁, by simpa using hJ₁⟩
  have hj : (knGraph n).IsJoin O J := (mem_filter.mp hJ).2
  obtain ⟨p, hp, hcost⟩ := packing_for_minimum hc O J hj
    (fun F hF => hm F (by simpa using hF))
  refine ⟨J.map (Function.Embedding.subtype _), p, ?_, ?_, hp, ?_⟩
  · intro e he
    obtain ⟨f, -, rfl⟩ := mem_map.mp he
    exact f.2
  · unfold IsJoin
    ext v
    rw [oddVerts, mem_filter, (knGraph n).isJoin_iff.mp hj v, degreeIn, filter_map, card_map]
    rw [and_iff_right (mem_univ v)]
    rw [MGraph.deg, MGraph.inc]
    have h : (J.filter ((fun e : Sym2 (Fin n) => v ∈ e) ∘ ⇑(Function.Embedding.subtype _)))
        = (knGraph n).inc J v := by
      unfold MGraph.inc
      congr 1
    rw [h]
    rfl
  · rw [sum_map]
    exact hcost

end RecursiveTSP

