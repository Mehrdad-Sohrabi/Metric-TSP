import JoinCompress
import JoinTime
import ChristofidesBounds

/-!
# Exact deterministic minimum joins at arbitrary nonnegative prices

The use of this program does not require the triangle inequality.
This is important when simultaneous test failures add nonmetric
surcharges to the original distances.
-/

namespace Reservations.Join
open MetricTSP Turing Turing.MultiTapeTM
variable {n : ℕ}

structure Optimal (d : Prim.Cost n) (O : Prim.Vertices n) (es : Edges)
    (J : Prim.Links n) : Prop where
  repr : Represents es J.val
  join : IsOJoin (completeEdges (Fin n)) O J
  minimal : ∀ H, IsOJoin (completeEdges (Fin n)) O H → ∑ e ∈ J, d e ≤ ∑ e ∈ H, d e

theorem solve_spec {c : Fin n → Fin n → ℕ} (hc : ∀ i j, c i j = c j i)
    {O : Prim.Vertices n} {xs : List ℕ} (ho : terminals n xs = O)
    (heven : Even O.card) :
    ∃ J : Prim.Links n, Optimal (symCost c) O (solve (instanceList c) xs) J := by
  have hpar : ∀ v, Odd (copies owner (slots n xs).toFinset v) ↔ v ∈ O :=
    fun v => (slots_parity xs v).trans (by rw [ho])
  have hcap := slots_capacity (n := n) xs
  have ha := even_of_capacity hpar hcap heven
  obtain ⟨hM,hcost⟩ := minMatching_spec (matrix c) ha (slots_nodup n xs) rfl
  have hr := Parity.match_repr (c := matrix c) ha (slots_nodup n xs) rfl
  rw [lifted_correct hc] at hcost
  rw [solve,expandedMatch,Prim.cities_correct,expand_correct,ports_correct]
  exact ⟨_,compress_repr hr,contract_join hM hpar,
    fun _ hJ => contract_minimum hpar hcap (symCost_nonneg c) (symCost_diag c) hcost hJ⟩

lemma nonmetric_scaled {d : Prices n} (hd : ∀ e, 0 ≤ d e)
    {J : Prim.Links n} (hJ : J ⊆ completeEdges (Fin n)) :
    ∑ e ∈ J, symCost (intMatrix d) e =
      (multiplier (table d) : ℝ) * ∑ e ∈ J, realCost d e := by
  have hs (i j : Fin n) : intMatrix d i j = intMatrix d j i := by
    unfold intMatrix
    rw [Sym2.eq_swap]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ i j =>
    have hj := mem_completeEdges_mk.mp (hJ he)
    have h : (intMatrix d i j : ℚ) = (multiplier (table d) : ℚ) * d s(i,j) := by
      apply clearEntry_spec (hd _)
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
        ⟨j,List.mem_finRange _,rfl⟩⟩
    rw [symCost_mk hs hj,realCost]
    simpa only [Rat.cast_natCast,Rat.cast_mul] using congrArg (fun q : ℚ => (q : ℝ)) h

theorem rational_spec {d : Prices n} (hd : ∀ e, 0 ≤ d e)
    {O : Prim.Vertices n} {xs : List ℕ} (ho : terminals n xs = O)
    (heven : Even O.card) :
    ∃ J : Prim.Links n, Optimal (realCost d) O (rational (input d,xs)) J := by
  have hs (i j : Fin n) : intMatrix d i j = intMatrix d j i := by
    unfold intMatrix
    rw [Sym2.eq_swap]
  obtain ⟨J,hJ⟩ := solve_spec hs ho heven
  dsimp only [rational]
  rw [normalize_input]
  refine ⟨J,hJ.repr,hJ.join,fun H hH => ?_⟩
  have h := hJ.minimal H hH
  rw [nonmetric_scaled hd hJ.join.1,nonmetric_scaled hd hH.1] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr (multiplier_pos _))

theorem Optimal.cost_bound {d x : Prim.Cost n} (hd : ∀ e, 0 ≤ d e)
    {O : Prim.Vertices n} {es : Edges} {J : Prim.Links n}
    (h : Optimal d O es J) (heven : Even O.card) (hx : x ∈ TSPGap.subtourLP n) :
    ∑ e ∈ J, d e ≤ TSPGap.lpCost d x / 2 := by
  obtain ⟨H,hH,hpar,hcost⟩ := RecursiveTSP.half_join hx heven hd
  exact (h.minimal H (Christofides.join_conversion hH hpar)).trans hcost

theorem rational_machine :
    Machine (encPair matrixEncoding natEncoding) edgesEncoding rational ∧
    ∀ {k : ℕ} (d : Prices k), (∀ e, 0 ≤ d e) →
      ∀ O : Prim.Vertices k, Even O.card → ∀ xs : List ℕ, terminals k xs = O →
        ∃ J : Prim.Links k, Optimal (realCost d) O (rational (input d,xs)) J ∧
          ∀ x ∈ TSPGap.subtourLP k, ∑ e ∈ J, realCost d e ≤ TSPGap.lpCost (realCost d) x / 2 := by
  refine ⟨compile rational_poly, ?_⟩
  intro k d hd O he xs ho
  obtain ⟨J,hJ⟩ := rational_spec hd ho he
  exact ⟨J,hJ,fun _ hx => hJ.cost_bound (fun e => Rat.cast_nonneg.mpr (hd e)) he hx⟩

end Reservations.Join
