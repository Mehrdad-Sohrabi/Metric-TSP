import JoinRepairData
import JoinRepairTime

/-!
# Machine-checked performance of simultaneous price tests

The cost proof uses the LP and parity identities of RecursiveTSP.Pricing.
The join witness is the list actually produced by the deterministic
nonmetric solver. The tour is the output of the binary Euler machine.
-/

namespace Reservations.Price
open MetricTSP Finset
open RecursiveTSP.Pricing hiding Edges

variable {n m : ℕ} {c : Fin n → Fin n → ℕ} {r : Rules n m}
  {es : Edges} {F : Multiset (Sym2 (Fin n))} {x : Prim.Cost n}

structure Admissible (r : Rules n m) (F : Multiset (Sym2 (Fin n))) : Prop where
  loopless : ∀ e ∈ F, ¬ e.IsDiag
  replacement : ∀ i, ¬ (r.label i).IsDiag
  bad : ∀ i, r.B i ⊆ completeEdges (Fin n)
  restores : Restores F univ r.label r.B

lemma pricing_join {J : Prim.Links n} {O : Prim.Vertices n}
    (hj : IsOJoin (completeEdges (Fin n)) O J) : TSPGap.IsJoin O J := by
  unfold TSPGap.IsJoin
  ext v
  have he : TSPGap.degreeIn J v = degreeIn J v := by
    unfold TSPGap.degreeIn degreeIn
    congr 1
  rw [TSPGap.oddVerts,mem_filter,he,and_iff_right (mem_univ _)]
  exact hj.2 v

theorem chosen_spec (hc : IsMetric c) (hx : x ∈ TSPGap.subtourLP n)
    (hr : Represents es F) (ha : Admissible r F) :
    ∃ J : Prim.Links n,
      Represents (chosen (instanceList c,es,r.raw)) J.val ∧
      (∀ e ∈ J, ¬ e.IsDiag) ∧ TSPGap.IsJoin (oddSet F) J ∧
      (∑ e ∈ J, symCost c e) +
          2 * cost (symCost c) (copies (triggered univ r.B J) r.label) ≤
        TSPGap.lpCost (symCost c) x / 2 +
        ∑ i, symCost c (r.label i) * (∑ e ∈ r.B i, x e) := by
  have ho := even_oddSet F ha.loopless
  obtain ⟨J,hJ⟩ := Join.solve_spec (alter_symm hc r) (oddList_spec hr) ho
  have hmc := isMetricCost_symCost hc
  have hg : TSPGap.IsMetric (symCost c) := ⟨hmc.1,hmc.2⟩
  refine ⟨J,?_,fun _ he => mem_completeEdges.mp (hJ.join.1 he),pricing_join hJ.join,?_⟩
  · dsimp only [chosen]
    rw [priced_correct,Prim.cities_correct]
    exact hJ.repr
  have hb := hJ.cost_bound (symCost_nonneg _) ho hx
  rw [symCost_alter hc ha.replacement ha.bad] at hb
  refine (triggered_cost_le hg univ r.label r.B J).trans (hb.trans ?_)
  have hp := lp_price_le hg hx univ r.label r.B
  simp only [mul_assoc,← mul_sum] at hp
  linarith only [hp]

lemma append_repr {xs ys : Edges} {M N : Multiset (Sym2 (Fin n))}
    (hx : Represents xs M) (hy : Represents ys N) : Represents (xs ++ ys) (M + N) := by
  unfold Represents at *
  rw [List.map_append,← Multiset.coe_add,hx,hy,Multiset.map_add]

theorem plan_bound (hc : IsMetric c) (hx : x ∈ TSPGap.subtourLP n)
    (hr : Represents es F) (ha : Admissible r F) :
    ∃ M : Multiset (Sym2 (Fin n)), Repaired (plan (instanceList c,es,r.raw)) M ∧
      cost (symCost c) M ≤ cost (symCost c) F + TSPGap.lpCost (symCost c) x / 2 +
        ∑ i, symCost c (r.label i) * (∑ e ∈ r.B i, x e) := by
  obtain ⟨J,hjs,hJ,hpar,hcost⟩ := chosen_spec hc hx hr ha
  let R := copies (triggered univ r.B J) r.label
  have hR : ∀ e ∈ R, ¬ e.IsDiag := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_copies.mp he
    exact ha.replacement i
  have hrs := restore_repr hjs r
  refine ⟨F + J.val + R + R,
    ⟨append_repr (append_repr (append_repr hr hjs) hrs) hrs, ?_, ?_, ?_⟩,?_⟩
  · intro e he
    simp only [Multiset.mem_add,Finset.mem_val] at he
    rcases he with ((h|h)|h)|h
    · exact ha.loopless _ h
    · exact hJ _ h
    · exact hR _ h
    · exact hR _ h
  · intro v
    rw [mdeg_add,mdeg_add,add_assoc]
    exact (even_of_join hpar v).add (Even.add_self _)
  · exact (ha.restores J hJ hpar).mono (SimpleGraph.fromEdgeSet_mono
      (fun _ he => Multiset.mem_add.mpr (Or.inl he)))
  · have hj : cost (symCost c) J.val = ∑ e ∈ J, symCost c e := by
      rw [cost,sum_eq_multiset_sum]
    simp only [cost_add,hj]
    change (∑ e ∈ J, symCost c e) + 2 * cost (symCost c) R ≤ _ at hcost
    linarith only [hcost]

theorem solve_spec (hn : 3 ≤ n) {d : Prices n} (hd : Metric d)
    (hx : x ∈ TSPGap.subtourLP n) (hr : Represents es F) (ha : Admissible r F) :
    ∃ ht : IsTour n (solve (input d,es,r.raw)),
      cycleCost d ht ≤ cost (realCost d) F + TSPGap.lpCost (realCost d) x / 2 +
        ∑ i, realCost d (r.label i) * (∑ e ∈ r.B i, x e) := by
  have hc := intMatrix_metric hd
  obtain ⟨M,hM,hbound⟩ := plan_bound hc hx hr ha
  obtain ⟨ht,hle⟩ := shortcut_repaired (by omega : 2 ≤ n) hc hM
  unfold solve
  dsimp only
  rw [normalize_input]
  refine ⟨ht,?_⟩
  have h := hle.trans hbound
  have hcost : cost (symCost (intMatrix d)) F =
      (multiplier (table d) : ℝ) * cost (realCost d) F := by
    unfold cost
    rw [← Multiset.sum_map_mul_left]
    exact congrArg Multiset.sum (Multiset.map_congr rfl (fun e _ => symCost_scaled hd e))
  rw [tourCost_scaled hn hd ht,hcost,Near.prices_agree,lpCost_scaled hd,← Near.prices_agree] at h
  simp only [symCost_scaled hd,mul_assoc,← mul_sum,mul_div_assoc,← mul_add] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr (multiplier_pos _))

theorem machine :
    Machine taskEnc natEncoding solve ∧
    ∀ {k t : ℕ}, 3 ≤ k → ∀ d : Prices k, Metric d →
      ∀ y ∈ TSPGap.subtourLP k, ∀ raw : Edges, ∀ H : Multiset (Sym2 (Fin k)),
      Represents raw H → ∀ a : Rules k t, Admissible a H →
      ∃ ht : IsTour k (solve (input d,raw,a.raw)),
        cycleCost d ht ≤ cost (realCost d) H + TSPGap.lpCost (realCost d) y / 2 +
          ∑ i, realCost d (a.label i) * (∑ e ∈ a.B i, y e) :=
  ⟨compile solve_poly, fun hn _ hd _ hx _ _ hr _ ha => solve_spec hn hd hx hr ha⟩

end Reservations.Price
