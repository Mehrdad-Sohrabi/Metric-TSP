import RecursiveTSP.Threshold

/-!
# The bridge deficit in a residual graph

Work on k surviving pieces. z is the total mass between two pieces.
Each piece i has cut mass 2 + excess i in the original instance. The
internal mass bound is the subtour inequality for the union of any proper
nonempty collection of pieces. The estimate also covers a single piece.
-/
noncomputable section
namespace RecursiveTSP.Price
open Finset TSPGap SimpleGraph Classical
variable {k : ℕ} {F B : Finset (Sym2 (Fin k))}

theorem bridge_drop (hF : F ⊆ TSPGap.edgeFinset k) (hB : B ⊆ F)
    (hb : ∀ e ∈ B, (edgeGraph F).IsBridge e) :
    numComp F + B.card ≤ numComp (F \ B) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert e B he ih =>
    have hbe : e ∈ F := hB (mem_insert_self _ _)
    have low := ih (Subset.trans (subset_insert _ _) hB)
      (fun i hi => hb i (mem_insert_of_mem hi))
    have hbr := hb e (mem_insert_self _ _)
    have hL : edgeGraph (F \ insert e B) ≤ edgeGraph (F \ B) :=
      edgeGraph_mono (sdiff_subset_sdiff Subset.rfl (subset_insert _ _))
    have hlt : numComp (F \ B) < numComp (F \ insert e B) := by
      refine Fintype.card_lt_of_surjective_not_injective _
        (ConnectedComponent.surjective_map_ofLE hL) ?_
      induction e using Sym2.ind with
      | _ u v =>
        intro inj
        have huv : u ≠ v := by simpa [TSPGap.edgeFinset] using hF hbe
        have hadj : (edgeGraph (F \ B)).Adj u v := edgeGraph_adj.mpr
          ⟨mem_sdiff.mpr ⟨hbe,he⟩,huv⟩
        have hr : (edgeGraph (F \ insert s(u,v) B)).Reachable u v := by
          apply ConnectedComponent.exact
          apply inj
          exact ConnectedComponent.connectedComponentMk_eq_of_adj hadj
        apply (isBridge_iff.mp hbr)
        refine hr.mono ?_
        intro a b hab
        obtain ⟨hm,hn⟩ := edgeGraph_adj.mp hab
        obtain ⟨hf,he'⟩ := mem_sdiff.mp hm
        rw [deleteEdges_adj]
        exact ⟨edgeGraph_adj.mpr ⟨hf,hn⟩,fun heq =>
          he' (mem_insert.mpr (.inl heq))⟩
    rw [card_insert_of_notMem he]
    omega

theorem component_sum (F : Finset (Sym2 (Fin k))) (f : Fin k → ℝ) :
    (∑ C : (edgeGraph F).ConnectedComponent, ∑ i ∈ compVerts C, f i) = ∑ i, f i := by
  have h (C : (edgeGraph F).ConnectedComponent) :
      compVerts C = univ.filter (fun i => (edgeGraph F).connectedComponentMk i = C) := by
    ext i
    simp [mem_compVerts]
  simp_rw [h, sum_filter]
  rw [sum_comm]
  simp

/-- If the residual subgraph is disconnected, the cut bounds on the
component unions give its rank bound with an excess term. -/
theorem defective_rank (hF : F ⊆ TSPGap.edgeFinset k) (hd : 1 < numComp F)
    (z : Sym2 (Fin k) → ℝ) (excess : Fin k → ℝ) (hz : ∀ e, 0 ≤ z e)
    (hcut : ∀ S : Finset (Fin k), S.Nonempty → S ≠ univ →
      (∑ e ∈ insideEdges S, z e) ≤ S.card - 1 + (∑ i ∈ S, excess i) / 2) :
    (∑ e ∈ F, z e) ≤ k - (numComp F : ℝ) + (∑ i, excess i)/2 := by
  have hproper (C : (edgeGraph F).ConnectedComponent) : compVerts C ≠ univ := by
    intro h
    have huniq (D : (edgeGraph F).ConnectedComponent) : D = C := by
      obtain ⟨i,hi⟩ := D.exists_rep
      exact hi.symm.trans (mem_compVerts.mp (by rw [h]; exact mem_univ i))
    obtain ⟨D,E,hne⟩ := Fintype.one_lt_card_iff.mp hd
    exact hne ((huniq D).trans (huniq E).symm)
  refine (sum_le_sum_of_subset_of_nonneg (subset_withinCells hF)
    (fun e _ _ => hz e)).trans ?_
  rw [withinCells, sum_biUnion (pairwiseDisjoint_insideEdges_compVerts F)]
  refine (sum_le_sum (fun C _ => hcut _ (compVerts_nonempty C) (hproper C))).trans_eq ?_
  rw [sum_add_distrib, sum_sub_distrib, ← Nat.cast_sum, sum_card_compVerts,
    ← sum_div, component_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rfl

/-- Equation (19), with B the bridges of mass below one. -/
theorem bridge_deficit (hk : 0 < k) (hF : F ⊆ TSPGap.edgeFinset k) (hB : B ⊆ F)
    (hb : ∀ e ∈ B, (edgeGraph F).IsBridge e)
    (z : Sym2 (Fin k) → ℝ) (excess : Fin k → ℝ) (hz : ∀ e, 0 ≤ z e)
    (hcut : ∀ S : Finset (Fin k), S.Nonempty → S ≠ univ →
      (∑ e ∈ insideEdges S, z e) ≤ S.card - 1 + (∑ i ∈ S, excess i) / 2) :
    (numComp F : ℝ) - 1 + (∑ e ∈ B, (1 - z e)) ≤
      max (2*(k : ℝ) + (∑ i, excess i) - 2*(∑ e ∈ F, z e) - 2) 0 / 2 := by
  have hd := bridge_drop hF hB hb
  have hn : 1 ≤ numComp F :=
    Fintype.card_pos_iff.mpr ⟨(edgeGraph F).connectedComponentMk ⟨0,hk⟩⟩
  by_cases h : 1 < numComp (F \ B)
  · have hr := defective_rank (F := F \ B) (Subset.trans sdiff_subset hF) h z excess hz hcut
    rw [sum_sdiff_eq_sub hB] at hr
    have hd' : (numComp F : ℝ) + B.card ≤ numComp (F \ B) := by exact_mod_cast hd
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    linarith only [hd',hr,le_max_left (2*(k : ℝ) + (∑ i, excess i) -
      2*(∑ e ∈ F, z e) - 2) 0]
  · have h1 : numComp F = 1 := by omega
    have h0 : B = ∅ := card_eq_zero.mp (by omega)
    rw [h1, h0, sum_empty, Nat.cast_one, sub_self, add_zero]
    exact div_nonneg (le_max_right ..) (by norm_num)

end RecursiveTSP.Price
