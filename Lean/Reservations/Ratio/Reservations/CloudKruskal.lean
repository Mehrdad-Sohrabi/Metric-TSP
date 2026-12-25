import Reservations.PathLevels

/-!
# Fractional bases and the minimum-weight exchange in Section 6

The abstract version only uses simultaneous rank attainment on
nested sets. Reflecting the edge costs about a common upper bound
turns minimum cost into maximum height, with no sign restriction.
The graphic instance retains edge labels after contraction by H.
-/
noncomputable section
namespace Reservations.Paths.Graphic
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2500000

section Abstract
variable {α : Type*} [DecidableEq α] {E T : Finset α}

omit [DecidableEq α] in
/-- Weighted version of the finite height identity. -/
theorem fractional_layers {D : Finset ℝ} {w : ℝ → ℝ} (h p : α → ℝ)
    (hs : ∀ s ∈ D, (∑ t ∈ D, if t ≤ s then w t else 0) = s)
    (he : ∀ i ∈ E, h i ∈ D) :
    (∑ t ∈ D, w t * (∑ e ∈ E.filter (fun i => t ≤ h i), p e)) =
      ∑ e ∈ E, p e * h e := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  conv_rhs => rw [← hs _ (he i hi),mul_sum]
  refine sum_congr rfl fun t _ => ?_
  split <;> simp [mul_comm]

/-- A set matching or exceeding the fractional mass on every upper
level set has at least the fractional total height. -/
theorem fractional_height (h p : α → ℝ)
    (hn : ∀ e ∈ E, 0 ≤ h e)
    (dom : ∀ t : ℝ, (∑ e ∈ E.filter (fun i => t ≤ h i), p e) ≤
      ((T ∩ E.filter (fun i => t ≤ h i)).card:ℝ)) :
    (∑ e ∈ E, p e * h e) ≤ ∑ e ∈ T ∩ E, h e := by
  let D := E.image h
  have nn (t) (ht : t ∈ D) : 0 ≤ t := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact hn e he
  obtain ⟨w,hw,hs⟩ := finite_layers D nn
  have mem (i) (hi : i ∈ E) : h i ∈ D := mem_image_of_mem h hi
  have wt := fractional_layers h p hs mem
  have unit := layer_count (E:=T ∩ E) (u:=h) hs (fun i hi => mem i (mem_inter.mp hi).2)
  rw [←wt,←unit]
  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hw t ht)
  simpa only [count,inter_filter] using dom t

/-- Any family admitting simultaneous greedy bases on chains rounds a
fractional base with no increase in a prescribed linear objective. -/
theorem fractional_minimum (E : Finset α) (r : Finset α → ℝ) (P : Finset α → Prop)
    (greedyBasis : ∀ h : α → ℝ, ∃ T, P T ∧
      ∀ t : ℝ, ((T ∩ E.filter (fun i => t ≤ h i)).card:ℝ) =
        r (E.filter (fun i => t ≤ h i)))
    (M p : α → ℝ) (bound : ∀ S ⊆ E, (∑ e ∈ S, p e) ≤ r S)
    (total : (∑ e ∈ E, p e) = r E) :
    ∃ T, P T ∧ (∑ e ∈ T ∩ E, M e) ≤ ∑ e ∈ E, p e * M e := by
  let C := ∑ e ∈ E, |M e|
  let h := fun e => C - M e
  have hn (e) (he : e ∈ E) : 0 ≤ h e :=
    sub_nonneg.mpr ((le_abs_self _).trans
      (single_le_sum (s:=E) (f:=fun i => |M i|) (fun _ _ => abs_nonneg _) he))
  obtain ⟨T,ht,ranked⟩ := greedyBasis h
  refine ⟨T,ht,?_⟩
  have mass := ranked 0
  rw [filter_true_of_mem hn,←total] at mass
  have cost := fractional_height (T:=T) h p hn
    (fun t => (bound _ (filter_subset _ _)).trans_eq (ranked t).symm)
  unfold h at cost
  simp only [mul_sub,sum_sub_distrib,←sum_mul,sum_const,nsmul_eq_mul,mass] at cost
  exact (sub_le_sub_iff_left _).mp cost

end Abstract

variable {m : ℕ} {H E : Labels m}

/-- Minimum-cost graphic rounding after contracting H. -/
theorem fractional_forest (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E)
    (M p : Vec m) (bound : ∀ S ⊆ E, (∑ e ∈ S, p e) ≤ rank H S)
    (total : (∑ e ∈ E, p e) = rank H E) :
    ∃ T, Forest T (H ∪ E) ∧ spans T H ∧
      (∑ e ∈ T ∩ E, M e) ≤ ∑ e ∈ E, p e * M e := by
  have chooseTree (h : Vec m) :
      ∃ T, (Forest T (H ∪ E) ∧ spans T H) ∧
        ∀ t : ℝ, ((T ∩ above E h t).card:ℝ) = rank H (above E h t) := by
    obtain ⟨T,g⟩ := greedy (H:=H) (B:=E) (L:=H ∪ E) hf Subset.rfl Subset.rfl h
    refine ⟨T,⟨g.toForest,g.pre⟩,fun t => ?_⟩
    have sub : above E h t ⊆ E := filter_subset _ _
    exact g.toForest.relative hf subset_union_left (sub.trans subset_union_right)
      g.pre (g.level t) (hd.mono_right sub)
  obtain ⟨T,⟨ht,hs⟩,price⟩ := fractional_minimum E (rank H)
    (fun T => Forest T (H ∪ E) ∧ spans T H) chooseTree M p bound total
  exact ⟨T,ht,hs,price⟩

/-- In the exchange ledger the complement of the chosen tree frees
the desired sum of ordinary end allowances. -/
theorem fractional_exchange (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E)
    (M p : Vec m) (bound : ∀ S ⊆ E, (∑ e ∈ S, p e) ≤ rank H S)
    (total : (∑ e ∈ E, p e) = rank H E) :
    ∃ T, Forest T (H ∪ E) ∧ spans T H ∧
      (∑ e ∈ E, (1-p e)*M e) ≤ ∑ e ∈ E \ T, M e := by
  obtain ⟨T,ht,hs,cost⟩ := fractional_forest hf hd M p bound total
  refine ⟨T,ht,hs,?_⟩
  have parts := sum_inter_add_sum_sdiff E T M
  rw [inter_comm] at parts
  simp only [sub_mul,one_mul,sum_sub_distrib]
  linarith only [parts,cost]

end Reservations.Paths.Graphic
#print axioms Reservations.Paths.Graphic.fractional_minimum
#print axioms Reservations.Paths.Graphic.fractional_forest
#print axioms Reservations.Paths.Graphic.fractional_exchange
