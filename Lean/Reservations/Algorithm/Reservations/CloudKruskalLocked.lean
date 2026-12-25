import Reservations.CloudKruskal

/-! # Preserving zero-cost labels during fractional rounding -/
noncomputable section
namespace Reservations.Paths.Graphic
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2000000
variable {m : ℕ} {E H Z : Labels m}

theorem fractional_locked_exchange (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E)
    (hz : Z ⊆ E) (ac : (edgeGraph (H ∪ Z)).IsAcyclic)
    (M p : Vec m) (nn : ∀ e ∈ E, 0 ≤ M e) (free : ∀ e ∈ Z, M e = 0)
    (bound : ∀ S ⊆ E, (∑ e ∈ S, p e) ≤ rank H S)
    (total : (∑ e ∈ E, p e) = rank H E) :
    ∃ T, Forest T (H ∪ E) ∧ H ∪ Z ⊆ T ∧
      (∑ e ∈ E, (1-p e)*M e) ≤ ∑ e ∈ E \ T, M e := by
  let C := ∑ e ∈ E, M e
  let h := fun e => C-M e
  let h' := fun e => if e ∈ Z then C+1 else h e
  have nonneg (e) (he : e ∈ E) : 0 ≤ h e := sub_nonneg.mpr (single_le_sum nn he)
  have cap (e) (he : e ∈ E) : h e ≤ C := sub_le_self _ (nn e he)
  have hi : above E h' (C+1) = Z := by
    ext e
    rw [above,mem_filter]
    by_cases he : e ∈ Z
    · exact iff_of_true ⟨hz he,by simp [h',he]⟩ he
    refine iff_of_false (fun hit => ?_) he
    have low := hit.2
    rw [show h' e = h e from ite_eq_right he] at low
    linarith only [low,cap _ hit.1]
  obtain ⟨T,g⟩ := greedy (H:=H) (B:=E) (L:=H ∪ E) hf Subset.rfl Subset.rfl h'
  have fixed := g.level (C+1)
  rw [hi] at fixed
  refine ⟨T,g.toForest,g.toForest.contains hf (union_subset_union Subset.rfl hz) fixed ac,?_⟩
  have mass := g.toForest.relative hf subset_union_left subset_union_right g.pre g.all hd
  rw [←total] at mass
  have low (t : ℝ) : (∑ e ∈ above E h t, p e) ≤ ((T ∩ above E h t).card:ℝ) := by
    rcases le_or_gt t C with le|gt
    · have eq : above E h' t = above E h t := by
        ext e
        rw [above,above,mem_filter,mem_filter]
        apply and_congr_right
        intro he
        by_cases hit : e ∈ Z
        · rw [show h' e = C+1 from ite_eq_left hit,
            show h e = C by rw [show h e = C-M e from rfl,free e hit,sub_zero]]
          exact iff_of_true (le.trans (le_add_of_nonneg_right zero_le_one)) le
        rw [show h' e = h e from ite_eq_right hit]
      have level := g.level t
      rw [eq] at level
      have sub : above E h t ⊆ E := filter_subset _ _
      exact (bound _ sub).trans_eq
        (g.toForest.relative hf subset_union_left (sub.trans subset_union_right)
          g.pre level (hd.mono_right sub)).symm
    have empty : above E h t = ∅ :=
      filter_eq_empty_iff.mpr fun _ he => not_le.mpr ((cap _ he).trans_lt gt)
    simp [empty]
  have price := fractional_height (T:=T) h p nonneg low
  unfold h at price
  simp only [mul_sub,sum_sub_distrib,←sum_mul,sum_const,nsmul_eq_mul,mass] at price
  have parts := sum_inter_add_sum_sdiff E T M
  rw [inter_comm] at parts
  simp only [sub_mul,one_mul,sum_sub_distrib]
  linarith only [parts,price]

/-- The fixed strings already supply their exchange contribution. -/
theorem fractional_locked_paid (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E)
    (hz : Z ⊆ E) (ac : (edgeGraph (H ∪ Z)).IsAcyclic)
    (M p : Vec m) (nn : ∀ e ∈ E, 0 ≤ M e) (pn : ∀ e ∈ E, 0 ≤ p e)
    (bound : ∀ S ⊆ E, (∑ e ∈ S, p e) ≤ rank H S)
    (total : (∑ e ∈ E, p e) = rank H E) :
    ∃ T, Forest T (H ∪ E) ∧ H ∪ Z ⊆ T ∧
      (∑ e ∈ E, (1-p e)*M e) ≤ ∑ e ∈ (E \ T) ∪ Z, M e := by
  let M' := fun e => if e ∈ Z then 0 else M e
  have n' (e) (he : e ∈ E) : 0 ≤ M' e := by
    unfold M'
    split
    · exact le_rfl
    exact nn e he
  obtain ⟨T,tree,keep,price⟩ := fractional_locked_exchange hf hd hz ac M' p n'
    (fun e he => ite_eq_left he) bound total
  have zt : Z ⊆ T := subset_union_right.trans keep
  refine ⟨T,tree,keep,?_⟩
  have disj : Disjoint (E \ T) Z :=
    disjoint_left.mpr fun _ he h => (mem_sdiff.mp he).2 (zt h)
  rw [sum_union disj]
  have free (e) (he : e ∈ E \ T) : M' e = M e :=
    ite_eq_right fun hit => (mem_sdiff.mp he).2 (zt hit)
  rw [sum_congr rfl free] at price
  have fixed : (∑ e ∈ Z, (1-p e)*M e) ≤ ∑ e ∈ Z, M e :=
    sum_le_sum fun e he => by linarith only [mul_nonneg (pn e (hz he)) (nn e (hz he))]
  have rest : (∑ e ∈ E \ Z, (1-p e)*M e) = ∑ e ∈ E, (1-p e)*M' e := by
    rw [←sum_sdiff hz (f:=fun e => (1-p e)*M' e)]
    rw [sum_eq_zero (s:=Z) (fun e he => by simp [M',he]),add_zero]
    exact sum_congr rfl fun e he => by simp [M',(mem_sdiff.mp he).2]
  rw [←sum_sdiff hz (f:=fun e => (1-p e)*M e),rest]
  exact add_le_add price fixed

end Reservations.Paths.Graphic
#print axioms Reservations.Paths.Graphic.fractional_locked_exchange
#print axioms Reservations.Paths.Graphic.fractional_locked_paid
