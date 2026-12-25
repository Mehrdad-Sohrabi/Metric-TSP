import Reservations.TreeExtra

/-!
# Competition for one exterior proposal

Disjoint children of P use disjoint portions of the cut of P, even with
parallel copies. A maximum-reward choice therefore retains at least a
1/21 fraction when every positive proposal requires a unique cut copy
and the parent has at most 21 exterior copies.
-/

noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing

variable {ι : Type} {n : ℕ}

theorem outer_in_cut {P U : Shore n} (hu : U ⊆ P) :
    outer P U ⊆ cutEdges P := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_betweenEdges_pair.mp he with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact mem_cutEdges_pair.mpr (.inl ⟨hu ha, mem_compl.mp hb⟩)
    · exact mem_cutEdges_pair.mpr (.inr ⟨hu hb, mem_compl.mp ha⟩)

theorem outer_apart {P U V : Shore n} (hu : U ⊆ P) (sep : Disjoint U V) :
    Disjoint (outer P U) (outer P V) := by
  apply disjoint_left.mpr
  intro e he hf
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_betweenEdges_pair.mp he with ⟨ha,_⟩ | ⟨hb,_⟩
    · rcases mem_betweenEdges_pair.mp hf with ⟨hv,_⟩ | ⟨_,ho⟩
      · exact disjoint_left.mp sep ha hv
      · exact mem_compl.mp ho (hu ha)
    · rcases mem_betweenEdges_pair.mp hf with ⟨_,ho⟩ | ⟨hv,_⟩
      · exact mem_compl.mp ho (hu hb)
      · exact disjoint_left.mp sep hb hv

theorem count_cons_label (e : Label n) (G : Edges n) (S : Finset (Label n)) :
    count (e ::ₘ G) S = (if e ∈ S then 1 else 0) + count G S := by
  unfold count
  by_cases h : e ∈ S
  · rw [Multiset.filter_cons_of_pos _ h, Multiset.card_cons, ite_eq_left h, Nat.add_comm]
  · rw [Multiset.filter_cons_of_neg _ h, ite_eq_right h, zero_add]

/-- Each exterior occurrence contributes to at most one child. -/
theorem sum_outer_count (G : Edges n) (D : Finset ι) (U : ι → Shore n) (P : Shore n)
    (hchild : ∀ i ∈ D, U i ⊆ P)
    (sep : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (U i) (U j)) :
    ∑ i ∈ D, count G (outer P (U i)) ≤ count G (cutEdges P) := by
  classical
  induction G using Multiset.induction_on with
  | empty => simp [count]
  | cons e G ih =>
    simp only [count_cons_label, sum_add_distrib]
    apply add_le_add _ ih
    by_cases h : ∃ i ∈ D, e ∈ outer P (U i)
    · obtain ⟨i, hi, he⟩ := h
      rw [sum_eq_single_of_mem i hi, ite_eq_left he,
        ite_eq_left (outer_in_cut (hchild i hi) he)]
      intro j hj hne
      exact ite_eq_right (disjoint_left.mp
        (outer_apart (hchild i hi) (sep i hi j hj hne.symm)) he)
    · rw [sum_eq_zero fun i hi => ite_eq_right (fun he => h ⟨i,hi,he⟩)]
      exact Nat.zero_le _

theorem competition (G : Edges n) (D : Finset ι) (U : ι → Shore n) (P : Shore n)
    (hchild : ∀ i ∈ D, U i ⊆ P)
    (sep : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (U i) (U j))
    (r : ι → ℝ) (hn : ∀ i ∈ D, 0 ≤ r i)
    (hit : ∀ i ∈ D, 0 < r i → count G (outer P (U i)) = 1 ∧ count G (cutEdges P) ≤ 21)
    (ne : D.Nonempty) : ∃ i ∈ D, (∑ j ∈ D, r j) ≤ 21 * r i := by
  obtain ⟨i, hi, best⟩ := D.exists_max_image r ne
  refine ⟨i, hi, ?_⟩
  have hsum : ∑ j ∈ D, (count G (outer P (U j)) : ℝ) ≤ (count G (cutEdges P) : ℝ) := by
    exact_mod_cast sum_outer_count G D U P hchild sep
  calc
    _ ≤ ∑ j ∈ D, (count G (outer P (U j)) : ℝ) * r i := by
      refine sum_le_sum fun j hj => ?_
      rcases (hn j hj).eq_or_lt with h0 | hp
      · rw [← h0]
        exact mul_nonneg (Nat.cast_nonneg _) (hn i hi)
      · rw [(hit j hj hp).1, Nat.cast_one, one_mul]
        exact best j hj
    _ ≤ (count G (cutEdges P) : ℝ) * r i := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hsum (hn i hi)
    _ ≤ 21 * r i := by
      rcases (hn i hi).eq_or_lt with h0 | hp
      · rw [← h0, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hit i hi hp).2) hp.le

end Reservations.Exterior.Exchange
#print axioms Reservations.Exterior.Exchange.competition
