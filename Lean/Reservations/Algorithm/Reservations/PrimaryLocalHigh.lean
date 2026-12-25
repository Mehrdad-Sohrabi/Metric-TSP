import Reservations.PrimaryLocalGeometry
/-!
# All high two-representation records in §13

The certificate includes the actual count cap and the source predicates.
Only the slot and child axioms of the occurrence system are used.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel
open Finset Parity Classical LocalBits
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}
    (P : ResidualPair D (row q)) (reg : D.Regular) (hh : D.Distinct) (rest : D.ChildRestriction)
    (hz : Z j = .single q)

include hh rest in
theorem form_record (t : Shape) (eq : D.mark q.i = value P t)
    (own : t = .fu → ∃ y, D.mark y = row q) : HighRecord Z q t.raw := by
  refine ⟨fun h => ?_,fun h _ => ?_,fun h lower => ?_⟩
  · cases t <;> try contradiction
    · exact ⟨P,.CHK,Or.inl rfl,eq⟩
    · exact ⟨P,.FHK,Or.inr (.inl rfl),eq⟩
    · refine ⟨P,.UHK,Or.inr (.inr (.inl rfl)),eq.trans ?_⟩
      simp only [value,Shape.form,ResidualPair.form,RecordForm.expr]
      ac_rfl
    refine ⟨P,.UJHK,Or.inr (.inr (.inr rfl)),eq.trans ?_⟩
    simp only [value,Shape.form,ResidualPair.form,RecordForm.expr]
    ac_rfl
  · cases t <;> try contradiction
    · exact ⟨P,.inr (.inl eq)⟩
    exact ⟨P,.inr (.inr eq)⟩
  · cases t <;> try contradiction
    · exact ⟨P,.inl eq⟩
    · exact ⟨P,.inr (.inl eq)⟩
    · have low : D.mark q.i = D.value P.k P.d + D.value P.z P.f := eq.trans (add_comm _ _)
      refine ⟨P,.inr (.inr ⟨?_,P.rule_three_layout hh Z rest low (own rfl)⟩)⟩
      conv => rhs; lhs; rw [P.left]
      rw [low,P.owner,add_assoc (D.value P.k _),←add_assoc (D.value P.t _),double_zero,zero_add]
    · exact (pivot_h P hh P.d (eq.trans (add_comm _ _)) lower).elim
    · exfalso
      apply pivot_h P hh (!P.d) _ lower
      rw [eq,← D.mark_partner,P.owner]
      simp only [value,Shape.form]
      ac_rfl
    · exact (pivot_k P hh P.d (eq.trans (add_comm _ _)) lower).elim
    exfalso
    apply pivot_k P hh (!P.d) _ lower
    rw [eq,← D.mark_partner,P.owner]
    simp only [value,Shape.form]
    ac_rfl

include reg hh in
theorem panel_below (hi : D.height (D.mark q.k) = D.ht q.i) : D.ht P.k < D.ht q.i := by
  have lo : D.Top (D.ht q.i) (D.mark q.k) := hi ▸ D.height_top reg (hh.nz q.k)
  have bound : D.ht P.k ≤ D.ht q.i := by
    by_contra! h
    have low : D.Below (D.ht P.k) (row q) := by
      exact D.below_add (below_of_top_lt lo h) (below_of_top_lt (D.top _ _) h)
    exact lt_irrefl _ (D.lower_top P.top low)
  apply bound.lt_of_ne
  intro he
  have h := D.inj he
  have off : D.Nonslot (row q + D.value q.i q.b) := by
    rw [row,add_assoc,double_zero,add_zero]
    exact hh.sep _
  have first := other_bit off P.left h
  have second := other_bit off P.right h
  exact (show ∀ b : Bool, (!b) ≠ b by decide) P.d (second.trans first.symm)

structure HighTally (Z : D.Family) (q : D.SinglePair j) (N : ℕ) : Prop where
  count : remainingCount Z q ≤ (N : ℝ)
  cap : N ≤ 2016
  grid : N ≤ 1920 ∨ N = 1952 ∨ N = 1984 ∨ N = 2016
  exceptional : HighRecord Z q N
  short : shortUpper q → ShortRecord q N

include reg hh rest hz in
theorem high_counts (tw : twice D (row q)) (hi : D.height (D.mark q.k) = D.ht q.i) :
    ∃ N : ℕ, HighTally Z q N := by
  obtain ⟨P⟩ := tw.pair
  have lt := panel_below P reg hh hi
  rcases selected hh P lt with ⟨t,eq⟩|free
  · by_cases own : t = .fu → ∃ y, D.mark y = row q
    · refine ⟨t.raw,census_known P lt reg hh rest hz t eq own,?_,?_,
        form_record P hh rest t eq own,fun sh h => ⟨P,short_four P reg hh sh eq h⟩⟩
      all_goals cases t <;> decide
    push Not at own
    obtain ⟨rfl,no⟩ := own
    refine ⟨1120,?_,by decide,by decide,by simp [HighRecord],by simp [ShortRecord]⟩
    norm_num
    exact census_unowned P lt reg hh rest hz eq (by simpa using no)
  refine ⟨1984,?_,by decide,by decide,⟨by simp,fun _ _ => ⟨P,.inl free⟩,by simp⟩,by simp [ShortRecord]⟩
  norm_num
  exact census_free P lt reg hh rest hz free

#print axioms high_counts
end Reservations.Selection.System.Transfer.UpperPanel
