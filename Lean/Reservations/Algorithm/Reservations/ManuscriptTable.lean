import Reservations.ManuscriptWitnesses

/-!
# Correctness of the witness table in §13
The designations share their exclusions and use independent words.
-/
noncomputable section
namespace Reservations.Selection.System.Doubled
open Finset Parity Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} (h : D.Doubled j)

theorem witness_sound (hh : D.Distinct) {O : Finset A}
    (ho : ∀ c ∈ O, ∃ i e, D.ht i < D.ht j ∧ c = D.value i e)
    {a : A} {ω : TrialWords J} {ds : Bool} (ha : a ∈ h.witnesses (D.forcedW O j) ω ds) :
    ∃ i, D.mark j + a = D.raw i := by
  have mem : a ∈ h.firstPair ∨ a ∈ h.otherPair := by
    unfold witnesses at ha
    split at ha
    · exact .inl ha
    split at ha
    · exact .inr ha
    split at ha
    · exact h.forced_in_pair hh ho ha
    next k e he =>
      split at ha
      · rcases mem_insert.mp ha with rfl|ha
        · exact mem_union.mp (h.optional_mem he).2
        · exact h.forced_in_pair hh ho ha
      exact h.forced_in_pair hh ho ha
  exact mem.elim h.left_agree h.right_agree

variable [Fintype J]
theorem witness_table (hh : D.Distinct) (O : Finset A) (ht : O.card ≤ 2)
    (ho : ∀ c ∈ O, ∃ i e, D.ht i < D.ht j ∧ c = D.value i e)
    (T : TrialWords J → PaperTests J A) (ds : Bool)
    (opp : ∀ ω, (T ω).opp j ds = O)
    (excl : ∀ ω, ∀ S ∈ (T ω).excl j, D.mark h.i ∈ S)
    (wit : ∀ ω, (T ω).wit j ds = h.witnesses (D.forcedW O j) ω ds) :
    D.DoubleTableP h TrialWords.weight T ds := by
  refine ⟨O,opp,ho,excl,?_⟩
  simp only [wit]
  let S := D.forcedW O j
  by_cases left : S ⊆ h.firstPair
  · left
    intro ω
    exact .inl ⟨left,by rw [witnesses, ite_eq_left left]; exact Subset.rfl⟩
  by_cases right : S ⊆ h.otherPair
  · left
    intro ω
    exact .inr ⟨right,by rw [witnesses,ite_eq_right left,ite_eq_left right];exact Subset.rfl⟩
  have hc : S.card = 2 := ((h.pair_or_two hh ht ho).resolve_left left).resolve_left right
  right
  refine ⟨hc,?_⟩
  have possible : ∃ k e, D.ht k < D.ht j ∧ D.value k e ∉ S := by
    by_contra! no
    have le : h.firstPair ⊆ S := by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact no _ _ h.top
      rw [mem_singleton.mp ha]
      exact no _ _ (h.lt.trans h.top)
    have eq : h.firstPair.card = 2 :=
      card_pair (D.value_ne_htP _ _ (fun e => (ne_of_lt h.lt) (congrArg D.ht e.symm)))
    exact left (eq_of_subset_of_card_le le (by omega)).symm.subset
  by_cases use : ∃ k e, h.supplement S = some (k,e) ∧ D.value k e ∉ S
  · obtain ⟨k,e,he,hn⟩ := use
    refine ⟨k,e,fun eq => (ne_of_lt (h.optional_mem he).1) (congrArg D.ht eq.symm),?_,?_,?_⟩
    · intro ω
      refine ⟨h.includes_forced ..,?_⟩
      rw [witnesses,ite_eq_right left,ite_eq_right right,he];dsimp only
      split
      · exact Subset.rfl
      · exact subset_insert ..
    · intro hp
      have np : h.supplement S = none := by change S = h.partners at hp; rw [supplement,ite_eq_left hp]
      exact (by rw [np] at he; contradiction)
    · rw [← TrialWords.probability j ds]
      refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ind_imp ?_) (TrialWords.weight_pos _).le
      rw [witnesses,ite_eq_right left,ite_eq_right right,he];dsimp only
      split
      · exact fun _ => by assumption
      exact fun ht => (hn ht).elim
  obtain ⟨k,e,lt,hn⟩ := possible
  have stay (ω : TrialWords J) : h.witnesses S ω ds = S := by
    rw [witnesses,ite_eq_right left,ite_eq_right right]
    split
    · rfl
    next k' e' he =>
      split
      · exact insert_eq_of_mem (by by_contra hne; exact use ⟨_,_,he,hne⟩)
      rfl
  refine ⟨k,e,fun eq => (ne_of_lt lt) (congrArg D.ht eq.symm),?_,?_,?_⟩
  · intro ω
    rw [stay]
    exact ⟨Subset.rfl,subset_insert ..⟩
  · intro _ ω
    rw [stay]
    exact hn
  · dsimp only [S] at stay; simp only [stay]
    change (∑ ω : TrialWords J, TrialWords.weight ω * ind (D.value k e ∈ S)) ≤ _
    norm_num [ind,hn]

end Reservations.Selection.System.Doubled
