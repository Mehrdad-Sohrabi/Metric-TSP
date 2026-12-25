import Reservations.PathStrings

/-!
# Relative graphic rank after contracting a forest
All edge sets retain their original labels. This avoids identifying
parallel edges created by the contractions. The chain argument also
proves the monotonicity needed for simultaneous direct-edge ranks.
-/
noncomputable section
namespace Reservations.Paths.Graphic
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1600000

variable {m : ℕ} {F T H S A B : Labels m}

def rank (H A : Labels m) := (numComp H : ℝ)-numComp (H ∪ A)

def spans (T F : Labels m) :=
  (edgeGraph (T ∩ F)).Reachable = (edgeGraph F).Reachable

structure Forest (T F : Labels m) : Prop where
  sub : T ⊆ F
  acyclic : (edgeGraph T).IsAcyclic
  reach : (edgeGraph T).Reachable = (edgeGraph F).Reachable

theorem chain {C : Finset (Labels m)} (hf : F ⊆ TSPGap.edgeFinset m)
    (h : F ∈ C) (hs : ∀ A ∈ C, A ⊆ F)
    (hc : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) :
    ∃ T, Forest T F ∧ ∀ A ∈ C, spans T A := by
  obtain ⟨T,ht,ha,hr⟩ := exists_acyclic_of_chain C (fun A h => (hs _ h).trans hf) hc
  have hh : T ⊆ F := by
    intro e he
    obtain ⟨A,hA,he⟩ := mem_biUnion.mp (ht he)
    exact hs _ hA he
  have hb := hr _ h
  rw [inter_eq_left.mpr hh] at hb
  exact ⟨T,⟨hh,ha,hb⟩,hr⟩

theorem Forest.count (h : Forest T F) (hf : F ⊆ TSPGap.edgeFinset m) :
    (T.card:ℝ)+numComp F = m := by
  have hh := card_add_numComp_of_isAcyclic (h.sub.trans hf) h.acyclic
  rw [numComp_eq_of_reachable_eq h.reach] at hh
  exact_mod_cast hh

theorem Forest.restrict (h : Forest T F) (ha : spans T A) : Forest (T ∩ A) A :=
  ⟨inter_subset_right,isAcyclic_of_subset inter_subset_left h.acyclic,ha⟩

theorem Forest.contains (h : Forest T F) (hf : F ⊆ TSPGap.edgeFinset m)
    (ha : A ⊆ F) (hs : spans T A) (hac : (edgeGraph A).IsAcyclic) : A ⊆ T := by
  have hA : Forest A A := ⟨Subset.rfl,hac,rfl⟩
  have hh := ((h.restrict hs).count (ha.trans hf)).trans (hA.count (ha.trans hf)).symm
  have heq : (T ∩ A).card = A.card := by exact_mod_cast add_right_cancel hh
  exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right heq.ge)

theorem extend (hf : F ⊆ TSPGap.edgeFinset m) (ha : A ⊆ F) (hac : (edgeGraph A).IsAcyclic) :
    ∃ T, Forest T F ∧ A ⊆ T := by
  have hs : ∀ B ∈ ({A,F} : Finset (Labels m)), B ⊆ F := by
    intro B h
    simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl
    · exact ha
    exact Subset.rfl
  have hc : ∀ X ∈ ({A,F} : Finset (Labels m)), ∀ Y ∈ ({A,F} : Finset (Labels m)),
      X ⊆ Y ∨ Y ⊆ X := by
    intro X hX Y hY
    simp only [mem_insert,mem_singleton] at hX; rcases hX with rfl|rfl
    · simp only [mem_insert,mem_singleton] at hY; rcases hY with rfl|rfl
      · exact .inl Subset.rfl
      exact .inl ha
    exact .inr (hs _ hY)
  obtain ⟨T,hT,h⟩ := chain hf (by simp) hs hc
  exact ⟨T,hT,hT.contains hf ha (h A (by simp)) hac⟩

theorem rank_le (hf : F ⊆ TSPGap.edgeFinset m) (ha : A ⊆ F)
    (hac : (edgeGraph A).IsAcyclic) : (A.card:ℝ)+numComp F ≤ m := by
  obtain ⟨T,hT,ht⟩ := extend hf ha hac
  exact (add_le_add (Nat.cast_le.mpr (card_le_card ht)) le_rfl).trans_eq (hT.count hf)

theorem Forest.relative (h : Forest T F) (hf : F ⊆ TSPGap.edgeFinset m) (hh : H ⊆ F)
    (hb : B ⊆ F) (hs : spans T H) (hs' : spans T (H ∪ B)) (hd : Disjoint H B) :
    ((T ∩ B).card:ℝ) = rank H B := by
  have h₁ := (h.restrict hs).count (hh.trans hf)
  have h₂ := (h.restrict hs').count ((union_subset hh hb).trans hf)
  rw [inter_union_distrib_left,card_union_of_disjoint
    (hd.mono inter_subset_right inter_subset_right),Nat.cast_add] at h₂
  unfold rank
  linarith only [h₁,h₂]

end Reservations.Paths.Graphic
