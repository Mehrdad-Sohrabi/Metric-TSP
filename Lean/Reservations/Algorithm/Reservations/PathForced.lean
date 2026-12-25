import Reservations.PathSearchCost

/-!
# Prescriptions as a mandatory prefix and pair completions
-/
noncomputable section
namespace Reservations.Paths.Search
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
set_option maxHeartbeats 1400000

variable {m n : ℕ} {F B T : Labels m} {p : Vec m} {x : Vec n}

theorem prescribed_kruskal (hf : F ⊆ TSPGap.edgeFinset m)
    (hp : ∀ e ∈ F, 0 ≤ p e) (hb : B ⊆ F) (h0 : ∀ e ∈ B, p e = 0)
    (ha : (edgeGraph B).IsAcyclic) :
    ∃ T, SearchTree F p T ∧ B ⊆ T := by
  let S := F.powerset.filter (fun X => X = F ∨ X = B ∨ ∃ t, X = below F p t)
  have hs : F ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,.inl rfl⟩
  have hB : B ∈ S := mem_filter.mpr ⟨mem_powerset.mpr hb,.inr (.inl rfl)⟩
  have hh (t : ℝ) : below F p t ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),.inr (.inr ⟨t,rfl⟩)⟩
  have sub X (h : X ∈ S) : X ⊆ F := mem_powerset.mp (mem_filter.mp h).1
  have comp (t : ℝ) : B ⊆ below F p t ∨ below F p t ⊆ B := by
    rcases lt_or_ge 0 t with h|h
    · exact .inl fun e he => mem_filter.mpr ⟨hb he,(h0 _ he).trans_lt h⟩
    exact .inr fun e he => False.elim ((hp e (mem_filter.mp he).1).not_gt
      ((mem_filter.mp he).2.trans_le h))
  have chain : ∀ A ∈ S, ∀ C ∈ S, A ⊆ C ∨ C ⊆ A := by
    intro A hA C hC
    rcases (mem_filter.mp hA).2 with rfl | rfl | ⟨t,rfl⟩
    · exact .inr (sub _ hC)
    · rcases (mem_filter.mp hC).2 with rfl | rfl | ⟨u,rfl⟩
      · exact .inl hb
      · exact .inl Subset.rfl
      · exact comp _
    rcases (mem_filter.mp hC).2 with rfl | rfl | ⟨u,rfl⟩
    · exact .inl (sub _ hA)
    · exact (comp _).symm
    rcases le_total t u with h|h
    · exact .inl (fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans_le h⟩)
    · exact .inr (fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans_le h⟩)
  obtain ⟨T,hT,ht,hr⟩ := exists_acyclic_of_chain S (fun X h => (sub X h).trans hf) chain
  have htf : T ⊆ F := by
    intro e he
    obtain ⟨X,hX,h⟩ := mem_biUnion.mp (hT he)
    exact sub X hX h
  have h := hr F hs
  rw [inter_eq_left.mpr htf] at h
  refine ⟨T,⟨htf,ht,h,fun t => hr _ (hh t)⟩,?_⟩
  have hc := card_add_numComp_of_isAcyclic (hb.trans hf) ha
  have h' := card_add_numComp_of_isAcyclic (inter_subset_right.trans (hb.trans hf))
    (isAcyclic_of_subset (show T ∩ B ⊆ T from inter_subset_left) ht)
  rw [numComp_eq_of_reachable_eq (hr B hB)] at h'
  exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by omega : B.card ≤ (T ∩ B).card))

end Reservations.Paths.Search
