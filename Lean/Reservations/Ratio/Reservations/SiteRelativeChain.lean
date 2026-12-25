import Reservations.SiteChronologyTree

/-!
# Spanning a nested family with prescribed edges

At each level suppose any acyclic extension of the prescribed internal
edges is compatible with all prescribed edges. This lets a single forest
keep the prescription while spanning each level internally.
-/
noncomputable section
namespace Reservations.Paths.Graphic
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2400000
variable {m : ℕ} {F A H T : Labels m}

theorem spans_of_prescribed_union (hT : Forest T F) (hf : F ⊆ TSPGap.edgeFinset m)
    (ha : A ⊆ F) (hh : H ⊆ F) (ht : A ⊆ T)
    (hs : spans T (A ∪ H))
    (hcompat : ∀ W ⊆ H, (edgeGraph W).IsAcyclic → A ∩ H ⊆ W →
      (edgeGraph (A ∪ W)).IsAcyclic) : spans T H := by
  obtain ⟨W,hw,keep⟩ := extend (hh.trans hf) (show T ∩ H ⊆ H from inter_subset_right)
    (isAcyclic_of_subset inter_subset_left hT.acyclic)
  have hc := hcompat W hw.sub hw.acyclic ((inter_subset_inter ht (Subset.refl _)).trans keep)
  have hsub : T ∩ (A ∪ H) ⊆ A ∪ W := by
    intro e he
    obtain ⟨het,hem⟩ := mem_inter.mp he
    rcases mem_union.mp hem with he|he
    · exact mem_union_left _ he
    exact mem_union_right _ (keep (mem_inter.mpr ⟨het,he⟩))
  have he : T ∩ (A ∪ H) = A ∪ W := by
    apply eq_of_subset_of_card_le hsub
    have hf' := (union_subset ha hh).trans hf
    have h₁ := rank_le hf' (union_subset_union (Subset.refl A) hw.sub) hc
    have h₂ := (hT.restrict hs).count hf'
    exact_mod_cast (show ((A ∪ W).card:ℝ) ≤ (T ∩ (A ∪ H)).card by linarith only [h₁,h₂])
  have ht' : W ⊆ T := by
    refine (show W ⊆ A ∪ W from subset_union_right).trans ?_
    rw [← he]
    exact inter_subset_left
  have hEq : T ∩ H = W := Subset.antisymm keep (subset_inter ht' hw.sub)
  rw [spans,hEq]
  exact hw.reach

theorem prescribed_chain (C : Finset (Labels m))
    (hf : F ⊆ TSPGap.edgeFinset m) (ha : A ⊆ F) (hA : (edgeGraph A).IsAcyclic)
    (hsub : ∀ H ∈ C, H ⊆ F)
    (hchain : ∀ H ∈ C, ∀ G ∈ C, H ⊆ G ∨ G ⊆ H)
    (hcompat : ∀ H ∈ C, ∀ W ⊆ H, (edgeGraph W).IsAcyclic → A ∩ H ⊆ W →
      (edgeGraph (A ∪ W)).IsAcyclic) :
    ∃ T, Forest T F ∧ A ⊆ T ∧ ∀ H ∈ C, spans T H := by
  let U := C.image (fun H => A ∪ H)
  let S := insert F (insert A U)
  have ua : ∀ B ∈ U, A ⊆ B := by
    intro B hB
    obtain ⟨H,_,rfl⟩ := mem_image.mp hB
    exact subset_union_left
  have sa : ∀ B ∈ S, A ⊆ B := by
    intro B hB
    rcases mem_insert.mp hB with rfl|hB
    · exact ha
    rcases mem_insert.mp hB with rfl|hB
    · exact Subset.refl _
    exact ua _ hB
  have sf : ∀ B ∈ S, B ⊆ F := by
    intro B hB
    rcases mem_insert.mp hB with rfl|hB
    · exact Subset.refl _
    rcases mem_insert.mp hB with rfl|hB
    · exact ha
    obtain ⟨H,hH,rfl⟩ := mem_image.mp hB
    exact union_subset ha (hsub H hH)
  have sc : ∀ B ∈ S, ∀ D ∈ S, B ⊆ D ∨ D ⊆ B := by
    intro B hB D hD
    rcases mem_insert.mp hB with he|hB'
    · exact .inr (he.symm ▸ sf D hD)
    rcases mem_insert.mp hD with he|hD'
    · exact .inl (he.symm ▸ sf B hB)
    rcases mem_insert.mp hB' with he|hB'
    · exact .inl (he.symm ▸ sa D hD)
    rcases mem_insert.mp hD' with he|hD'
    · exact .inr (he.symm ▸ sa B hB)
    obtain ⟨H,hH,rfl⟩ := mem_image.mp hB'
    obtain ⟨G,hG,rfl⟩ := mem_image.mp hD'
    exact (hchain H hH G hG).imp (union_subset_union (Subset.refl _))
      (union_subset_union (Subset.refl _))
  obtain ⟨T,hT,hs⟩ := chain hf (mem_insert_self F (insert A U)) sf sc
  have ht := hT.contains hf ha (hs _ (mem_insert_of_mem (mem_insert_self ..))) hA
  refine ⟨T,hT,ht,fun H hH => spans_of_prescribed_union hT hf ha (hsub H hH) ht ?_ (hcompat _ hH)⟩
  exact hs _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem (fun H => A ∪ H) hH)))

end Reservations.Paths.Graphic
