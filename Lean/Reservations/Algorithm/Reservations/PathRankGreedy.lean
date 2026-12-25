import Reservations.PathMatroid

/-!
# Greedy forests with an initial and a final priority
Contract H, take a maximum-height forest on B, then as many edges
as possible in L, and extend to the whole graph F.
-/
noncomputable section
namespace Reservations.Paths.Graphic
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1800000

variable {m : ℕ} {F T H L A B : Labels m} {h : Vec m}

def above (B : Labels m) (h : Vec m) (x : ℝ) := B.filter fun e => x ≤ h e

theorem above_mono (B : Labels m) (h : Vec m) {x y : ℝ} (hxy : x ≤ y) :
    above B h y ⊆ above B h x :=
  fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,hxy.trans (mem_filter.mp he).2⟩

def comparable (C : Finset (Labels m)) :=
  ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A

theorem adjoin {C : Finset (Labels m)} (hc : comparable C) (hs : ∀ A ∈ C, A ⊆ F) :
    comparable (insert F C) := by
  intro A ha B hb
  rcases mem_insert.mp ha with rfl|ha₁
  · rcases mem_insert.mp hb with rfl|hb
    · exact .inl Subset.rfl
    exact .inr (hs _ hb)
  rcases mem_insert.mp hb with rfl|hb
  · exact .inl (hs _ ha₁)
  exact hc _ ha₁ _ hb

structure Greedy (T F H B L : Labels m) (h : Vec m) : Prop extends Forest T F where
  pre : spans T H
  all : spans T (H ∪ B)
  mid : spans T L
  level : ∀ x, spans T (H ∪ above B h x)

theorem greedy (hf : F ⊆ TSPGap.edgeFinset m) (hh : H ∪ B ⊆ L) (hl : L ⊆ F) (h : Vec m) :
    ∃ T, Greedy T F H B L h := by
  let C := (H ∪ B).powerset.filter fun A => A = H ∨ ∃ x, A = H ∪ above B h x
  have hs (A) (h : A ∈ C) : A ⊆ H ∪ B := mem_powerset.mp (mem_filter.mp h).1
  have low (A) (h : A ∈ C) : H ⊆ A := by
    rcases (mem_filter.mp h).2 with rfl|⟨x,rfl⟩
    · exact Subset.rfl
    exact subset_union_left
  have hc : comparable C := by
    intro A ha D hd
    rcases (mem_filter.mp ha).2 with rfl|⟨x,rfl⟩
    · exact .inl (low _ hd)
    rcases (mem_filter.mp hd).2 with rfl|⟨y,rfl⟩
    · exact .inr (low _ ha)
    rcases le_total x y with h'|h'
    · exact .inr (union_subset_union Subset.rfl (above_mono _ _ h'))
    exact .inl (union_subset_union Subset.rfl (above_mono _ _ h'))
  have hs' : ∀ A ∈ insert (H ∪ B) C, A ⊆ L := by
    intro A ha
    exact (mem_insert.mp ha).elim (fun h => h.symm ▸ hh) (fun h => (hs _ h).trans hh)
  have hs'' : ∀ A ∈ insert L (insert (H ∪ B) C), A ⊆ F := by
    intro A ha
    exact (mem_insert.mp ha).elim (fun h => h.symm ▸ hl) (fun h => (hs' _ h).trans hl)
  have cmp := adjoin (adjoin (adjoin hc hs) hs') hs''
  obtain ⟨T,hT,ht⟩ := chain hf (mem_insert_self F _) (by
    intro A ha
    rcases mem_insert.mp ha with rfl|ha
    · exact Subset.rfl
    exact hs'' _ ha) cmp
  refine ⟨T,hT,ht _ ?_,ht _ (by simp),ht _ (by simp),fun x => ht _ ?_⟩
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_powerset.mpr subset_union_left,.inl rfl⟩)))
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union Subset.rfl (filter_subset _ _)),
        .inr ⟨x,rfl⟩⟩)))

end Reservations.Paths.Graphic
