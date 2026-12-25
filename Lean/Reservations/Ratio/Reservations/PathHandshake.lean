import Reservations.PathFields

/-!
# Counting internal and external incidences of a connected set
The argument grows a connected subset one edge at a time. All counts
are over directed incidences and so include both ends of an edge.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical
set_option maxHeartbeats 1700000

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {A J C : Finset V} {u v : V}

def directed (G : SimpleGraph V) (A B : Finset V) :=
  (A ×ˢ B).filter fun e => G.Adj e.1 e.2

omit [DecidableEq V] in
theorem directed_mem {B : Finset V} :
    (u,v) ∈ directed G A B ↔ u ∈ A ∧ v ∈ B ∧ G.Adj u v := by
  simp only [directed,mem_filter,mem_product]
  tauto

omit [DecidableEq V] in
theorem directed_count (G : SimpleGraph V) (A B : Finset V) :
    (directed G A B).card = ∑ u ∈ A, (B.filter (G.Adj u)).card := by
  simp only [directed,card_filter, sum_product]

theorem directed_insert (hu : u ∈ C) (hv : v ∉ C) (he : G.Adj u v) :
    (directed G C C).card + 2 ≤ (directed G (insert v C) (insert v C)).card := by
  have hn : (u,v) ∉ directed G C C := fun h => hv (directed_mem.mp h).2.1
  have hn' : (v,u) ∉ directed G C C := fun h => hv (directed_mem.mp h).1
  have hd : (u,v) ≠ (v,u) := fun h => he.ne (congrArg Prod.fst h)
  have hs : insert (u,v) (insert (v,u) (directed G C C)) ⊆
      directed G (insert v C) (insert v C) := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact directed_mem.mpr ⟨mem_insert_of_mem hu,mem_insert_self _ _,he⟩
    rcases mem_insert.mp hp with rfl|hp
    · exact directed_mem.mpr ⟨mem_insert_self _ _,mem_insert_of_mem hu,he.symm⟩
    obtain ⟨i,j⟩ := p
    obtain ⟨hi,hj,hh⟩ := directed_mem.mp hp
    exact directed_mem.mpr ⟨mem_insert_of_mem hi,mem_insert_of_mem hj,hh⟩
  have hh := card_le_card hs
  rw [card_insert_of_notMem (by simp [hd,hn]),card_insert_of_notMem hn'] at hh
  exact hh

theorem connected_count (hc : connectedOn G A) (hn : A.Nonempty) :
    2*A.card ≤ (directed G A A).card + 2 := by
  suffices ∀ k : ℕ, ∀ C : Finset V, C ⊆ A → C.Nonempty →
      2*C.card ≤ (directed G C C).card+2 → A.card ≤ C.card+k →
      2*A.card ≤ (directed G A A).card+2 by
    obtain ⟨u,hu⟩ := hn
    exact this A.card {u} (singleton_subset_iff.mpr hu) (singleton_nonempty _)
      (by rw [card_singleton]; omega) (by omega)
  intro k
  induction k with
  | zero =>
    intro C hs _ hi h
    rwa [← eq_of_subset_of_card_le hs (by omega)] 
  | succ k ih =>
    intro C hs hn hi h
    by_cases he : A ⊆ C
    · rwa [Subset.antisymm he hs]
    obtain ⟨u,hu,v,hv,hadj,hv'⟩ := cross_of_connected hc ⟨hs,he⟩ hn
    have h₁ := directed_insert hu hv' hadj
    have h₂ := card_insert_of_notMem hv'
    exact ih (insert v C) (insert_subset hv hs) (insert_nonempty _ _) (by omega) (by omega)

end Reservations.Bands.Residual
