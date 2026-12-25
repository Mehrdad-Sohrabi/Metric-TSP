import Reservations.SpokeKruskal

/-! Tie-broken Kruskal property with the original price as primary key. -/
noncomputable section
namespace Reservations.Spokes
open Finset Classical SimpleGraph
set_option maxHeartbeats 1800000
variable {ι κ σ : Type*}
structure RankedKruskal (part : ι → κ) (site : ι → σ) (p : ι → ℝ ×ₗ (ℕ ×ₗ ℕ)) (A B : Finset ι) : Prop where
  sub : B ⊆ A
  acyclic : (forestGraph part site B).IsAcyclic
  unique : ∀ i ∈ B, ∀ j ∈ B, part i = part j → site i = site j → i = j
  covers : ∀ i ∈ A, (forestGraph part site (B.filter fun j => p j ≤ p i)).Reachable
    (.inl (part i)) (.inr (site i))

theorem growRanked (part : ι → κ) (site : ι → σ) (p : ι → ℝ ×ₗ (ℕ ×ₗ ℕ)) (A : Finset ι) :
    ∃ B, RankedKruskal part site p A B := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|hne
    · exact ⟨∅,Subset.rfl,by simp [forestGraph],by simp,by simp⟩
    obtain ⟨i,hi,hm⟩ := exists_max_image A p hne
    obtain ⟨B,hB⟩ := ih (A.erase i) (erase_ssubset hi)
    have sub := hB.sub.trans (erase_subset _ _)
    by_cases h : (forestGraph part site B).Reachable (.inl (part i)) (.inr (site i))
    · refine ⟨B,sub,hB.acyclic,hB.unique,?_⟩
      intro j hj
      by_cases e : j = i
      · subst j
        exact h.mono (forest_mono (fun a ha => mem_filter.mpr ⟨ha,hm _ (sub ha)⟩))
      exact hB.covers j (mem_erase.mpr ⟨e,hj⟩)
    have ne (j) (hj : j ∈ B) (q : part i = part j) (z : site i = site j) : False :=
      h (by rw [q,z]; exact (has_link hj).reachable)
    refine ⟨insert i B,insert_subset hi sub,?_,?_,?_⟩
    · rw [insert_forest]
      exact hB.acyclic.sup_edge_of_not_reachable h
    · intro a ha0 b hb0 q z
      rcases mem_insert.mp ha0 with rfl|ha <;> rcases mem_insert.mp hb0 with rfl|hb
      · rfl
      · exact (ne _ hb q z).elim
      · exact (ne _ ha q.symm z.symm).elim
      exact hB.unique _ ha _ hb q z
    intro j hj
    by_cases e : j = i
    · subst j
      have hi : i ∈ (insert i B).filter (fun j => p j ≤ p i) := mem_filter.mpr ⟨mem_insert_self _ _,le_rfl⟩
      exact (has_link hi).reachable
    exact (hB.covers j (mem_erase.mpr ⟨e,hj⟩)).mono
      (forest_mono (filter_subset_filter _ (subset_insert _ _)))


theorem RankedKruskal.prices {A B : Finset ι} {part : ι → κ} {site : ι → σ}
    {p : ι → ℝ} {key : ι → ℕ ×ₗ ℕ}
    (g : RankedKruskal part site (fun i => toLex (p i,key i)) A B) :
    Kruskal part site p A B := by
  refine ⟨g.sub,g.acyclic,g.unique,?_⟩
  intro i hi
  refine (g.covers i hi).mono (forest_mono ?_)
  intro j hj
  obtain ⟨m,h⟩ := mem_filter.mp hj
  rw [Prod.Lex.le_iff] at h
  exact mem_filter.mpr ⟨m,h.elim le_of_lt (fun h => h.1.le)⟩

end Reservations.Spokes
#print axioms Reservations.Spokes.RankedKruskal.prices
