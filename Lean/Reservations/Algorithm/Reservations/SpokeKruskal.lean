import Reservations.FirstSpoke
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# A price-ordered forest on the actual bipartite spoke labels

The proof admits parallel labels for a single pair of endpoints.
Only one copy can enter the forest. Every label has its endpoints
connected by tree edges no more expensive than that label.
-/
noncomputable section
namespace Reservations.Spokes
open Finset Classical SimpleGraph
set_option maxHeartbeats 1600000
variable {ι κ σ : Type*} {k : ℕ} {h : ℝ}

def spoke (K : κ) (q : σ) := edge (Sum.inl K : κ ⊕ σ) (Sum.inr q)

def forestGraph (part : ι → κ) (site : ι → σ) (A : Finset ι) :=
  A.sup (fun i => spoke (part i) (site i))

variable {part : ι → κ} {site : ι → σ} {A B : Finset ι}

theorem forest_mono (h : A ⊆ B) : forestGraph part site A ≤ forestGraph part site B :=
  sup_mono h

theorem insert_forest {i : ι} :
    forestGraph part site (insert i A) = forestGraph part site A ⊔ spoke (part i) (site i) := by
  rw [forestGraph,forestGraph,sup_insert,sup_comm]

theorem has_link {i : ι} (hi : i ∈ A) :
    (forestGraph part site A).Adj (Sum.inl (part i)) (Sum.inr (site i)) := by
  have h : spoke (part i) (site i) ≤ forestGraph part site A := Finset.le_sup
    (f:=fun j => spoke (part j) (site j)) hi
  exact h ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,by simp⟩)

theorem at_end {K : κ} {y : κ ⊕ σ}
    (h : (forestGraph part site A).Adj (.inl K) y) :
    ∃ j ∈ A, part j = K ∧ y = .inr (site j) := by
  induction A using Finset.induction_on with
  | empty => simp [forestGraph] at h
  | @insert i A hn ih =>
    rw [insert_forest,sup_adj] at h
    rcases h with hg|he
    · obtain ⟨j,hj,hk,hy⟩ := ih hg
      exact ⟨j,mem_insert_of_mem hj,hk,hy⟩
    simp only [spoke,edge_adj,Sum.inl.injEq,reduceCtorEq,false_and,or_false] at he
    exact ⟨i,mem_insert_self _ _,he.1.1.symm,he.1.2⟩

structure Kruskal (part : ι → κ) (site : ι → σ) (p : ι → ℝ) (A B : Finset ι) : Prop where
  sub : B ⊆ A
  acyclic : (forestGraph part site B).IsAcyclic
  unique : ∀ i ∈ B, ∀ j ∈ B, part i = part j → site i = site j → i = j
  covers : ∀ i ∈ A, (forestGraph part site (B.filter fun j => p j ≤ p i)).Reachable
    (.inl (part i)) (.inr (site i))

theorem grow (part : ι → κ) (site : ι → σ) (p : ι → ℝ) (A : Finset ι) :
    ∃ B, Kruskal part site p A B := by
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

theorem Kruskal.incident {p : ι → ℝ} (g : Kruskal part site p A B) {i} (hi : i ∈ A) :
    ∃ j ∈ B, part j = part i ∧ p j ≤ p i := by
  obtain ⟨q⟩ := g.covers i hi
  obtain ⟨e,_,hu,_⟩ := q.exists_boundary_dart {Sum.inl (part i)}
    (by simp) (by simp)
  have e' := e.adj
  rw [show e.fst = Sum.inl (part i) from hu] at e'
  obtain ⟨j,hj,eq,_⟩ := at_end e'
  exact ⟨j,(mem_filter.mp hj).1,eq,(mem_filter.mp hj).2⟩

end Reservations.Spokes
