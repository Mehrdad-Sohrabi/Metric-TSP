import Reservations.PathCore

/-!
# Confinement at degree-two ordinary vertices
If the two nonseparating neighbors of an ordinary vertex remain joined
after removing that vertex, every incident chord must end in the same
connecting set. In particular this holds for the vertex set of a cycle.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 1200000

variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} {u v w l r : V} {J A : Finset V}

/-- Suppress one vertex, using the paths between its neighbors in G. -/
theorem suppress (h : H ≤ G) (hc : connectedOn H A)
    (_hr : r ∈ A.erase u)
    (he : ∀ a ∈ A.erase u, H.Adj u a → (remaining G (A.erase u)).Reachable r a) :
    connectedOn G (A.erase u) := by
  intro a ha b hb
  let M := remaining G (A.erase u)
  let f (z : V) := if z = u then r else z
  have step (x y : V) (hh : (remaining H A).Adj x y) : M.Reachable (f x) (f y) := by
    unfold f
    by_cases hx : x = u
    · subst x
      rw [ite_eq_left rfl,ite_eq_right hh.ne.symm]
      exact he _ (mem_erase.mpr ⟨hh.ne.symm,hh.2.2⟩) hh.1
    by_cases hy : y = u
    · subst y
      rw [ite_eq_right hx,ite_eq_left rfl]
      exact (he _ (mem_erase.mpr ⟨hh.ne,hh.2.1⟩) hh.1.symm).symm
    rw [ite_eq_right hx,ite_eq_right hy]
    exact Adj.reachable (show M.Adj x y from ⟨h hh.1,mem_erase.mpr ⟨hx,hh.2.1⟩,
      mem_erase.mpr ⟨hy,hh.2.2⟩⟩)
  have h' := propagate_reachable (hc _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2)
    (fun z => M.Reachable (f a) (f z)) (Reachable.refl _)
    (fun x y h' hh => h'.trans (step x y hh))
  simpa only [f,ite_eq_right (mem_erase.mp ha).1,ite_eq_right (mem_erase.mp hb).1] using h'

theorem chord_separates (h : Biconnected G J) (_hu : u ∈ J)
    (hl : usable G J u = {l,r}) (hw : w ∈ J) (hw' : G.Adj u w)
    (hn : w ∉ usable G J u) :
    ¬ (remaining G ((J.erase u).erase w)).Reachable l r := by
  intro hr
  have h₁ : l ∈ usable G J u := hl.symm ▸ (mem_insert_self _ _ : l ∈ ({l,r} : Finset V))
  have h₂ : r ∈ usable G J u := hl.symm ▸ (mem_insert_of_mem (mem_singleton_self _))
  have hl' := mem_usable.mp h₁
  have hmw : l ≠ w := fun h => hn (h ▸ h₁)
  apply hn
  refine mem_usable.mpr ⟨hw,hw',?_⟩
  rw [erase_right_comm] at hr ⊢
  refine suppress core_le (h.core_biconnected.erase w hw) (r := l)
    (mem_erase.mpr ⟨hl'.2.1.ne.symm,mem_erase.mpr ⟨hmw,hl'.1⟩⟩) ?_
  intro a ha he
  have hh : a ∈ usable G J u :=
    mem_usable.mpr ⟨(mem_erase.mp (mem_erase.mp ha).2).2,he⟩
  rw [hl,mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl
  · exact Reachable.refl _
  · exact hr

theorem confinement (h : Biconnected G J) (_hu : u ∈ J)
    (h2 : (usable G J u).card = 2) (ha : A ⊆ J)
    (hf : usable G J u ⊆ A) (hc : connectedOn G (A.erase u))
    (hw : w ∈ J) (hw' : G.Adj u w) : w ∈ A := by
  obtain ⟨l,r,_,he⟩ := card_eq_two.mp h2
  have hl : l ∈ usable G J u := he.symm ▸ (mem_insert_self _ _ : l ∈ ({l,r} : Finset V))
  have hr : r ∈ usable G J u := he.symm ▸ (mem_insert_of_mem (mem_singleton_self _))
  by_contra hn
  have hs : A.erase u ⊆ (J.erase u).erase w := by
    intro z hz
    exact mem_erase.mpr ⟨fun h => hn (h ▸ (mem_erase.mp hz).2),erase_subset_erase _ ha hz⟩
  apply chord_separates h _hu he hw hw' (fun h => hn (hf h))
  exact (hc l (mem_erase.mpr ⟨(mem_usable.mp hl).2.1.ne.symm,hf hl⟩)
    r (mem_erase.mpr ⟨(mem_usable.mp hr).2.1.ne.symm,hf hr⟩)).mono (remaining_mono _ hs)

end Reservations.Bands.Residual
