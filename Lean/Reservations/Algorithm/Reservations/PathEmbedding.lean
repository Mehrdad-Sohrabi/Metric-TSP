import Reservations.PathRegionalTour
import Reservations.PathJointGain

/-!
# Embedding an ordered path system in the regional search tree
The path order and the chosen forest edges determine a Line after
choosing the labels. The complementary labels remain fixed.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Polygon Paths.Polygon.Problem Residual
set_option maxHeartbeats 1800000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {D : Diagram} {H T : Labels q.final.card}

structure Embedding (D : Diagram) (H : Labels q.final.card) where
  idx : ℕ → Fin q.final.card
  nodes : Finset ℕ
  slots : Finset ℕ
  one : Set.InjOn idx nodes
  ends : ∀ p ∈ slots, p ∈ nodes ∧ p+1 ∈ nodes
  interior : ∀ i ∈ D.vertices, 0 < i ∧ i-1 ∈ slots ∧ i ∈ slots
  path : ∀ i ∈ D.vertices, ∀ j ∈ D.targets i, ∀ p, min i j ≤ p → p < max i j → p ∈ slots
  chosen : ∀ p ∈ slots, s(idx p,idx (p+1)) ∈ H

namespace Embedding
variable {q} (E : q.Embedding D H) {p : ℕ}

def edge (p : ℕ) := s(E.idx p,E.idx (p+1))
def used := E.slots.image E.edge
def cell (p : ℕ) := if p ∈ E.nodes then q.U (E.idx p) else ∅

theorem endpoints (h : p ∈ E.slots) :
    E.cell p = q.U (E.idx p) ∧ E.cell (p+1) = q.U (E.idx (p+1)) :=
  ⟨ite_eq_left (E.ends _ h).1,ite_eq_left (E.ends _ h).2⟩

theorem vertex (h : p ∈ D.vertices) : E.cell p = q.U (E.idx p) :=
  (E.endpoints (E.interior _ h).2.2).1

theorem edge_inj : Set.InjOn E.edge E.slots := by
  intro i hi j hj he
  obtain ⟨hi₁,hi₂⟩ := E.ends _ hi
  obtain ⟨hj₁,hj₂⟩ := E.ends _ hj
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact E.one hi₁ hj₁ h₁
  have h := E.one hi₁ hj₂ h₁
  have h' := E.one hi₂ hj₁ h₂
  omega

theorem sub : E.used ⊆ H := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  exact E.chosen _ hp

theorem disjoint (i j : ℕ) (hne : i ≠ j) : Disjoint (E.cell i) (E.cell j) := by
  by_cases hi : i ∈ E.nodes
  · by_cases hj : j ∈ E.nodes
    · rw [cell,cell,ite_eq_left hi,ite_eq_left hj]
      exact R.children_disjoint (q.final_sub (q.U_mem _)) (q.final_sub (q.U_mem _))
        (fun h => hne (E.one hi hj (q.U_inj h)))
    simp [cell,hj]
  simp [cell,hi]

variable {G : Edges n} {l : Label q.final.card → Label n}
  (hsub : H ⊆ T) (hl : ∀ e ∈ T, l e ∈ Paths.Search.labels q.U e)
  (hG : ∀ i, Joined G (q.U i))

def line (hsub : H ⊆ T) (hl : ∀ e ∈ T, l e ∈ Paths.Search.labels q.U e)
    (hG : ∀ i, Joined G (q.U i)) : Line D.layout n where
  cell := E.cell
  fixed := G + copies (T \ E.used) l
  positions := E.slots
  label := l ∘ E.edge
  pieces := by
    intro p a ha b hb
    by_cases hp : p ∈ E.nodes
    · rw [cell,ite_eq_left hp] at ha hb
      refine (hG (E.idx p) a ha b hb).mono ?_
      intro i j h
      exact ⟨Multiset.mem_add.mpr (.inl h.1),h.ne⟩
    simp [cell,hp] at ha
  disjoint := E.disjoint
  links := by
    intro p hp
    rw [(E.endpoints hp).1,(E.endpoints hp).2]
    exact (mem_filter.mp (show l (E.edge p) ∈ betweenEdges (q.U (E.idx p)) (q.U (E.idx (p+1))) from
      hl _ (hsub (E.chosen _ hp)))).2
  interior := E.interior
  path := E.path

theorem whole : (E.line hsub hl hG).whole = G + copies T l := by
  change (G + copies (T \ E.used) l) + copies E.slots (l ∘ E.edge) = _
  have he : copies E.slots (l ∘ E.edge) = copies E.used l := by
    rw [copies,copies,used,image_val_of_injOn E.edge_inj,Multiset.map_map]
  have hle : E.used.val ≤ T.val := (Multiset.le_iff_subset E.used.nodup).mpr (E.sub.trans hsub)
  rw [add_assoc,he,copies,copies,copies,← Multiset.map_add,sdiff_val,tsub_add_cancel_of_le hle]

end Embedding
end Reservations.Bands.Region.Schedule
