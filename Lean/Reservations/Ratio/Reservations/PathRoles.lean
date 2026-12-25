import Reservations.PathJointGain

/-!
# Identifying the two roles in every conflict triangle
The outer conflict is soft. Its endpoints point inward. Exactly one
points the same way as the middle vertex, and that edge must be hard.
The two roles therefore share a prescribed link.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open Finset Classical
set_option maxHeartbeats 1450000

variable {P : Problem} {L : Layout P} {i j k : P.Vertex}

def onTriangle (t : P.Tri) (i : P.Vertex) := P.uses t (.inl i)

theorem member_edge {t : P.Tri} (hi : onTriangle t i) (hj : onTriangle t j)
    (hne : i.val ≠ j.val) : P.edge i.val j.val := by
  obtain ⟨_,hab,hac,hbc⟩ := mem_filter.mp t.property
  change i.val = t.val.1 ∨ i.val = t.val.2.1 ∨ i.val = t.val.2.2 at hi
  change j.val = t.val.1 ∨ j.val = t.val.2.1 ∨ j.val = t.val.2.2 at hj
  rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj <;> rw [hi,hj] at hne ⊢
  · exact (hne rfl).elim
  · exact hab
  · exact hac
  · exact P.outer.2.1 _ _ hab
  · exact (hne rfl).elim
  · exact hbc
  · exact P.outer.2.1 _ _ hac
  · exact P.outer.2.1 _ _ hbc
  · exact (hne rfl).elim

theorem member_soft {t : P.Tri} (hi : onTriangle t i) (hj : onTriangle t j)
    (hne : i.val ≠ j.val) {e : P.Soft} (he : e.val = ordered i.val j.val) :
    P.uses t (.inr e) := by
  change i.val = t.val.1 ∨ i.val = t.val.2.1 ∨ i.val = t.val.2.2 at hi
  change j.val = t.val.1 ∨ j.val = t.val.2.1 ∨ j.val = t.val.2.2 at hj
  change e.val = ordered t.val.1 t.val.2.1 ∨ e.val = ordered t.val.1 t.val.2.2 ∨
    e.val = ordered t.val.2.1 t.val.2.2
  rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj <;> rw [hi,hj] at hne he
  · exact (hne rfl).elim
  · exact .inl he
  · exact .inr (.inl he)
  · exact .inl (he.trans (ordered_comm _ _))
  · exact (hne rfl).elim
  · exact .inr (.inr he)
  · exact .inr (.inl (he.trans (ordered_comm _ _)))
  · exact .inr (.inr (he.trans (ordered_comm _ _)))
  · exact (hne rfl).elim

theorem triple (t : P.Tri) :
    ∃ i j k : P.Vertex, onTriangle t i ∧ onTriangle t j ∧ onTriangle t k ∧
      i.val < j.val ∧ j.val < k.val := by
  obtain ⟨hT,h12,h13,h23⟩ := mem_filter.mp t.property
  obtain ⟨h₁,h₂⟩ := mem_product.mp hT
  obtain ⟨h₂,h₃⟩ := mem_product.mp h₂
  let a : P.Vertex := ⟨_,h₁⟩
  let b : P.Vertex := ⟨_,h₂⟩
  let c : P.Vertex := ⟨_,h₃⟩
  have ha : onTriangle t a := .inl rfl
  have hb : onTriangle t b := .inr (.inl rfl)
  have hc : onTriangle t c := .inr (.inr rfl)
  change P.edge a.val b.val at h12
  change P.edge a.val c.val at h13
  change P.edge b.val c.val at h23
  have hab : a.val ≠ b.val := fun he => P.outer.1 _ (he.symm ▸ h12)
  have hac : a.val ≠ c.val := fun he => P.outer.1 _ (he.symm ▸ h13)
  have hbc : b.val ≠ c.val := fun he => P.outer.1 _ (he.symm ▸ h23)
  rcases lt_or_gt_of_ne hab with h|h
  · rcases lt_or_gt_of_ne hbc with h'|h'
    · exact ⟨a,b,c,ha,hb,hc,h,h'⟩
    rcases lt_or_gt_of_ne hac with h''|h''
    · exact ⟨a,c,b,ha,hc,hb,h'',h'⟩
    · exact ⟨c,a,b,hc,ha,hb,h'',h⟩
  · rcases lt_or_gt_of_ne hac with h'|h'
    · exact ⟨b,a,c,hb,ha,hc,h,h'⟩
    rcases lt_or_gt_of_ne hbc with h''|h''
    · exact ⟨b,c,a,hb,hc,ha,h'',h'⟩
    · exact ⟨c,b,a,hc,hb,ha,h'',h⟩

namespace Layout
variable (L)

structure Role (t : P.Tri) where
  same : P.Vertex
  middle : P.Vertex
  other : P.Vertex
  hi : onTriangle t same
  hj : onTriangle t middle
  hk : onTriangle t other
  ordered : (same.val < middle.val ∧ middle.val < other.val) ∨
    (other.val < middle.val ∧ middle.val < same.val)
  slot : L.slot same.val = L.prev middle.val
  immediate : L.next same.val = middle.val

theorem roles (t : P.Tri) : Nonempty (Role L t) := by
  obtain ⟨i,j,k,hi,hj,hk,h₁,h₂⟩ := triple t
  have hu := (L.soft _ i.property _ k.property (by unfold length; omega)).mp
    (member_edge hi hk (by omega))
  have hv := (L.soft _ k.property _ i.property (by unfold length; omega)).mp
    (member_edge hk hi (by omega))
  have hp := L.points _ i.property _ hu
  have hq := L.points _ k.property _ hv
  rcases L.step j.property with h|h
  · have h' : i.val+1 = j.val := by
      by_contra h'
      have ha := (L.soft _ j.property _ i.property (by unfold length; omega)).mp
        (member_edge hj hi (by omega))
      have hb := L.points _ j.property _ ha
      omega
    refine ⟨⟨i,j,k,hi,hj,hk,.inl ⟨h₁,h₂⟩,?_,by omega⟩⟩
    unfold slot prev back
    rw [ite_eq_left h]
    omega
  · have h' : j.val+1 = k.val := by
      by_contra h'
      have ha := (L.soft _ j.property _ k.property (by unfold length; omega)).mp
        (member_edge hj hk (by omega))
      have hb := L.points _ j.property _ ha
      omega
    refine ⟨⟨k,j,i,hk,hj,hi,.inr ⟨h₁,h₂⟩,?_,by omega⟩⟩
    unfold slot prev back
    rw [ite_eq_right (by omega : j.val+1 ≠ L.next j.val)]
    omega

def role (t : P.Tri) := (L.roles t).some

end Layout
end Reservations.Paths.Polygon.Problem
