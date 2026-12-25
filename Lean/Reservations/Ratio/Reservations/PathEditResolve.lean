import Reservations.PathSideTrouble

/-!
# Section 6.3, restoring successor reservations alongside an edit

Resolve exchanges on the bypass segment first. The full vertices
there are confined and any permitted hit is on the same original
side as its witness. Once this segment is joined, the old tree can
be used for the remaining simultaneous exchanges.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 4100000
variable {V Y : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {J W : Finset V} {u v w p q t : V} {f : V → Y}
    {P Q : V → V}

namespace Shortest
variable (s : Shortest G H J u)

theorem confine (h : Biconnected G J) (le : H ≤ G)
    (hw : w ∈ s.path) (ha : w ≠ s.a) (hb : w ≠ s.b)
    (full : usable G J w = {p,q}) (hne : p ≠ q)
    (two : ∀ x ∈ J, H.Adj w x → x = p ∨ x = q)
    (ht : t ∈ J) (he : G.Adj w t) : t ∈ s.path := by
  have hs := s.seg.split_pair s.link.ne hw ha.symm hb.symm
    (fun x hx => two x (s.sub hx))
  have card : (usable G J w).card = 2 := by rw [full,card_pair hne]
  have sub : usable G J w ⊆ s.path := by
    rw [full]
    exact insert_subset hs.1 (singleton_subset_iff.mpr hs.2.1)
  let M := remaining G (s.path.erase w)
  have adj : M.Adj s.a s.b := ⟨s.link,mem_erase.mpr ⟨ha.symm,s.seg.left⟩,
    mem_erase.mpr ⟨hb.symm,s.seg.right⟩⟩
  have go (x) (hx : x ∈ s.path.erase w) : M.Reachable x s.a :=
    (hs.2.2.1 x hx).elim (fun hr => hr.mono (remaining_le le _))
      (fun hr => (hr.mono (remaining_le le _)).trans adj.symm.reachable)
  exact confinement h (s.sub hw) card s.sub sub
    (fun _ hx _ hy => (go _ hx).trans (go _ hy).symm) ht he

theorem path_agree (h : Biconnected G J) (le : H ≤ G) (sp : Sparse G W)
    (off : ∀ w ∈ W, w ≠ s.a ∧ w ≠ s.b) (res : ResolveAway G H J W f u)
    {x y} (hx : x ∈ s.path.erase u) (hy : y ∈ s.path.erase u) (he : H.Adj x y) :
    f x = f y := by
  have sub := erase_subset_erase u s.sub
  have step (w z p t : V) (hw : w ∈ s.path.erase u) (hz : z ∈ s.path.erase u)
      (ht : t ≠ u) (a : Detour G H J W f w p z t) : False := by
    obtain ⟨h₁,h₂⟩ := off _ a.center
    have hv := s.confine h le (mem_erase.mp hw).2 h₁ h₂ a.full a.different a.limited
      a.destination a.contact
    exact a.same_side h le sp res (sub hz) (mem_erase.mpr ⟨ht,a.destination⟩)
      (s.avoid_cross hw h₁ h₂ (mem_erase.mpr ⟨ht,hv⟩) a.contact)
  by_contra hn
  rcases res _ (sub hx) _ (sub hy) he hn with ⟨a,b,hb,d⟩|⟨a,b,hb,d⟩
  · exact step _ _ _ _ hx hy hb d
  exact step _ _ _ _ hy hx hb d

theorem path_complete (h : Biconnected G J) (le : H ≤ G)
    (a : Interior G H J u p q) (sp : Sparse G W)
    (off : ∀ w ∈ W, w ≠ s.a ∧ w ≠ s.b) (res : ResolveAway G H J W f u)
    (link : f s.a = f s.b)
    (v) (hv : v ∈ J) (he : H.Adj u v) : f v = f s.a := by
  have hs := s.seg.split_pair s.link.ne s.center (mem_erase.mp s.left).1
    (mem_erase.mp s.right).1 (fun x hx => a.limited x (s.sub hx))
  have hm : v ∈ s.path.erase u := mem_erase.mpr ⟨he.ne.symm,
    (a.limited _ hv he).elim (fun h => h.symm ▸ hs.1) (fun h => h.symm ▸ hs.2.1)⟩
  have go (w) (hr : (remaining H (s.path.erase u)).Reachable v w) : f v = f w :=
    propagate_reachable hr (fun y => f v = f y) rfl fun _ _ ih adj =>
      ih.trans (s.path_agree h le sp off res adj.2.1 adj.2.2 adj.1)
  exact (hs.2.2.1 v hm).elim (go _) (fun hr => (go _ hr).trans link.symm)

theorem restored (h : Biconnected G J) (le : H ≤ G) (hc : connectedOn H J)
    (a : Interior G H J u p q) (c : Candidates G H J W P Q) (sp : Sparse G W)
    (off : ∀ w ∈ W, w ≠ u ∧ w ≠ s.a ∧ w ≠ s.b)
    (link : f s.a = f s.b)
    (kept : ∀ i ∈ J.erase u, ∀ j ∈ J.erase u, H.Adj i j →
      (i ∈ W → Q i ≠ j) → (j ∈ W → Q j ≠ i) → f i = f j)
    (hits : ∀ w ∈ W, ∃ t ∈ J.erase u, G.Adj w t ∧ t ≠ P w ∧ f w = f t) :
    ∀ x ∈ J.erase u, ∀ y ∈ J.erase u, f x = f y := by
  have step (x y : V) (hne : f x ≠ f y) (hx : x ∈ W) (eq : Q x = y) :
      ∃ p t, t ≠ u ∧ Detour G H J W f x p y t := by
    subst y
    obtain ⟨t,ht,he,hp,hf⟩ := hits _ hx
    exact ⟨_,_,(mem_erase.mp ht).1,(c.interior _ hx).resolve (c.direction _ hx) hx hne
      (mem_erase.mp ht).2 he hp hf⟩
  have res : ResolveAway G H J W f u := by
    intro i hi j hj he hn
    by_cases left : i ∈ W → Q i ≠ j
    · exact .inr (by_contra fun h => hn (kept i hi j hj he left
        (fun hw eq => h (step j i hn.symm hw eq))))
    push Not at left
    exact .inl (step i j hn left.1 left.2)
  have bridge := s.path_complete h le a sp (fun _ hw => (off _ hw).2) res link
  let g := fun x => if x = u then f s.a else f x
  have ok : Survives G H J W P Q g := by
    constructor
    · intro i hi j hj he keep₁ keep₂
      unfold g
      by_cases h₁ : i = u
      · subst i
        rw [ite_eq_left rfl,ite_eq_right he.ne.symm]
        exact (bridge _ hj he).symm
      by_cases h₂ : j = u
      · subst j
        rw [ite_eq_right he.ne,ite_eq_left rfl]
        exact bridge _ hi he.symm
      rw [ite_eq_right h₁,ite_eq_right h₂]
      exact kept i (mem_erase.mpr ⟨h₁,hi⟩) j (mem_erase.mpr ⟨h₂,hj⟩) he keep₁ keep₂
    intro w hw
    obtain ⟨t,ht,he,hp,hf⟩ := hits _ hw
    refine ⟨_,(mem_erase.mp ht).2,he,hp,?_⟩
    simp only [g,ite_eq_right (off _ hw).1,ite_eq_right (mem_erase.mp ht).1,hf]
  intro x hx y hy
  have he := c.connected h le hc sp ok _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2
  simpa only [g,ite_eq_right (mem_erase.mp hx).1,ite_eq_right (mem_erase.mp hy).1] using he

end Shortest
end Reservations.Bands.Residual
#print axioms Reservations.Bands.Residual.Shortest.restored
