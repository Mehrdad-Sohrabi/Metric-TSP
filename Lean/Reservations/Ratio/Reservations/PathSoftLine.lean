import Reservations.PathSoftRestored

/-!
# Three vertices on a single forest segment

A vertex of a minimal segment separates the endpoints in the entire
forest. Among three different segment vertices, one separates the
other two. No external ordering of the original vertices is needed.
-/
noncomputable section
namespace Reservations.Bands.Residual.Soft
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 3700000
variable {V Y : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {B J W F : Finset V} {u v w p q s t o : V} {f : V → Y}
    {M : V → V → Prop} {P Q : V → V}

variable [Fintype V] {a b x y z : V}

def Avoid (H : SimpleGraph V) (w x y : V) :=
  (remaining H (univ.erase w)).Reachable x y

theorem avoid (h : connectedOn H B) (hx : x ∈ B) (hy : y ∈ B) (hw : w ∉ B) :
    Avoid H w x y :=
  (h x hx y hy).mono (remaining_mono _ (subset_erase.mpr ⟨subset_univ _,hw⟩))

theorem separates (s : Segment H B a b) (hf : H.IsAcyclic)
    (ne : a ≠ b) (hw : w ∈ B) : ¬Avoid H w a b := by
  have hn := (s.interior _ hw).resolve_right ne
  intro hr
  have ha : a ≠ w := by
    intro eq
    subst a
    exact ne (propagate_reachable hr (fun x => w = x) rfl
      fun _ _ h he => False.elim ((mem_erase.mp he.2.1).1 h.symm))
  have hb : b ≠ w := by
    intro eq
    subst b
    exact ne.symm (propagate_reachable hr.symm (fun x => w = x) rfl
      fun _ _ h he => False.elim ((mem_erase.mp he.2.1).1 h.symm))
  obtain ⟨i,_,hi,ri⟩ := neighbor_of_reachable H B (mem_erase.mpr ⟨ha,s.left⟩)
    (s.connected _ s.left _ hw)
  obtain ⟨j,_,hj,rj⟩ := neighbor_of_reachable H B (mem_erase.mpr ⟨hb,s.right⟩)
    (s.connected _ s.right _ hw)
  have ij : i ≠ j := fun he => hn (ri.trans (he.symm ▸ rj.symm))
  have sub := remaining_mono H (erase_subset_erase w (subset_univ B))
  exact forest_split hf hi hj ij ((ri.symm.mono sub).trans (hr.trans (rj.mono sub)))

theorem one_first (h : connectedOn H B) (ha : a ∈ B) (hx : x ∈ B)
    (ne : x ≠ y) : Avoid H y a x ∨ Avoid H x a y := by
  have go (z : V) (hz : z ∈ B) (ha' : a ≠ x) (hb' : a ≠ y) :
      (Avoid H y a x ∨ Avoid H x a y) ∨
        (z ≠ x ∧ z ≠ y ∧ Avoid H x a z ∧ Avoid H y a z) := by
    refine propagate_reachable (h a ha z hz) (fun z =>
      (Avoid H y a x ∨ Avoid H x a y) ∨
        (z ≠ x ∧ z ≠ y ∧ Avoid H x a z ∧ Avoid H y a z))
      (.inr ⟨ha',hb',Reachable.refl _,Reachable.refl _⟩) ?_
    intro i j ih he
    rcases ih with hh|⟨h₁,h₂,h₃,h₄⟩
    · exact .inl hh
    have step {w : V} (hi : i ≠ w) (hj : j ≠ w) (hr : Avoid H w a i) :
        Avoid H w a j :=
      hr.trans (Adj.reachable (show (remaining H (univ.erase w)).Adj i j from
        ⟨he.1,mem_erase.mpr ⟨hi,mem_univ _⟩,mem_erase.mpr ⟨hj,mem_univ _⟩⟩))
    by_cases h₅ : j = x
    · subst j
      exact .inl (.inl (step h₂ ne h₄))
    by_cases h₆ : j = y
    · subst j
      exact .inl (.inr (step h₁ ne.symm h₃))
    exact .inr ⟨h₅,h₆,step h₁ h₅ h₃,step h₂ h₆ h₄⟩
  by_cases h₁ : a = x
  · subst x
    exact .inl (Reachable.refl _)
  by_cases h₂ : a = y
  · subst y
    exact .inr (Reachable.refl _)
  exact (go _ hx h₁ h₂).resolve_right fun hh => hh.1 rfl

theorem between (s : Segment H B a b) (hf : H.IsAcyclic)
    (ne : a ≠ b) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h₁ : Avoid H x y z) (h₂ : Avoid H y x z) : ¬Avoid H z x y := by
  intro h₃
  have ex {w i j} (hw : w ∈ B) (h : Avoid H w i j) :
      (¬Avoid H w a i ∧ ¬ Avoid H w a j) ∨ (¬Avoid H w b i ∧ ¬Avoid H w b j) := by
    by_cases ha : Avoid H w a i
    · exact .inr ⟨fun hb => separates s hf ne hw (ha.trans hb.symm),
        fun hb => separates s hf ne hw (ha.trans (h.trans hb.symm))⟩
    exact .inl ⟨ha,fun h' => ha (h'.trans h.symm)⟩
  have xa := one_first s.connected s.left hx hxy
  have xb := one_first s.connected s.right hx hxy
  have ya := one_first s.connected s.left hy hyz
  have yb := one_first s.connected s.right hy hyz
  have za := one_first s.connected s.left hx hxz
  have zb := one_first s.connected s.right hx hxz
  rcases ex hx h₁ with h|h <;> rcases ex hy h₂ with i|i <;> rcases ex hz h₃ with k|k <;> tauto

end Reservations.Bands.Residual.Soft
#print axioms Reservations.Bands.Residual.Soft.between
