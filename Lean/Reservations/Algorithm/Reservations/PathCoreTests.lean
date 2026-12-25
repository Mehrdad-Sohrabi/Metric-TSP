import Reservations.PathTwoSides

/-!
# One third of the chosen test weights, with simultaneous reconnection

For each centre, prescribe a predecessor and a successor. After the
selection each selected successor may be replaced by any allowed edge.
The conclusion applies to arbitrary component labels on the block.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 1500000
variable {V Y : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {J U W : Finset V} {u v w : V} {p q : V → V} {f : V → Y}

structure Candidates (G H : SimpleGraph V) (J W : Finset V) (p q : V → V) : Prop where
  interior : ∀ w ∈ W, Interior G H J w (p w) (q w)
  direction : ∀ w ∈ W, Testable G H J w (p w) (q w)

def Survives (G H : SimpleGraph V) (J U : Finset V) (p q : V → V) (f : V → Y) : Prop :=
  (∀ i ∈ J, ∀ j ∈ J, H.Adj i j → (i ∈ U → q i ≠ j) → (j ∈ U → q j ≠ i) → f i = f j) ∧
  (∀ w ∈ U, ∃ t ∈ J, G.Adj w t ∧ t ≠ p w ∧ f w = f t)

namespace Candidates

variable (a : Candidates G H J W p q) (h : Biconnected G J)
include a

theorem sub : W ⊆ J := fun _ hw => (a.interior _ hw).inside

theorem narrow (hw : w ∈ W) : (usable G J w).card = 2 := by
  rw [(a.interior w hw).full,card_pair (a.interior w hw).different]

theorem restrict (hu : U ⊆ W) : Candidates G H J U p q :=
  ⟨fun w hw => a.interior w (hu hw),fun w hw => a.direction w (hu hw)⟩

theorem resolve (ok : Survives G H J W p q f) : Resolve G H J W f := by
  have step (u v : V) (hn : f u ≠ f v) (hu : u ∈ W) (eq : q u = v) :
      ∃ p t, Detour G H J W f u p v t := by
    subst v
    obtain ⟨t,ht,he,hp,hf⟩ := ok.2 u hu
    exact ⟨p u,t,(a.interior _ hu).resolve (a.direction _ hu) hu hn ht he hp hf⟩
  intro i hi j hj he hn
  by_cases left : i ∈ W → q i ≠ j
  · right
    by_contra h
    exact hn (ok.1 i hi j hj he left (fun hw eq => h (step j i hn.symm hw eq)))
  push Not at left
  exact .inl (step i j hn left.1 left.2)

include h in
theorem connected (le : H ≤ G) (hc : connectedOn H J) (ind : Sparse G W)
    (ok : Survives G H J W p q f) : ∀ i ∈ J, ∀ j ∈ J, f i = f j := by
  have hs := simultaneous h le ind (a.resolve ok)
  intro i hi j hj
  exact propagate_reachable (hc i hi j hj) (fun v => f i = f v) rfl
    fun _ _ e he => e.trans (hs _ he.2.1 _ he.2.2 he.1)

include h in
theorem choose_third (le : H ≤ G) (hc : connectedOn H J) (r : V → ℝ) :
    ∃ U ⊆ W, Sparse G U ∧ (∑ u ∈ W, r u) ≤ 3*∑ u ∈ U, r u ∧
      ∀ f : V → Y, Survives G H J U p q f → ∀ i ∈ J, ∀ j ∈ J, f i = f j := by
  obtain ⟨S,hs,hg,hw⟩ := h.third_of_core a.sub (fun _ h => a.narrow h) r
  exact ⟨S,hs,hg,hw,fun _ hi => (a.restrict hs).connected h le hc hg hi⟩

end Candidates
end Reservations.Bands.Residual
