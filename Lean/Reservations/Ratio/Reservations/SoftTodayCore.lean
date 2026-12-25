import Reservations.SoftTodayJoin
import Reservations.PathIndependent

/-!
# Simultaneous pair probabilities on a block's ordinary witnesses

An adjacent separating pair allows two compatible laws to be glued.
If there is no such pair in the remaining vertices, the degree in that
induced graph is at most two. No global path numbering is required.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph Paths.Coupling
set_option maxHeartbeats 2300000
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {W J : Finset V} {u v : V} {x : V → ℝ} {d : V → V → ℝ}

theorem join_laws (hu : u ∈ W) (hv : v ∈ W) (he : G.Adj u v) (P : V → Prop)
    (step : ∀ a ∈ (W.erase u).erase v, ∀ b ∈ (W.erase u).erase v, G.Adj a b → P a → P b)
    (hl : Realized (wing W u v P) G.Adj x d)
    (hr : Realized (wing W u v (fun a => ¬ P a)) G.Adj x d) :
    Realized W G.Adj x d := by
  refine Paths.Coupling.join hl hr (mem_wing.mpr ⟨hu,.inl rfl⟩)
    (mem_wing.mpr ⟨hv,.inr (.inl rfl)⟩) (mem_wing.mpr ⟨hu,.inl rfl⟩)
    (mem_wing.mpr ⟨hv,.inr (.inl rfl)⟩) he P ?_ ?_ ?_ ?_
  · intro a ha h
    exact (mem_wing.mp ha).2.imp_right (fun p => p.resolve_right h)
  · intro a ha h
    exact (mem_wing.mp ha).2.imp_right (fun p => p.resolve_right (not_not.mpr h))
  · intro a ha
    by_cases pa : P a
    · exact .inl (mem_wing.mpr ⟨ha,.inr (.inr pa)⟩)
    exact .inr (mem_wing.mpr ⟨ha,.inr (.inr pa)⟩)
  intro a ha b hb hab
  by_cases l : a ∈ wing W u v P ∧ b ∈ wing W u v P
  · exact .inl l
  have st (x y : V) (hx : x ∈ W) (hy : y ∈ W) (e' : G.Adj x y)
      (hk : ¬(x ∈ wing W u v P ∧ y ∈ wing W u v P)) :
      x ∈ wing W u v (fun a => ¬ P a) := by
    refine mem_wing.mpr ⟨hx,or_iff_not_imp_left.mpr fun xu =>
      or_iff_not_imp_left.mpr fun xv xp => hk ⟨mem_filter.mpr ⟨hx,.inr (.inr xp)⟩,
        mem_filter.mpr ⟨hy,or_iff_not_imp_left.mpr fun yu => or_iff_not_imp_left.mpr fun yv => ?_⟩⟩⟩
    exact step x (mem_erase.mpr ⟨xv,mem_erase.mpr ⟨xu,hx⟩⟩)
      y (mem_erase.mpr ⟨yv,mem_erase.mpr ⟨yu,hy⟩⟩) e' xp
  exact .inr ⟨st a b ha hb hab l,st b a hb ha hab.symm (mt And.symm l)⟩

theorem Biconnected.core_law (h : Biconnected G J) (hw : W ⊆ J)
    (hn : ∀ v ∈ W, (usable G J v).card ≤ 2) (hd : MetricBits x d) :
    Realized W G.Adj x d := by
  revert hw hn
  refine Finset.strongInductionOn W ?_
  intro W ih hw hn
  by_cases hj : Joint G J W
  · exact path_law hd (fun _ e => e.ne rfl) (fun e => e.symm)
      (fun _ hv => (h.neighbors_card hw hj hv).trans (hn _ hv))
  unfold Joint at hj
  push Not at hj
  obtain ⟨a,ha,b,hb,hab,i,hi,j,hj,hij⟩ := hj
  let A := (J.erase a).erase b
  let P := (remaining G A).Reachable i
  have step (u) (hu : u ∈ (W.erase a).erase b)
      (v) (hv : v ∈ (W.erase a).erase b) (he : G.Adj u v) (hp : P u) : P v :=
    hp.trans (Adj.reachable (show (remaining G A).Adj u v from
      ⟨he,erase_subset_erase _ (erase_subset_erase _ hw) hu,
          erase_subset_erase _ (erase_subset_erase _ hw) hv⟩))
  have go (B : Finset V) (hs : B ⊂ W) : Realized B G.Adj x d :=
    ih B hs (hs.1.trans hw) fun _ hv => hn _ (hs.1 hv)
  exact join_laws ha hb hab P step (go _ (wing_strict hj hij))
    (go _ (wing_strict hi (not_not.mpr (.refl _))))

end Reservations.Bands.Residual
#print axioms Reservations.Bands.Residual.Biconnected.core_law
