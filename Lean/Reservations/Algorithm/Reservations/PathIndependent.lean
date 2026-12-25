import Reservations.PathCoreColours

/-!
# Simultaneous reservations without soft conflicts

All edges on the selected vertex set are excluded, including every
separating edge. The weights may be signed. No choices of a spanning
tree or orientations are needed for this selection lemma.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 1500000
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {W J : Finset V} {u v z w : V} {d : ℕ}

theorem wing_strict {P : V → Prop} (hz : z ∈ (W.erase u).erase v) (hp : ¬P z) :
    wing W u v P ⊂ W := by
  refine ⟨filter_subset _ _,fun h => ?_⟩
  obtain ⟨hv,hz⟩ := mem_erase.mp hz
  obtain ⟨hu,hz⟩ := mem_erase.mp hz
  exact hp (((mem_wing.mp (h hz)).2.resolve_left hu).resolve_left hv)

theorem Biconnected.core_colours (h : Biconnected G J) (hw : W ⊆ J)
    (hd : ∀ v ∈ W, (usable G J v).card ≤ d) : Colours G W (d+1) := by
  revert hw hd
  refine Finset.strongInductionOn W ?_
  intro W ih hw hd
  by_cases hj : Joint G J W
  · exact bounded_colours fun _ hv => (h.neighbors_card hw hj hv).trans (hd _ hv)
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
  have go (B : Finset V) (hs : B ⊂ W) : Colours G B (d+1) :=
    ih B hs (hs.1.trans hw) fun _ hv => hd _ (hs.1 hv)
  exact glue_colours ha hb hab P step (go _ (wing_strict hj hij))
    (go _ (wing_strict hi (not_not.mpr (.refl _))))

omit [DecidableEq V] in
theorem Colours.select (h : Colours G W (d+1)) (r : V → ℝ) :
    ∃ U ⊆ W, (∀ u ∈ U, ∀ v ∈ U, ¬G.Adj u v) ∧
      (∑ u ∈ W, r u) ≤ ((d:ℝ)+1)*∑ u ∈ U, r u := by
  obtain ⟨f,hf⟩ := h
  let A := fun a => W.filter fun v => f v = a
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a => ∑ v ∈ A a, r v) univ_nonempty
  refine ⟨A a,filter_subset _ _,?_,?_⟩
  · intro u hu v hv he
    exact hf u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 he
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  have sum : (∑ a, ∑ v ∈ A a, r v) = ∑ u ∈ W, r u := by
    simp only [A,sum_filter]
    rw [sum_comm]
    simp
  have hm := sum_le_sum ha
  rw [sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hm
  exact hm

theorem Biconnected.third_of_core (h : Biconnected G J) (hw : W ⊆ J)
    (hd : ∀ v ∈ W, (usable G J v).card = 2) (r : V → ℝ) :
    ∃ U ⊆ W, (∀ u ∈ U, ∀ v ∈ U, ¬G.Adj u v) ∧
      (∑ u ∈ W, r u) ≤ 3*∑ u ∈ U, r u := by
  convert (h.core_colours hw (fun _ hv => (hd _ hv).le)).select r using 1
  norm_num

end Reservations.Bands.Residual
