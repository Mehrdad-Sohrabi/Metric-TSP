import Reservations.PathCountLedger

/-!
# Section 6.4, the completion survives every heavy-basis exchange

Replacing the basis of the heavy subgraph preserves the contracted
graph. The old completion can be reused verbatim. Maximizing capped
mass on the contraction therefore gives exactly the same C_max for
either basis.
-/
noncomputable section
namespace Reservations.Paths.Graphic
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2200000

variable {m : ℕ} {F E H K T U : Labels m} {z : Vec m}

theorem Forest.equal_card (h : Forest H E) (k : Forest K E) (hf : E ⊆ TSPGap.edgeFinset m) :
    H.card = K.card := by
  have hh := add_right_cancel ((h.count hf).trans (k.count hf).symm)
  exact_mod_cast hh

theorem Forest.of_spanning_cost (t : Forest T F) (hf : F ⊆ TSPGap.edgeFinset m) (hu : U ⊆ F)
    (reach : (edgeGraph U).Reachable = (edgeGraph F).Reachable) (count : U.card ≤ T.card) :
    Forest U F := by
  obtain ⟨B,hB,_⟩ := extend (hu.trans hf) (empty_subset _)
    (by rw [edgeGraph_empty]; exact SimpleGraph.isAcyclic_bot)
  have hb : Forest B F := ⟨hB.sub.trans hu,hB.acyclic,hB.reach.trans reach⟩
  have e := eq_of_subset_of_card_le hB.sub (count.trans_eq (t.equal_card hb hf))
  exact e ▸ hb

/-- The new basis and the old completion form a spanning tree.
No edge of the old completion is lost or absorbed. -/
theorem Forest.swap_basis (t : Forest T F) (hf : F ⊆ TSPGap.edgeFinset m)
    (he : E ⊆ F) (h : Forest H E) (k : Forest K E) (ht : H ⊆ T) :
    Forest (K ∪ (T \ H)) F ∧ (K ∪ (T \ H)) \ K = T \ H := by
  let U := K ∪ (T \ H)
  have hu : U ⊆ F := union_subset (k.sub.trans he) (sdiff_subset.trans t.sub)
  have hr : (edgeGraph U).Reachable = (edgeGraph F).Reachable := by
    funext a b
    apply propext
    refine ⟨fun ha => ha.mono (edgeGraph_mono hu),fun ha => ?_⟩
    rw [← t.reach] at ha
    refine Bands.propagate_reachable ha ((edgeGraph U).Reachable a) (.refl _) ?_
    intro i j hi hij
    obtain ⟨hm,hn⟩ := edgeGraph_adj.mp hij
    apply hi.trans
    by_cases hp : s(i,j) ∈ H
    · have hk : (edgeGraph K).Reachable i j := by
        rw [k.reach,← h.reach]
        exact (edgeGraph_adj.mpr ⟨hp,hn⟩).reachable
      exact hk.mono (edgeGraph_mono subset_union_left)
    exact (edgeGraph_adj.mpr ⟨mem_union_right _ (mem_sdiff.mpr ⟨hm,hp⟩),hn⟩).reachable
  have hc := k.equal_card h (he.trans hf)
  have hsub : K ⊆ U := subset_union_left
  have hle : U.card ≤ T.card := by
    refine (card_union_le K (T \ H)).trans ?_
    rw [hc,add_comm,card_sdiff_add_card_eq_card ht]
  have hs := t.of_spanning_cost hf hu hr hle
  refine ⟨hs,?_⟩
  change U \ K = T \ H
  have hsmall : U \ K ⊆ T \ H := by
    intro e he
    exact (mem_union.mp (mem_sdiff.mp he).1).resolve_left (mem_sdiff.mp he).2
  apply eq_of_subset_of_card_le hsmall
  rw [card_sdiff_of_subset ht,card_sdiff_of_subset hsub,hc,hs.equal_card t hf]

theorem Covers.same_completion (t : Covers T F H z) (u : Covers U F K z)
    (hf : F ⊆ TSPGap.edgeFinset m) (he : E ⊆ F) (h : Forest H E) (k : Forest K E) :
    (∑ e ∈ T \ H, z e) = ∑ e ∈ U \ K, z e := by
  obtain ⟨s,hs⟩ := t.toForest.swap_basis hf he h k t.keeps
  obtain ⟨r,hr⟩ := u.toForest.swap_basis hf he k h u.keeps
  have h₁ := u.best _ s subset_union_left
  have h₂ := t.best _ r subset_union_left
  rw [hs] at h₁
  rw [hr] at h₂
  exact le_antisymm h₁ h₂

end Reservations.Paths.Graphic
