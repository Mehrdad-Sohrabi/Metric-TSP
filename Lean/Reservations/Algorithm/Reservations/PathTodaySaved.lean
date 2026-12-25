import Reservations.PathTodayExchange

/-!
# §6.7. Number of shared untested links

There is a second covering forest, keeping every tested link of the
first and every ordinary internal link. The number of untested links
shared with the first forest is at most the number of dense links
less the entire cycle rank. This statement precedes all uses of the
price book and holds for every test tree containing the first basis.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {J : Finset (Piece n)}
  {H T F : Labels q.final.card}

theorem outside_count (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (H \ q.insideLinks J).card = q.cycles J + 2*(q.unbroken H J).card := by
  have h₄ := q.completion_count hj.1 h.1 t hk
  have h₅ := q.inside_count hj.1 h
  have h₆ := q.pool_count hj
  have h₇ := q.cycles_eq hj h.1
  have h₈ := q.rank_excess hj h.1 t hk
  have h₉ := card_sdiff_add_card_inter H (q.insideLinks J)
  have h₁ := q.classes_bound hj.1 h.1 (q.rim_two hj)
  rw [q.unbroken_count hj h.1 t hk]
  omega

theorem protected_count (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T)
    (he : F ∩ H ⊆ q.pinnedLinks H T J) :
    ((F ∩ H) \ q.trialEdges T J).card + q.cycles J ≤
      (H.filter fun e => e ∉ q.insideLinks J ∨ e ∉ q.trialEdges T J).card := by
  let b := (H ∩ q.insideLinks J) \ q.trialEdges T J
  have hs : (F ∩ H) \ q.trialEdges T J ⊆ q.retainedRims H J ∪ b := by
    intro e hn
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hn
    obtain ⟨hh,hi|ht|hr⟩ := mem_filter.mp (he hm)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hh,hi⟩,hn⟩)
    · exact (hn ht).elim
    exact mem_union_left _ hr
  have hu : (H.filter fun e => e ∉ q.insideLinks J ∨ e ∉ q.trialEdges T J) =
      (H \ q.insideLinks J) ∪ b := by
    ext e
    simp only [b,mem_filter,mem_union,mem_sdiff,mem_inter]
    tauto
  have hd : Disjoint (H \ q.insideLinks J) b := by
    refine disjoint_left.mpr fun e he he' => ?_
    exact (mem_sdiff.mp he).2 (mem_inter.mp (mem_sdiff.mp he').1).2
  rw [hu,card_union_of_disjoint hd,q.outside_count hj h t hk]
  have hb := (card_le_card hs).trans (card_union_le (q.retainedRims H J) b)
  have hr := q.retainedRims_bound hj H
  omega

theorem saving_cycles (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    ∃ F, Forest F (q.heavyPool J) ∧ q.insideLinks J ⊆ F ∧
      H ∩ q.trialEdges T J ⊆ F ∧
      ((F ∩ H) \ q.trialEdges T J).card + q.cycles J ≤
        (H.filter fun e => e ∉ q.insideLinks J ∨ e ∉ q.trialEdges T J).card := by
  obtain ⟨F,f,hf,he⟩ := q.exchange_skipped hj h T
  refine ⟨F,f,q.pinned_inside hj h hf,?_,q.protected_count hj h t hk he⟩
  intro e he
  obtain ⟨hh,ht⟩ := mem_inter.mp he
  exact hf (mem_filter.mpr ⟨hh,.inr (.inl ht)⟩)

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.saving_cycles
