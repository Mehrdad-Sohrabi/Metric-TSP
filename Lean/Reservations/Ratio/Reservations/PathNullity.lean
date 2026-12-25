import Reservations.PathRim

/-! # Terminal ranks and the cycle count -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}
theorem pool_incidence (h : H ⊆ q.heavyPool J) :
    (∑ U ∈ J ∩ q.ordinary, q.valence H U) = H.card + (H ∩ q.insideLinks J).card := by
  have eq : ∀ e ∈ H, q.touchesIn (J ∩ q.ordinary) e =
      1 + if e ∈ q.insideLinks J then 1 else 0 := by
    intro e he
    have hp := h he
    obtain ⟨_,i,j,rfl,ho,_⟩ := mem_filter.mp (mem_inter.mp hp).1
    obtain ⟨hf,hi,hj⟩ := q.block_mem.mp (mem_inter.mp hp).2
    have iff : s(i,j) ∈ q.insideLinks J ↔ q.U j ∈ q.ordinary := by
      rw [insideLinks,mem_filter,and_iff_right hp]
      refine ⟨fun h => h _ (Sym2.mem_iff.mpr (.inr rfl)),fun h k hk => ?_⟩
      rcases Sym2.mem_iff.mp hk with rfl|rfl
      · exact ho
      exact h
    simp [q.touches_pair (q.mem_F.mp hf).ne,hi,hj,ho,iff]
  rw [q.incidence_count,sum_congr rfl eq,sum_add_distrib,← card_filter,filter_mem_eq_inter]
  simp


theorem terminal_present (hj : q.relevant J) : (q.terminals J).Nonempty := by
  have hc := hj.2.2
  unfold complex at hc
  exact card_pos.mp (by omega)

theorem no_internal_cycle (hj : q.relevant J) (h : q.First H J) :
    q.insideLinks J ⊆ H := by
  have hs : q.insideLinks J ⊆ q.heavyPool J := filter_subset _ _
  obtain ⟨B,sub,solid,hh⟩ := q.reduce_pool (hs.trans inter_subset_right)
  have he : B = ∅ := by
    by_contra hn
    obtain ⟨U,hU⟩ := q.solid_meets hj.1 (sub.trans hs) solid (nonempty_iff_ne_empty.mpr hn)
      (q.terminal_present hj)
    obtain ⟨hv,ht⟩ := mem_inter.mp hU
    obtain ⟨_,V,i,j,rfl,rfl,ha⟩ := mem_filter.mp hv
    exact (mem_sdiff.mp ht).2 (mem_inter.mp (q.inside_end (sub (edgeGraph_adj.mp ha).1)).1).2
  have hd := card_add_numComp_of_isAcyclic
    (show B ⊆ TSPGap.edgeFinset q.final.card from
      ((sub.trans hs).trans inter_subset_right).trans ((q.block_sub _).trans q.F_sub))
    (show (edgeGraph B).IsAcyclic by rw [he,edgeGraph_empty]; exact isAcyclic_bot)
  have hb := h.1.restrict h.2
  have ha := card_add_numComp_of_isAcyclic
    (((hb.sub.trans hs).trans inter_subset_right).trans ((q.block_sub J).trans q.F_sub)) hb.acyclic
  rw [numComp_eq_of_reachable_eq hb.reach] at ha
  exact inter_eq_right.mp (eq_of_subset_of_card_le hb.sub (by omega))

theorem pool_count (hj : q.relevant J) :
    (q.heavyPool J).card = (J ∩ q.ordinary).card + (q.strings J).card := by
  have he : ∀ U ∈ J ∩ q.ordinary, q.valence (q.heavyPool J) U = 2 := by
    intro U hu
    obtain ⟨hu,ho⟩ := mem_inter.mp hu
    have eq : J.filter ((q.indexed (q.heavyPool J)).Adj U) = usable R.graph J U := by
      ext V
      rw [mem_filter]
      exact ⟨fun h => q.indexed_pool_core hj.1 h.2,fun h =>
        ⟨(mem_usable.mp h).1,q.ordinary_link hj.1 hu ho h⟩⟩
    rw [q.neighbor_valence (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right),eq]
    exact q.ordinary_degree (mem_filter.mp hj.1).1 hu ho
  have ht := q.pool_incidence (show q.heavyPool J ⊆ q.heavyPool J from Subset.rfl)
  obtain ⟨B,hb⟩ := q.first_basis J
  have hi := q.inside_count hj.1 hb
  rw [inter_eq_right.mpr (q.no_internal_cycle hj hb)] at hi
  rw [inter_eq_right.mpr (show q.insideLinks J ⊆ q.heavyPool J from filter_subset _ _),sum_congr rfl he,sum_const,smul_eq_mul] at ht
  omega

def cycles (J) := (q.heavyPool J).card + numComp (q.heavyPool J) - q.final.card

theorem cycles_eq (_hj : q.relevant J) (h : Forest H (q.heavyPool J)) :
    q.cycles J + H.card = (q.heavyPool J).card := by
  have hc := card_add_numComp_of_isAcyclic ((h.sub.trans inter_subset_right).trans
    ((q.block_sub J).trans q.F_sub)) h.acyclic
  rw [numComp_eq_of_reachable_eq h.reach] at hc
  have hs := card_le_card h.sub
  rw [cycles]
  omega

theorem rank_excess (hj : q.relevant J) (h : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) :
    (T \ H).card + (q.strings J).card + 1 = (q.terminals J).card + q.cycles J := by
  have hm := card_sdiff_add_card_eq_card keeps
  have ha := q.basis_card (mem_filter.mp hj.1).1 t
  have hc := q.cycles_eq hj h
  have ht : (q.terminals J).card + (J ∩ q.ordinary).card = J.card :=
    card_sdiff_add_card_inter ..
  rw [q.pool_count hj] at hc
  omega

end Reservations.Bands.Region.Schedule
