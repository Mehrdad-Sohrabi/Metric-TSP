import Reservations.PathMissedCount

/-! # Simple blocks have neither a missed edge nor a completion -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

theorem classes_positive (ha : q.active J) (H : Labels q.final.card) :
    1 ≤ (q.heavyClasses H J).card := by
  obtain ⟨U,hu⟩ := ha
  obtain ⟨hu,ho⟩ := mem_inter.mp hu
  have hc : cluster (q.indexed H) J U ∈ clusters (q.indexed H) J :=
    mem_image_of_mem _ hu
  exact card_pos.mpr ⟨_,mem_selected.mpr ⟨hc,_,mem_sdiff.mpr
    ⟨cluster_self _ hu,fun h => (mem_sdiff.mp h).2 ho⟩⟩⟩

theorem completion_count (hj : J ∈ q.cyclic) (h : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) :
    (T \ H).card + 1 = (q.heavyClasses H J).card + (q.isolates J).card := by
  have ht := q.basis_card (mem_filter.mp hj).1 t
  have hm := card_sdiff_add_card_eq_card keeps
  have hj' := q.blocks.sub _ (mem_filter.mp hj).1
  have hs := (h.sub.trans inter_subset_right).trans (q.block_sub J)
  have hh := q.local_graph_count hj' (show Forest H H from ⟨Subset.rfl,h.acyclic,rfl⟩)
    (fun i j he => (q.block_mem.mp (mem_inter.mp (h.sub he)).2).2) hs
  rw [q.component_count hj h] at hh
  omega

theorem one_terminal_forest (hj : J ∈ q.cyclic) (h : Forest H (q.heavyPool J))
    (ht : (q.terminals J).card ≤ 1) :
    connectedOn (q.indexed H) J := by
  intro U hu V hv
  refine propagate_reachable ((mem_filter.mp hj).2.core_biconnected.connected _ hu _ hv)
    (fun a => (Exposure.remaining (q.indexed H) J).Reachable U a) (.refl _) ?_
  intro a b ha he
  apply ha.trans
  by_cases x : a ∈ q.terminals J
  · have h' : b ∉ q.terminals J := fun y => he.1.ne (card_le_one.mp ht _ x _ y)
    exact (q.ordinary_kept hj h _ he.2.2 h' _ he.2.1 he.1.symm).symm
  exact q.ordinary_kept hj h _ he.2.1 x _ he.2.2 he.1

theorem completion_rank (hj : J ∈ q.cyclic) (ha : q.active J)
    (h : Forest H (q.heavyPool J)) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) :
    (T \ H).card ≤ (q.terminals J).card-2 := by
  rcases le_or_gt (q.terminals J).card 1 with ht|ht
  · have hc := q.one_terminal_forest hj h ht
    obtain ⟨a,ha⟩ := q.blocks.nonempty (mem_filter.mp hj).1
    have he : cluster (q.indexed H) J a = J :=
      Subset.antisymm (fun _ h => (mem_cluster.mp h).1)
        fun b hb => mem_cluster.mpr ⟨hb,hc _ ha _ hb⟩
    have h₁ : (clusters (q.indexed H) J).card = 1 :=
      card_eq_one.mpr ⟨J,component_single (mem_image.mpr ⟨a,ha,he⟩)⟩
    rw [q.component_count hj h,← q.completion_count hj h t keeps] at h₁
    omega
  have hp := q.classes_positive ha H
  have hb := q.classes_bound hj h ht
  have hh := q.completion_count hj h t keeps
  omega

theorem one_string (hj : J ∈ q.cyclic) (ht : (q.terminals J).card ≤ 1) :
    (q.strings J).card ≤ 1 := by
  suffices h : connectedOn (core R.graph J) (J ∩ q.ordinary) by
    have all : ∀ U ∈ J ∩ q.ordinary, cluster (core R.graph J) (J ∩ q.ordinary) U =
        J ∩ q.ordinary := fun U hu => Subset.antisymm (fun _ h => (mem_cluster.mp h).1)
          fun v hv => mem_cluster.mpr ⟨hv,h _ hu _ hv⟩
    apply card_le_one.mpr
    intro A hA B hB
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hA
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hB
    exact (all _ hu).trans (all _ hv).symm
  have h := (mem_filter.mp hj).2.core_biconnected
  rcases (q.terminals J).eq_empty_or_nonempty with e | ⟨v,hv⟩
  · rw [inter_eq_left.mpr (sdiff_eq_empty_iff_subset.mp e : J ⊆ q.ordinary)]
    exact h.connected
  have eq : J ∩ q.ordinary = J.erase v := by
    ext a
    rw [mem_inter,mem_erase]
    constructor
    · exact fun ha => ⟨fun he => (mem_sdiff.mp hv).2 (he ▸ ha.2),ha.1⟩
    rintro ⟨hn,ha⟩
    exact ⟨ha,by_contra fun h => hn (card_le_one.mp ht a (mem_sdiff.mpr ⟨ha,h⟩) v hv)⟩
  rw [eq]
  exact h.erase _ (mem_sdiff.mp hv).1

theorem all_tried (hj : J ∈ q.cyclic) (ha : q.active J) (hc : ¬q.complex J)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) :
    H = T ∧ H ⊆ q.trialEdges T J := by
  have hk := q.completion_rank hj ha h.1 t keeps
  have hm := q.missed_count hj h t keeps
  have hone := q.one_string hj
  unfold complex at hc
  have he := card_sdiff_add_card_eq_card keeps
  exact ⟨eq_of_subset_of_card_le keeps (by omega),
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))⟩

end Reservations.Bands.Region.Schedule
