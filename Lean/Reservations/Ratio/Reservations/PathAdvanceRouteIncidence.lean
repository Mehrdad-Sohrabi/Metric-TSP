import Reservations.PathAdvanceRouteOrder

/-!
# Incidences between low cuts and ordinary vertices

Split at a separating chord through a low cut touching many ordinary vertices.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

theorem isolate_incidence_limit (hj : J ∈ q.cyclic) {I O : Finset (Piece n)}
    (ho : O ⊆ q.lowCuts J) (hi : I ⊆ J ∩ q.ordinary) (on : O.Nonempty) (inn : I.Nonempty) :
    (directed R.graph O I).card + 2 ≤ 2*O.card + I.card := by
  have oc := card_pos.mpr on
  have ic := card_pos.mpr inn
  by_cases small : I.card ≤ 1
  · have h := card_le_card (show directed R.graph O I ⊆ O ×ˢ I from filter_subset _ _)
    rw [card_product,show I.card = 1 by omega,mul_one] at h
    omega
  by_cases few : ∀ U ∈ O, (I.filter (R.graph.Adj U)).card ≤ 2
  · have h := sum_le_sum few
    rw [sum_const,smul_eq_mul,← directed_count] at h
    omega
  push Not at few
  obtain ⟨U,hu,many⟩ := few
  obtain ⟨W,hw,uw,S,us,ws,sne,sout,split⟩ := middle_fan hj (ho hu) hi many
  let O₁ := insert U (O ∩ S)
  let O₂ := O \ S
  let I₁ := insert W (I ∩ S)
  let I₂ := I \ S
  have a : O₁ ⊆ O := insert_subset hu inter_subset_left
  have b : I₁ ⊆ I := insert_subset hw inter_subset_left
  have c : O₂ ⊆ O := sdiff_subset
  have d : I₂ ⊆ I := sdiff_subset
  have e : U ∈ O₂ := mem_sdiff.mpr ⟨hu,us⟩
  have f : W ∈ I₂ := mem_sdiff.mpr ⟨hw,ws⟩
  have sums : O₁.card + O₂.card = O.card + 1 := by
    unfold O₁ O₂
    rw [card_insert_of_notMem (fun h => us (mem_inter.mp h).2)]
    have := card_sdiff_add_card_inter O S
    omega
  have sizes : I₁.card + I₂.card = I.card + 1 := by
    unfold I₁ I₂
    rw [card_insert_of_notMem (fun h => ws (mem_inter.mp h).2)]
    have := card_sdiff_add_card_inter I S
    omega
  have i₁ : 2 ≤ I₁.card := by
    unfold I₁
    rw [card_insert_of_notMem (fun h => ws (mem_inter.mp h).2)]
    have := card_pos.mpr sne
    omega
  have i₂ : 2 ≤ I₂.card := sout
  have t : O ⊆ q.terminals J := fun _ h => (mem_filter.mp (mem_filter.mp (mem_filter.mp (ho h)).1).1).1
  have sub : directed R.graph O I ⊆ directed R.graph O₁ I₁ ∪ directed R.graph O₂ I₂ := by
    rintro ⟨A,B⟩ hab
    obtain ⟨ha,hb,adj⟩ := directed_mem.mp hab
    by_cases x : A ∈ S
    · have side : B ∈ I₁ := by
        by_cases bw : B = W
        · exact mem_insert.mpr (.inl bw)
        have bo := mem_inter.mp (hi hb)
        have reach := split A (mem_sdiff.mp (t ha)).1 B bo.1 adj
          (fun h => us (h ▸ x)) (fun h => ws (h ▸ x))
          (fun h => (mem_sdiff.mp (t hu)).2 (h ▸ bo.2)) bw
        exact mem_insert.mpr (.inr (mem_inter.mpr ⟨hb,reach.mp x⟩))
      exact mem_union_left _ (directed_mem.mpr
        ⟨mem_insert.mpr (.inr (mem_inter.mpr ⟨ha,x⟩)),side,adj⟩)
    by_cases y : B ∈ S
    · have au : A = U := by
        by_contra au
        have ao := mem_sdiff.mp (t ha)
        have bo := mem_inter.mp (hi hb)
        have wo := mem_inter.mp (hi hw)
        exact x ((split A ao.1 B bo.1 adj au (fun h => ao.2 (h.symm ▸ wo.2))
          (fun h => us (h ▸ y)) (fun h => ws (h ▸ y))).mpr y)
      exact mem_union_left _ (directed_mem.mpr
        ⟨mem_insert.mpr (.inl au),mem_insert.mpr (.inr (mem_inter.mpr ⟨hb,y⟩)),adj⟩)
    exact mem_union_right _ (directed_mem.mpr ⟨mem_sdiff.mpr ⟨ha,x⟩,mem_sdiff.mpr ⟨hb,y⟩,adj⟩)
  have both : (U,W) ∈ directed R.graph O₁ I₁ ∩ directed R.graph O₂ I₂ :=
    mem_inter.mpr ⟨directed_mem.mpr ⟨mem_insert_self _ _,mem_insert_self _ _,uw⟩,
      directed_mem.mpr ⟨e,f,uw⟩⟩
  have decLeft : I₁.card < I.card := by omega
  have decRight : I₂.card < I.card := by omega
  have h₁ := isolate_incidence_limit hj (a.trans ho) (b.trans hi)
    (insert_nonempty _ _) (insert_nonempty _ _)
  have h₂ := isolate_incidence_limit hj (c.trans ho) (d.trans hi) ⟨U,e⟩ ⟨W,f⟩
  have total := card_union_add_card_inter (directed R.graph O₁ I₁) (directed R.graph O₂ I₂)
  have overlap : 0 < (directed R.graph O₁ I₁ ∩ directed R.graph O₂ I₂).card :=
    card_pos.mpr ⟨(U,W),both⟩
  have count := card_le_card sub
  omega
termination_by I.card
decreasing_by
  · exact decLeft
  · exact decRight

theorem BranchBatch.charged_spread (M : q.BranchBatch H T J)
    (hm : (q.marked J).card = 0) (hf : M.chargedFans.Nonempty) :
    11*M.chargedFans.card + 2 ≤ ((J ∩ q.ordinary) \ M.claimants).card := by
  obtain ⟨W,hw⟩ := hf
  have sub : M.chargedFans ⊆ q.lowCuts J := fun _ h => (mem_inter.mp (mem_inter.mp h).2).2
  have on : ((J ∩ q.ordinary) \ M.claimants).Nonempty :=
    by
      obtain ⟨V,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 13)
        (M.charged_degree hm hw))
      exact ⟨V,(mem_filter.mp hv).1⟩
  have lim := isolate_incidence_limit M.path.rel.1 sub
    (show (J ∩ q.ordinary) \ M.claimants ⊆ J ∩ q.ordinary from sdiff_subset) ⟨W,hw⟩ on
  rw [directed_count] at lim
  have bound := sum_le_sum (s:=M.chargedFans) fun _ h => M.charged_degree hm h
  rw [sum_const,smul_eq_mul] at bound
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.charged_spread
