import Reservations.PathAdvanceBranchForest

/-!
# Main ends for the actual tree

The covering-tree count in PathMainStops uses only the spanning tree
property. Specialize it here to the portion of the played tree, which
need not be an optimal completion.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace BranchForest
theorem isolateTree_contact (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hT : Forest T (q.blockEdges J)) (hk : 1 ≤ (q.heavyClasses H J).card)
    {C : Finset (Piece n)} (hC : C ∈ clusters (q.kGraph H T) (q.isolates J)) :
    1 ≤ (directed (q.kGraph H T) C (J \ q.isolates J)).card := by
  have hJf : J ⊆ q.final := q.blocks.sub _ (mem_filter.mp hj).1
  have hCI : C ⊆ q.isolates J := component_sub hC
  obtain ⟨c,hc⟩ := component_nonempty hC
  have hcJ : c ∈ J := (mem_sdiff.mp (mem_filter.mp (hCI hc)).1).1
  obtain ⟨K,hK⟩ := card_pos.mp (show 0 < (q.heavyClasses H J).card by omega)
  obtain ⟨hKc,o,ho⟩ := mem_selected.mp hK
  have hoJ : o ∈ J := component_sub hKc (mem_sdiff.mp ho).1
  have hoI : o ∉ q.isolates J := fun hi => (mem_sdiff.mp ho).2 (mem_filter.mp hi).1
  obtain ⟨i,hi⟩ := q.U_onto (hJf hcJ)
  obtain ⟨k,hk'⟩ := q.U_onto (hJf hoJ)
  have hr : (edgeGraph T).Reachable i k := by
    rw [hT.reach]
    have h1 := q.block_connected (mem_filter.mp hj).1 _ hcJ _ hoJ
    rw [← hi,← hk'] at h1
    exact q.indexed_reach.mpr (h1.mono (remaining_mono _ hJf))
  by_contra hcon
  have hstep : ∀ a b, q.U a ∈ C → (edgeGraph T).Adj a b → q.U b ∈ C := by
    intro a b ha hab
    obtain ⟨hTab,hne⟩ := edgeGraph_adj.mp hab
    have hnH : s(a,b) ∉ H := fun hH => q.isolate_no_heavy hj hh (hCI ha)
      (q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨hH,hne⟩))
    have hG : (q.kGraph H T).Adj (q.U a) (q.U b) :=
      q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨mem_sdiff.mpr ⟨hTab,hnH⟩,hne⟩)
    have hbJ : q.U b ∈ J := (q.indexed_local hT.sub (q.indexed_adj.mpr hab)).2
    by_cases hbI : q.U b ∈ q.isolates J
    · exact component_adj hC ha hbI hG
    · exfalso
      apply hcon
      exact card_pos.mpr ⟨_,directed_mem.mpr ⟨ha,mem_sdiff.mpr ⟨hbJ,hbI⟩,hG⟩⟩
  have hkC := propagate_reachable hr (fun l => q.U l ∈ C) (by rw [hi]; exact hc) hstep
  exact hoI (hCI (by rw [← hk']; exact hkC))

/-- There are at most `2(q-1)` main contact ends (draft line 2490). -/
theorem mainEnds_le (keep : H ⊆ T) (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hT : Forest T (q.blockEdges J)) (hk : 1 ≤ (q.heavyClasses H J).card) :
    (q.mainEndsJ H T J).card ≤ 2*((q.heavyClasses H J).card - 1) := by
  set G := q.kGraph H T with hG
  set I := q.isolates J with hI
  set N := J \ q.isolates J with hN
  have hcontact : ∀ C ∈ clusters G I, 1 ≤ (directed G C N).card :=
    fun C hC => isolateTree_contact hj hh hT hk hC
  have hsub : q.mainEndsJ H T J ⊆ directed G N N ∪
      ((clusters G I).filter (fun C => 2 ≤ (directed G C N).card)).biUnion
        (fun C => directed G N C) := by
    rintro ⟨v,w⟩ hm
    obtain ⟨hd,hn⟩ := mem_filter.mp hm
    obtain ⟨hv,hw,he⟩ := directed_mem.mp hd
    by_cases hwI : w ∈ I
    · refine mem_union_right _ (mem_biUnion.mpr ⟨cluster G I w,mem_filter.mpr
        ⟨mem_image_of_mem _ hwI,?_⟩,directed_mem.mpr ⟨hv,cluster_self G hwI,he⟩⟩)
      by_contra hlt
      push Not at hlt
      have h1 : 1 ≤ (directed G (cluster G I w) N).card := hcontact _ (mem_image_of_mem _ hwI)
      apply hn
      refine ⟨hwI,cluster G I w,⟨mem_image_of_mem _ hwI,?_,w,cluster_self G hwI,?_⟩,
        cluster_self G hwI⟩
      · show (directed G (cluster G I w) N).card = 1
        omega
      · show (w,v) ∈ directed G (cluster G I w) N
        exact directed_mem.mpr ⟨cluster_self G hwI,hv,he.symm⟩
    · exact mem_union_left _ (directed_mem.mpr ⟨hv,mem_sdiff.mpr ⟨hw,hwI⟩,he⟩)
  have hc1 := card_le_card hsub
  have hc2 := card_union_le (directed G N N)
    (((clusters G I).filter (fun C => 2 ≤ (directed G C N).card)).biUnion
      (fun C => directed G N C))
  have hc3 := card_biUnion_le (s := (clusters G I).filter (fun C => 2 ≤ (directed G C N).card))
    (t := fun C => directed G N C)
  have hsw : (∑ C ∈ (clusters G I).filter (fun C => 2 ≤ (directed G C N).card),
      (directed G N C).card) = ∑ C ∈ (clusters G I).filter (fun C => 2 ≤ (directed G C N).card),
      (directed G C N).card := sum_congr rfl fun C _ => directed_swap_card G N C
  have hterm : (∑ C ∈ (clusters G I).filter (fun C => 2 ≤ (directed G C N).card),
      (directed G C N).card) + 2*(clusters G I).card ≤
      2*∑ C ∈ clusters G I, (directed G C N).card := by
    rw [sum_filter,card_eq_sum_ones (clusters G I),mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun C hC => ?_
    have h1 := hcontact C hC
    split_ifs <;> omega
  have hcl := directed_over_clusters G I N
  have hconnC : ∀ C ∈ clusters G I, 2*C.card ≤ (directed G C C).card + 2 := fun C hC =>
    connected_count (component_connected hC) (component_nonempty hC)
  have hin := inside_clusters_le G I
  have hsum := clusters_sum_card G I
  have hlow : 2*I.card ≤ (directed G I I).card + 2*(clusters G I).card := by
    have h := sum_le_sum hconnC
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hsum] at h
    omega
  have hIJ : I ⊆ J := (filter_subset _ _).trans (q.terminal_sub J)
  have hNI : Disjoint N I := sdiff_disjoint
  have hJ : J = N ∪ I := (sdiff_union_of_subset hIJ).symm
  have h1 := directed_union_left (G := G) hNI (N ∪ I)
  have h2 := directed_union_right (G := G) hNI N
  have h3 := directed_union_right (G := G) hNI I
  have hsw' := directed_swap_card G N I
  have htot : (directed G (N ∪ I) (N ∪ I)).card ≤ 2*(T \ H).card := by
    rw [← hJ]
    exact q.directed_indexed_le (T \ H) J J

  have hrank := q.completion_count hj hh hT keep
  have same : I.card = (q.isolates J).card := rfl
  omega
end BranchForest
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchForest.mainEnds_le
