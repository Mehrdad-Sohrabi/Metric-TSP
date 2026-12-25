import Reservations.PathAdvanceOffSplit

/-!
# Counting ordinary contacts by terminal separators

Every extra tree edge touching an ordinary vertex has its two ends
in the union of the non-isolates and the separator isolates. Extra
edges with two ordinary ends only need the non-isolates. Counting
the available forest rank on each set bounds all inner failures.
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

def separatorIsolates (q : Schedule R R.children) (J : Finset (Piece n)) :=
  (q.isolates J).filter (q.breaksTerminals J)

theorem extra_rank_on {E : Labels q.final.card}
    (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    (pool : I ⊆ q.isolates J) (sub : E ⊆ T \ H)
    (ends : ∀ i j, s(i,j) ∈ E → q.U i ∈ q.isolates J → q.U i ∈ I) :
    E.card + 1 ≤ (q.heavyClasses H J).card + I.card := by
  have hb := (mem_filter.mp hj.1).1
  let N := (J \ q.isolates J) ∪ I
  let F := H ∪ E
  have hF : F ⊆ T := union_subset keep (sub.trans sdiff_subset)
  have hN : N ⊆ q.final := (union_subset sdiff_subset
    (pool.trans ((filter_subset _ _).trans (q.terminal_sub J)))).trans (q.blocks.sub _ hb)
  have side (i j) (e : s(i,j) ∈ F) : q.U i ∈ N := by
    have uj := (q.block_mem.mp (ht.sub (hF e))).2.1
    by_cases vi : q.U i ∈ q.isolates J
    · rcases mem_union.mp e with first|new
      · exact (q.isolate_no_heavy hj.1 hh vi
          (q.adj_of_mem (hh.sub.trans (inter_subset_right.trans (q.block_sub J))) first)).elim
      exact mem_union.mpr (.inr (ends _ _ new vi))
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨uj,vi⟩))
  have both (i j) (e : s(i,j) ∈ F) : q.U i ∈ N ∧ q.U j ∈ N :=
    ⟨side _ _ e,side j i (by rw [Sym2.eq_swap];exact e)⟩
  have hr := q.local_graph_count hN (show Forest F F from
    ⟨Subset.rfl,isAcyclic_of_subset hF ht.acyclic,rfl⟩) both (hF.trans (ht.sub.trans (q.block_sub J)))
  have hpos : 0 < (clusters (q.indexed F) N).card := by
    obtain ⟨U,hu⟩ := hj.2.1
    have mem : U ∈ N := mem_union.mpr (.inl (mem_sdiff.mpr ⟨(mem_inter.mp hu).1,
      fun vi => (mem_sdiff.mp (mem_filter.mp vi).1).2 (mem_inter.mp hu).2⟩))
    exact card_pos.mpr ⟨_,mem_image_of_mem _ mem⟩
  have hc := q.completion_count hj.1 hh ht keep
  have h₁ := card_sdiff_add_card_eq_card keep
  have h₂ := q.basis_card hb ht
  have h₃ : (J \ q.isolates J).card + (q.isolates J).card = J.card :=
    card_sdiff_add_card_eq_card ((filter_subset _ _).trans sdiff_subset)
  have h₄ : F.card = H.card + E.card :=
    card_union_of_disjoint (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (sub h')).2 h)
  have h₅ : N.card ≤ (J \ q.isolates J).card + I.card := card_union_le _ _
  omega

theorem ordinary_excess_rank (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (keep : H ⊆ T) :
    (∑ e ∈ T \ H, q.touchesIn (J ∩ q.ordinary) e) ≤
      (q.separatorIsolates J).card + 2*((q.heavyClasses H J).card - 1) := by
  let f := q.touchesIn (J ∩ q.ordinary)
  let E₁ := (T \ H).filter (fun e => 1 ≤ f e)
  let E₂ := (T \ H).filter (fun e => 2 ≤ f e)
  have both {i j} (he : s(i,j) ∈ T \ H) (hi : q.U i ∈ q.isolates J) :
      f s(i,j) = (if q.U j ∈ J ∩ q.ordinary then 1 else 0) := by
    obtain ⟨hf,_,_⟩ := q.block_mem.mp (ht.sub (mem_sdiff.mp he).1)
    have no : q.U i ∉ J ∩ q.ordinary := fun e =>
      (mem_sdiff.mp (mem_filter.mp hi).1).2 (mem_inter.mp e).2
    unfold f
    rw [q.touches_pair (q.mem_F.mp hf).ne,ite_eq_right no,zero_add]
  have first : E₁.card + 1 ≤ (q.heavyClasses H J).card + (q.separatorIsolates J).card := by
    refine extra_rank_on hj hh ht keep (filter_subset _ _) (filter_subset _ _) ?_
    intro i j he hi
    obtain ⟨ht',le⟩ := mem_filter.mp he
    rw [both ht' hi] at le
    split at le
    next hu =>
      have edge := q.adj_of_mem (ht.sub.trans (q.block_sub J)) (mem_sdiff.mp ht').1
      exact mem_filter.mpr ⟨hi,isolate_contact_splits hj.1 hu hi
        (q.indexed_le (ht.sub.trans (q.block_sub J)) edge.symm)⟩
    omega
  have second : E₂.card + 1 ≤ (q.heavyClasses H J).card + (∅ : Finset (Piece n)).card := by
    refine extra_rank_on hj hh ht keep (empty_subset _) (filter_subset _ _) ?_
    intro i j he hi
    obtain ⟨ht',le⟩ := mem_filter.mp he
    rw [both ht' hi] at le
    split at le <;> omega
  rw [card_empty] at second
  have eq : (∑ e ∈ T \ H, q.touchesIn (J ∩ q.ordinary) e) = E₁.card + E₂.card := by
    unfold E₁ E₂
    rw [card_filter,card_filter,← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨hf,_,_⟩ := q.block_mem.mp (ht.sub (mem_sdiff.mp he).1)
      unfold f
      rw [q.touches_pair (q.mem_F.mp hf).ne]
      split_ifs <;> omega
  omega

theorem inner_separator_limit (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (keep : H ⊆ T) :
    (q.innerMiss H T J).card ≤
      2*(q.separatorIsolates J).card + 4*((q.heavyClasses H J).card - 1) := by
  have flag (U) (hu : U ∈ J ∩ q.ordinary) :
      (q.flags H T U).card + 2 * q.valence H U ≤ 2 * q.valence T U := by
    have lim := q.flag_valence hj.1 hh ht keep (mem_inter.mp hu).1
    rw [ite_eq_left (mem_inter.mp hu).2] at lim
    exact lim
  have h := sum_le_sum flag
  rw [sum_add_distrib,← mul_sum,← mul_sum,q.incidence_count,q.incidence_count,
    ← sum_sdiff keep] at h
  have tests := inner_le_flags hj.1 hh ht keep
  have rank := ordinary_excess_rank hj hh ht keep
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.inner_separator_limit
