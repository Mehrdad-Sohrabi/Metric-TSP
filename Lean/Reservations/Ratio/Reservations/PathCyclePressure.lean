import Reservations.PathCycleSet

/-! # The cost of cycles beyond the terminal rank -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

theorem relevant_two (hj : q.relevant J) : 2 ≤ (q.terminals J).card := by
  have h := hj.2.2
  unfold complex at h
  omega

namespace CycleSet
variable {q} (C : q.CycleSet J)

theorem real_cycle (he : C.pool.Nonempty) : C.tree.card < C.pool.card := by
  by_contra! hn
  have eq := eq_of_subset_of_card_le C.basis.sub hn
  have ha : (edgeGraph C.pool).IsAcyclic := eq ▸ C.basis.acyclic
  obtain ⟨e,h⟩ := he
  induction e using Sym2.ind with
  | _ i j =>
    have hn := (q.mem_F.mp (C.in_region h)).ne
    exact C.solid _ h (isAcyclic_iff_forall_adj_isBridge.mp ha
      (edgeGraph_adj.mpr ⟨h,fun eq => hn (congrArg q.U eq)⟩))

theorem vertices_count (hj : q.relevant J) (he : C.pool.Nonempty) :
    C.tree.card + (q.isolates J).card + 1 ≤ C.interior.card + (q.terminals J).card := by
  let V := q.vertices C.pool J
  have hsub : V ⊆ J := filter_subset _ _
  have hv : V ⊆ q.final := hsub.trans (q.blocks.sub _ (mem_filter.mp hj.1).1)
  have count := q.local_graph_count hv C.basis
    (fun i j h => (q.block_mem.mp (q.self_support C.in_block h)).2) C.in_region
  have hs : V \ q.ordinary ⊆ q.terminals J \ q.isolates J := by
    intro U hu
    obtain ⟨hu,ho⟩ := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hsub hu,ho⟩,q.isolated_out hj.1 C.sub hu⟩
  have hle := card_le_card hs
  have hc : (V \ q.ordinary).card + C.interior.card = V.card := card_sdiff_add_card_inter ..
  have hh := card_sdiff_add_card_eq_card (show q.isolates J ⊆ q.terminals J from
    filter_subset _ _)
  obtain ⟨U,hU⟩ := q.solid_meets hj.1 C.sub C.solid he (q.terminal_present hj)
  have hp : 0 < (clusters (q.indexed C.pool) V).card :=
    card_pos.mpr ⟨_,mem_image_of_mem _ (mem_inter.mp hU).1⟩
  omega

theorem rank_count (hj : q.relevant J) (h : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    C.tree.card + 2*(T \ H).card + 4 ≤
      2*(q.terminals J).card + C.interior.card + (C.pool.card-C.tree.card) := by
  have ht := q.relevant_two hj
  have hr := q.completion_rank hj.1 hj.2.1 h t hk
  rcases C.pool.eq_empty_or_nonempty with e|e
  · have hp := card_le_card C.basis.sub
    rw [e,card_empty] at hp ⊢
    omega
  have c := C.vertices_count hj e
  have hb := C.real_cycle e
  have hc := q.completion_count hj.1 h t hk
  have hm := q.classes_bound hj.1 h ht
  omega

theorem cycle_payment (hj : q.relevant J) (h : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (2-4*Incidence.paperPolicy.f)*q.cycles J ≤
      C.pressure + 4*Incidence.paperPolicy.f*
        (BlockTrees.rankCost q J - (T \ H).card) := by
  have h₁ : (C.hits:ℝ) + 2*C.interior.card = 2*C.pool.card :=
    by exact_mod_cast C.hits_eq (mem_filter.mp hj.1).1
  have h₂ : (q.cycles J:ℝ) + C.tree.card ≤ C.pool.card := by exact_mod_cast C.captures hj
  have h₃ : (C.tree.card:ℝ) + 2*(T \ H).card + 4 ≤
      2*(q.terminals J).card + C.interior.card + (C.pool.card:ℝ)-C.tree.card := by
    have h := C.rank_count hj h t hk
    have hh : C.tree.card+2*(T \ H).card+4+C.tree.card ≤
        2*(q.terminals J).card+C.interior.card+C.pool.card :=
      by have := card_le_card C.basis.sub; omega
    rw [le_sub_iff_add_le]
    exact_mod_cast hh
  rw [pressure,BlockTrees.rankCost,Nat.cast_sub (q.relevant_two hj),Nat.cast_ofNat]
  norm_num [Incidence.paperPolicy,Column.f]
  linarith only [h₁,h₂,h₃]

end CycleSet

namespace BlockTrees
variable {q} (B : BlockTrees q)

theorem order_cost (hj : q.relevant J) :
    B.countFee J = rankCost q J + q.cycles J := by
  have h := (mem_filter.mp hj.1).1
  have g : (((B.tree J \ B.heavy J).card:ℝ) + (q.strings J).card) + 1 =
      (q.terminals J).card + (q.cycles J:ℝ) := by
    exact_mod_cast q.rank_excess hj (B.basis _ h) (B.best _ h).toForest (B.best _ h).keeps
  rw [countFee,ite_eq_left hj,remainingRank,rankCost,Nat.cast_sub (q.relevant_two hj),Nat.cast_ofNat]
  linarith only [g]

theorem count_nn (J) : 0 ≤ B.countFee J := by
  by_cases ha : q.relevant J
  · rw [B.order_cost ha,rankCost]
    positivity
  rw [countFee,ite_eq_right ha]

end BlockTrees

end Reservations.Bands.Region.Schedule
