import Reservations.PathBonds

/-! # Losses on the terminal ends of edges in the retained cycles -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

namespace CycleSet
variable {q} (C : q.CycleSet J)

theorem opposite (hv : V ∈ q.terminals J) (he : (q.indexed C.pool).Adj V U) :
    U ∈ J ∩ q.ordinary := by
  refine mem_inter.mpr ⟨(q.indexed_local C.in_block he).2,?_⟩
  obtain ⟨i,j,rfl,rfl,ha⟩ := he
  obtain ⟨_,a,b,h,ho,_⟩ := mem_filter.mp (mem_inter.mp (C.sub (edgeGraph_adj.mp ha).1)).1
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ((mem_sdiff.mp hv).2 ho).elim
  exact ho

def toll (V U : Piece n) :=
  if (q.indexed C.pool).Adj V U then q.loss U + surcharge x V else 0

theorem end_face (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hv : V ∈ q.terminals J) :
    (1-Incidence.paperPolicy.f) * q.valence C.pool V ≤
    q.reception C.pool V + ∑ U ∈ J ∩ q.ordinary, C.toll V U := by
  have sub : J ∩ q.ordinary ⊆ J := inter_subset_left
  have hh : J.filter ((q.indexed C.pool).Adj V) ⊆ J ∩ q.ordinary :=
    fun U hu => C.opposite hv (mem_filter.mp hu).2
  have hf : (J ∩ q.ordinary).filter ((q.indexed C.pool).Adj V) =
      J.filter ((q.indexed C.pool).Adj V) :=
    Subset.antisymm (filter_subset_filter _ sub) (fun U hu => mem_filter.mpr
      ⟨hh hu,(mem_filter.mp hu).2⟩)
  have hb := q.blocks.sub _ (mem_filter.mp hj).1
  rw [q.neighbor_valence C.in_block,← hf,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter,
    q.reception_local hb C.in_block]
  refine le_trans ?_ (add_le_add (sum_le_sum_of_subset_of_nonneg sub
    (fun U _ _ => q.bond_nn hx C.pool V U)) le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro U hu
  simp only [toll,bond]
  split
  · rename_i ha
    have hv' := q.indexed_pool_core hj (q.indexed_mono C.sub ha.symm)
    obtain ⟨hu,ho⟩ := mem_inter.mp hu
    obtain ⟨hh,hl,_⟩ := mem_filter.mp ho
    obtain ⟨_,_,_,_,he,_⟩ := mem_filter.mp hh
    have g := (q.heavy hx hq hb (mem_filter.mp hj).2 hu
      (q.witness_neighbors (mem_filter.mp hj).1 hu ho) he hl hv').1
    rw [pairSum_comm]
    linarith only [g]
  simp

theorem toll_le (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) :
    (∑ V ∈ q.terminals J, C.toll V U) ≤ 2*q.loss U + q.extra U := by
  have hs : (q.terminals J).filter (fun V => (q.indexed C.pool).Adj V U) ⊆
      usable R.graph J U :=
    fun V hv => q.indexed_pool_core hj (q.indexed_mono C.sub (mem_filter.mp hv).2.symm)
  obtain ⟨hu,ho⟩ := mem_inter.mp hu
  simp only [toll,← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun V _ _ => add_nonneg
    (q.loss_nn hx (q.ordinary_final ho)) (surcharge_nn (x := x) V))).trans ?_
  rw [sum_add_distrib,sum_const,q.ordinary_degree (mem_filter.mp hj).1 hu ho,
    nsmul_eq_mul,Nat.cast_ofNat]
  exact add_le_add le_rfl (q.extra_le hj hu ho)

theorem terminal_bonds (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (1-Incidence.paperPolicy.f)*C.hits ≤ (∑ V ∈ q.terminals J, q.reception C.pool V) +
      2*q.hardLoss J + q.overcharge J := by
  by_cases hh : q.relevant J
  · rw [hits,Nat.cast_sum,mul_sum,add_assoc,q.hard_eq hh,blockLosses,overcharge,mul_sum,
      ← sum_add_distrib]
    refine (sum_le_sum fun _ hv => C.end_face hx hq hj hv).trans ?_
    rw [sum_add_distrib,sum_comm (s := q.terminals J) (t := J ∩ q.ordinary)]
    exact add_le_add le_rfl (sum_le_sum fun _ hu => C.toll_le hx hj hu)
  have h : C.hits = 0 := by simp [hits,C.enabled hh,valence,linksAt]
  rw [h,Nat.cast_zero,mul_zero]
  exact add_nonneg (add_nonneg (sum_nonneg (fun _ _ => q.reception_nn hx ..))
    (mul_nonneg (by norm_num) (q.hard_nn hx _))) (sum_nonneg (fun _ _ => q.extra_nn _))

end CycleSet

end Reservations.Bands.Region.Schedule
