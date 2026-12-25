import Reservations.CloudAcyclicRestore
import Reservations.PathAdvanceSeriesRank

/-! # Bounding the layer rank in the presence of heavy cycles

In the terminal-only graph each missing heavy link incurs at most one
unit of valence excess, in addition to the excess computed on the basis.
The resulting bound has the same coefficients as for a forest and an
extra charge of twice the cycle rank. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}


theorem BranchForest.pool_terminal_count (b : q.BranchForest H T J) :
    (∑ V ∈ q.terminals J, q.valence (q.heavyPool J) V) + 2*(q.isolates J).card +
      2*(q.heavyClasses H J).card = 2*(q.terminals J).card + 2*q.cycles J := by
  have hd : Disjoint (J ∩ q.ordinary) (q.terminals J) :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hv).2 (mem_inter.mp hu).2
  have eq : (J ∩ q.ordinary) ∪ q.terminals J = J := by
    ext V
    simp only [mem_union,mem_inter,terminals,mem_sdiff]
    tauto
  have h := sum_union (f:=q.valence H) hd
  rw [eq,q.valence_sum (b.base.sub.trans inter_subset_right),q.pool_incidence b.base.sub,
    inter_eq_right.mpr (q.no_internal_cycle b.rel b.first)] at h
  have t := sum_union (f:=q.valence (q.heavyPool J)) hd
  have pool : q.heavyPool J ⊆ q.blockEdges J := inter_subset_right
  rw [eq,q.valence_sum pool,q.pool_incidence (show q.heavyPool J ⊆ q.heavyPool J from Subset.rfl),
    inter_eq_right.mpr (show q.insideLinks J ⊆ q.heavyPool J from filter_subset _ _)] at t
  have := b.terminal_count
  have := q.cycles_eq b.rel b.base
  omega

theorem BranchForest.pool_excess_valence (b : q.BranchForest H T J) :
    ((∑ U ∈ q.terminals J, (q.valence (q.heavyPool J) U - 1):ℕ):ℤ) ≤ q.spare H J + 2*q.cycles J := by
  have each (U) (hu : U ∈ q.terminals J) :
      q.valence (q.heavyPool J) U - 1 + 1 ≤ q.valence (q.heavyPool J) U + (if U ∈ q.isolates J then 1 else 0) := by
    split
    · omega
    next off =>
      have := positive_off_isolate b.rel b.base (q.terminal_sub J hu) off
      have cmp : q.valence H U ≤ q.valence (q.heavyPool J) U :=
        card_le_card (q.linksAt_mono b.base.sub U)
      omega
  have h := sum_le_sum each
  have sub : q.isolates J ⊆ q.terminals J := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sub,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h
  have := b.pool_terminal_count
  unfold spare
  omega

namespace Orientation
variable (o : q.Orientation H J)

variable {w : ℝ} {C : Finset (Piece n)}

def poolCorrection (w : ℝ) (U : Piece n) : ℕ :=
  (q.valence (q.heavyPool J) U - 1) + (if U ∈ o.offCore w then 2 else 0) +
    (if U ∈ q.uncountedHeavy J w then 2 else 0)

private theorem pool_counted_size (hj : J ∈ q.cyclic) 
    (hc : C ∈ clusters (terminalCore q J w) (q.terminals J))
    (h : U ∈ C) (hit : U ∈ q.counted J w) :
    3 ≤ C.card + o.poolCorrection w U := by
  have uj := (mem_sdiff.mp (component_sub hc h)).1
  have use := (mem_filter.mp (mem_filter.mp hit).1).2.2.2.1
  have low : usable R.graph J U ⊆ C.erase U ∪ J.filter ((q.indexed (q.heavyPool J)).Adj U) := by
    intro V hv
    obtain ⟨vj,uv⟩ := mem_usable.mp hv
    by_cases vo : V ∈ q.ordinary
    · exact mem_union_right _ (mem_filter.mpr ⟨vj,by
        exact (q.ordinary_link hj vj vo (usable_symm uj hv)).symm⟩)
    have e : (terminalCore q J w).Adj U V :=
      ⟨uv,.inl fun u => (mem_sdiff.mp u).2 hit⟩
    exact mem_union_left _ (by
      rw [component_eq hc h]
      exact adjacent_mem (component_sub hc h) (mem_sdiff.mpr ⟨vj,vo⟩) e)
  have bound := (card_le_card low).trans (card_union_le _ _)
  have sub : q.heavyPool J ⊆ q.blockEdges J := inter_subset_right
  rw [use,card_erase_of_mem h,←q.neighbor_valence sub] at bound
  have pos := card_pos.mpr (show C.Nonempty from ⟨U,h⟩)
  unfold poolCorrection
  omega

private theorem pool_no_hit (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hc : C ∈ clusters (terminalCore q J w) (q.terminals J))
    (unc : ∀ U ∈ C, U ∉ q.counted J w) (h : U ∈ C) (wi : U ∈ q.isolates J) :
    U ∈ o.offCore w := by
  have hu : U ∈ q.uncounted J w := mem_sdiff.mpr ⟨component_sub hc h,unc U h⟩
  refine mem_filter.mpr ⟨hu,fun V hv => ?_⟩
  suffices U = V by exact this ▸ hu
  refine propagate_reachable (mem_cluster.mp hv).2 (fun V => U = V) rfl ?_
  intro X Y eq he
  subst X
  have edge := (q.indexed_union he.1).resolve_left (q.isolate_no_heavy hj hh wi)
  have high := (o.high_end edge).resolve_left (unc U h)
  have sub : o.edges w ⊆ o.edges 0 := fun e ha => mem_filter.mpr
    ⟨(mem_filter.mp ha).1,(q.height_range hx hq hj (o.fromMark e)).1⟩
  have a : (terminalCore q J w).Adj U Y :=
    ⟨(mem_usable.mp (direct_core o (q.indexed_mono sub edge))).2,
     .inr fun low => (mem_sdiff.mp low).2 high⟩
  have yc : Y ∈ C := by
    rw [component_eq hc h]
    exact (mem_erase.mp (adjacent_mem (component_sub hc h) (q.counted_sub J w high) a)).2
  exact (unc _ yc high).elim

theorem pool_terminal_size (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J)) 
    (hc : C ∈ clusters (terminalCore q J w) (q.terminals J)) :
    3 ≤ C.card + ∑ U ∈ C, o.poolCorrection w U := by
  have pay (U) (hu : U ∈ C) : o.poolCorrection w U ≤ ∑ V ∈ C, o.poolCorrection w V :=
    single_le_sum (fun _ _ => Nat.zero_le _) hu
  by_cases some : ∃ U ∈ C, U ∈ q.counted J w
  · obtain ⟨U,hu,hit⟩ := some
    exact (o.pool_counted_size hj hc hu hit).trans (Nat.add_le_add_left (pay U hu) _)
  push Not at some
  obtain ⟨U,hu⟩ := component_nonempty hc
  have pos := card_pos.mpr (show C.Nonempty from ⟨U,hu⟩)
  have le := pay U hu
  conv_lhs at le => unfold poolCorrection
  by_cases wi : U ∈ q.isolates J
  · rw [ite_eq_left (o.pool_no_hit hx hq hj hh hc some hu wi)] at le
    omega
  have hit : U ∈ q.uncountedHeavy J w := mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨component_sub hc hu,some U hu⟩,wi⟩
  rw [ite_eq_left hit] at le
  omega

theorem pool_terminal_total (hx : x ∈ subtourLP n) (hq : q.Full) (b : q.BranchForest H T J)
    (w : ℝ) :
    3*((clusters (terminalCore q J w) (q.terminals J)).card:ℤ) ≤
      (q.terminals J).card + q.spare H J + 2*q.cycles J + 2*(o.offCore w).card +
        2*(q.uncountedHeavy J w).card := by
  have flatten : (∑ U ∈ q.terminals J, o.poolCorrection w U) =
      ∑ C ∈ clusters (terminalCore q J w) (q.terminals J), ∑ U ∈ C, o.poolCorrection w U := by
    conv_lhs => rw [← clusters_biUnion (terminalCore q J w) (q.terminals J)]
    exact sum_biUnion (clusters_disjoint _ _)
  have count := sum_le_sum (s:=clusters (terminalCore q J w) (q.terminals J))
    fun C hc => o.pool_terminal_size hx hq b.rel.1 b.base hc
  rw [sum_const,smul_eq_mul,sum_add_distrib,clusters_sum_card,← flatten] at count
  have f (I : Finset (Piece n)) (hi : I ⊆ q.terminals J) :
      (∑ U ∈ q.terminals J, if U ∈ I then (2:ℕ) else 0) = I.card*2 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi,sum_const,smul_eq_mul]
  have off : o.offCore w ⊆ q.uncounted J w := filter_subset _ _
  have heavy : q.uncountedHeavy J w ⊆ q.uncounted J w := sdiff_subset
  unfold poolCorrection at count
  rw [sum_add_distrib,sum_add_distrib,f _ (off.trans sdiff_subset),
    f _ (heavy.trans sdiff_subset)] at count
  have := b.pool_excess_valence
  omega

end Orientation
namespace PriceRun
variable {B : q.BlockTrees} {D : q.PriceSeed} (P : PriceRun D B)

theorem basis_discount_rank (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (b : q.BranchForest (B.heavy J) T J)
    (o : q.Orientation (B.heavy J) J) (g : q.Assignments J S)
    {w : ℝ} (hu : 2 ≤ (q.uncounted J w).card) :
    3*((P.discounted J).card:ℤ) ≤ (q.heavyClasses (B.heavy J) J).card +
      ((q.uncountedHeavy J w).card:ℤ) + o.surplus S w + o.rS S w + 2*q.spare (B.heavy J) J +
      2*q.cycles J := by
  have total := o.pool_terminal_total hx hq b w
  have bound := P.basis_clusters hs b.rel b.first o w
  have layer := g.layer b.rel.1 b.base o w
  have size := selected_card layer.sub layer.before
  have second := layer.second
  rw [q.selected_count b.rel.1 b.base w] at second
  obtain ⟨image,_,left⟩ := layer.images hu
  have base := q.component_count b.rel.1 b.base
  unfold Orientation.offCore Orientation.terminalCore spare at total
  unfold Orientation.surplus Orientation.rB Orientation.rS spare
  unfold componentRank at second ⊢
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.basis_discount_rank
