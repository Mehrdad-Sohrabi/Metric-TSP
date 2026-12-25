import Reservations.PathAdvanceSeriesMerge

/-! # Terminal-only components with fewer than three vertices -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
namespace Orientation
variable (o : q.Orientation H J) {w : ℝ} {C : Finset (Piece n)}

def terminalCore (q : Schedule R R.children) (J : Finset (Piece n)) (w : ℝ) :=
  retainedCore (core R.graph J) (q.uncounted J w)

def offCore (w : ℝ) :=
  unabsorbed (q.indexed (H ∪ o.edges w)) J (q.uncounted J w)

def correction (w : ℝ) (U : Piece n) : ℕ :=
  (q.valence H U - 1) + (if U ∈ o.offCore w then 2 else 0) +
    (if U ∈ q.uncountedHeavy J w then 2 else 0)

private theorem counted_size (hj : J ∈ q.cyclic) (basis : H = q.heavyPool J)
    (hc : C ∈ clusters (terminalCore q J w) (q.terminals J))
    (h : U ∈ C) (hit : U ∈ q.counted J w) :
    3 ≤ C.card + o.correction w U := by
  have uj := (mem_sdiff.mp (component_sub hc h)).1
  have use := (mem_filter.mp (mem_filter.mp hit).1).2.2.2.1
  have low : usable R.graph J U ⊆ C.erase U ∪ J.filter ((q.indexed H).Adj U) := by
    intro V hv
    obtain ⟨vj,uv⟩ := mem_usable.mp hv
    by_cases vo : V ∈ q.ordinary
    · exact mem_union_right _ (mem_filter.mpr ⟨vj,by
        rw [basis]
        exact (q.ordinary_link hj vj vo (usable_symm uj hv)).symm⟩)
    have e : (terminalCore q J w).Adj U V :=
      ⟨uv,.inl fun u => (mem_sdiff.mp u).2 hit⟩
    exact mem_union_left _ (by
      rw [component_eq hc h]
      exact adjacent_mem (component_sub hc h) (mem_sdiff.mpr ⟨vj,vo⟩) e)
  have bound := (card_le_card low).trans (card_union_le _ _)
  have sub : H ⊆ q.blockEdges J := basis ▸ inter_subset_right
  rw [use,card_erase_of_mem h,←q.neighbor_valence sub] at bound
  have pos := card_pos.mpr (show C.Nonempty from ⟨U,h⟩)
  unfold correction
  omega

private theorem no_hit (hx : x ∈ subtourLP n) (hq : q.Full)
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

theorem terminal_size (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J)) (basis : H = q.heavyPool J)
    (hc : C ∈ clusters (terminalCore q J w) (q.terminals J)) :
    3 ≤ C.card + ∑ U ∈ C, o.correction w U := by
  have pay (U) (hu : U ∈ C) : o.correction w U ≤ ∑ V ∈ C, o.correction w V :=
    single_le_sum (fun _ _ => Nat.zero_le _) hu
  by_cases some : ∃ U ∈ C, U ∈ q.counted J w
  · obtain ⟨U,hu,hit⟩ := some
    exact (o.counted_size hj basis hc hu hit).trans (Nat.add_le_add_left (pay U hu) _)
  push Not at some
  obtain ⟨U,hu⟩ := component_nonempty hc
  have pos := card_pos.mpr (show C.Nonempty from ⟨U,hu⟩)
  have le := pay U hu
  conv_lhs at le => unfold correction
  by_cases wi : U ∈ q.isolates J
  · rw [ite_eq_left (o.no_hit hx hq hj hh hc some hu wi)] at le
    omega
  have hit : U ∈ q.uncountedHeavy J w := mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨component_sub hc hu,some U hu⟩,wi⟩
  rw [ite_eq_left hit] at le
  omega

end Orientation
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Orientation.terminal_size
