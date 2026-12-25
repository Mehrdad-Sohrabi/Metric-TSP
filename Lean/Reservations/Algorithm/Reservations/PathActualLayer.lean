import Reservations.PathLeafForest

/-!
# Instantiating the selected-component layer for the regional graph
Every unmarked-isolate assignment preserves the selected components
on heavy contraction. The per-height rank argument now applies to
the actual two indexed graphs.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.Assignments
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
open Paths.Graphic
set_option maxHeartbeats 2100000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {H S : Labels q.final.card} {J : Finset (Piece n)}
  (a : q.Assignments J S) {U V : Piece n}

def move (U : Piece n) := if U ∈ a.leaves then a.owner U else U

theorem move_fixed (ho : U ∈ q.ordinary) : a.move U = U :=
  ite_eq_right fun h => a.not_ordinary h ho

theorem move_edge (he : (q.indexed S).Adj U V) : a.move U = a.move V := by
  rcases a.only _ _ he with ⟨hu,rfl⟩|⟨hv,rfl⟩
  · rw [a.move_fixed (a.host _ hu)]
    exact ite_eq_left hu
  rw [a.move_fixed (a.host _ hv)]
  exact (ite_eq_left hv).symm

def starLift (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (t : ℝ) :
    StarLift (q.indexed H) (q.indexed (H ∪ S)) J (q.uncounted J t) where
  owner := a.move
  sub := q.indexed_mono subset_union_left
  fixed := fun v hv => ite_eq_right fun h => (mem_sdiff.mp hv).2 (a.uncounted h t)
  lift := by
    intro u hu v hv he
    rcases q.indexed_union he with he|he
    · have hn : u ∉ a.leaves := fun h => a.free hj hh h he
      have hn' : v ∉ a.leaves := fun h => a.free hj hh h he.symm
      rw [move,move,ite_eq_right hn,ite_eq_right hn']
      exact Adj.reachable (show (Exposure.remaining (q.indexed H) J).Adj u v from ⟨he,hu,hv⟩)
    rw [a.move_edge he]

include a in
theorem star_simple (hh : Forest H (q.heavyPool J)) (t : ℝ) :
    SimpleOutside (q.indexed (H ∪ S)) J (q.uncounted J t) := by
  apply outside_independent
  intro U hu V hv he
  have ht := (q.indexed_union he).elim (q.basis_touches hh) a.touches
  exact ht.elim (fun h => q.ordinary_out _ _ h hu) (fun h => q.ordinary_out _ _ h hv)

include a in
theorem after_simple (hh : Forest H (q.heavyPool J)) (o : q.Orientation H J) (t : ℝ) :
    SimpleOutside (q.indexed (H ∪ S ∪ o.edges t)) J (q.uncounted J t) := by
  apply outside_independent
  intro U hu V hv he
  rcases q.indexed_union he with he|he
  · have ht := (q.indexed_union he).elim (q.basis_touches hh) a.touches
    exact ht.elim (fun h => q.ordinary_out _ _ h hu) (fun h => q.ordinary_out _ _ h hv)
  exact (o.high_end he).elim (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2

def layer (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (o : q.Orientation H J) (t : ℝ) :
    Layer (core R.graph J) (q.indexed H) (q.indexed (H ∪ o.edges t))
      (q.indexed (H ∪ S)) (q.indexed (H ∪ S ∪ o.edges t)) J (q.uncounted J t) where
  core := (mem_filter.mp hj).2.core_biconnected
  sub := q.uncounted_sub _ _
  base := q.indexed_mono subset_union_left
  direct := q.indexed_mono (union_subset_union subset_union_left Subset.rfl)
  star := q.indexed_mono subset_union_left
  lift := a.starLift hj hh t
  kept := o.retained hh hj t
  initial := Orientation.initial_simple hh t
  before := o.retained_simple hh t
  middle := a.star_simple hh t
  after := a.after_simple hh o t

end Reservations.Bands.Region.Schedule.Assignments
