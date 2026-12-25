import Reservations.PathAdvanceSeriesSmall
import Reservations.PathAdvanceBranchCount

/-! # Terminal components paid by valence excess and uncounted vertices -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}

theorem BranchForest.excess_valence (b : q.BranchForest H T J) (zero : q.cycles J = 0) :
    ((∑ U ∈ q.terminals J, (q.valence H U - 1):ℕ):ℤ) ≤ q.spare H J := by
  have each (U) (hu : U ∈ q.terminals J) :
      q.valence H U - 1 + 1 ≤ q.valence H U + (if U ∈ q.isolates J then 1 else 0) := by
    split
    · omega
    next off =>
      have := positive_off_isolate b.rel b.base (q.terminal_sub J hu) off
      omega
  have h := sum_le_sum each
  have sub : q.isolates J ⊆ q.terminals J := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sub,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h
  have := b.terminal_count
  unfold spare
  omega

namespace Orientation
variable (o : q.Orientation H J)

theorem terminal_total (hx : x ∈ subtourLP n) (hq : q.Full) (b : q.BranchForest H T J)
    (zero : q.cycles J = 0) (w : ℝ) :
    3*((clusters (terminalCore q J w) (q.terminals J)).card:ℤ) ≤
      (q.terminals J).card + q.spare H J + 2*(o.offCore w).card +
        2*(q.uncountedHeavy J w).card := by
  have basis : H = q.heavyPool J := by
    have a := q.cycles_eq b.rel b.base
    rw [zero,zero_add] at a
    exact eq_of_subset_of_card_le b.base.sub a.ge
  have flatten : (∑ U ∈ q.terminals J, o.correction w U) =
      ∑ C ∈ clusters (terminalCore q J w) (q.terminals J), ∑ U ∈ C, o.correction w U := by
    conv_lhs => rw [← clusters_biUnion (terminalCore q J w) (q.terminals J)]
    exact sum_biUnion (clusters_disjoint _ _)
  have count := sum_le_sum (s:=clusters (terminalCore q J w) (q.terminals J))
    fun C hc => o.terminal_size hx hq b.rel.1 b.base basis hc
  rw [sum_const,smul_eq_mul,sum_add_distrib,clusters_sum_card,← flatten] at count
  have f (I : Finset (Piece n)) (hi : I ⊆ q.terminals J) :
      (∑ U ∈ q.terminals J, if U ∈ I then (2:ℕ) else 0) = I.card*2 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi,sum_const,smul_eq_mul]
  have off : o.offCore w ⊆ q.uncounted J w := filter_subset _ _
  have heavy : q.uncountedHeavy J w ⊆ q.uncounted J w := sdiff_subset
  unfold correction at count
  rw [sum_add_distrib,sum_add_distrib,f _ (off.trans sdiff_subset),
    f _ (heavy.trans sdiff_subset)] at count
  have := b.excess_valence zero
  omega

end Orientation
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Orientation.terminal_total
