import CloudSupportDirect
import Reservations.CloudSupportTrials

/-!
# Full support on the supplied row-major matrix and edge list

The actual dot procedure reads the rational costs in matrix
order and the supplied LP point in lexicographic edge order. The
transformation leaves the original costs unchanged.
-/

namespace Reservations.Paper.Spread
open Finset MetricTSP Turing Turing.MultiTapeTM
open Manuscript.FullSupport
set_option maxHeartbeats 1800000

def prepared (p : Packed) : Packed := prepare dot p

theorem prepared_poly : ComputableInPolyTime prepared packedEnc packedEnc :=
  prepare_poly dot_poly

variable {n : ℕ} {a : List ℚ} {d : Prices n}

theorem prepared_matrix (p : Packed) : (prepared p).1 = p.1 := same_matrix dot p

theorem prepared_positive (hn : 3 ≤ n) (hd : Metric d)
    (hl : a.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n a))
    (hp : 0 < TSPGap.lpCost (realCost d) (edgeVec n a)) :
    let b := (prepared (input d,a)).2
    b.length = (edgePairs n).length ∧ IsHeldKarpFeasible (edgeVec n b) ∧
    (∀ e, ¬ e.IsDiag → 0 < edgeVec n b e) ∧
    0 < TSPGap.lpCost (realCost d) (edgeVec n b) ∧
    TSPGap.lpCost (realCost d) (edgeVec n b) ≤
      (1+(radius:ℝ))*TSPGap.lpCost (realCost d) (edgeVec n a) :=
  supplied_spec input_cut dot_scores hn hd hl hx hp

def run (next : Packed → List ℕ) (p : Packed) :=
  dispatch dot next ordered p

theorem run_poly {next : Packed → List ℕ}
    (time : ComputableInPolyTime next packedEnc (encList encNat)) :
    ComputableInPolyTime (run next) packedEnc (encList encNat) :=
  dispatch_poly dot_poly time cities_poly

theorem run_rejected (next : Packed → List ℕ) (p : Packed)
    (bad : shape p = false ∨ dot p ≤ 0 ∨ flatScore dot p < 0) :
    prepared p = p ∧ run next p = ordered p.1 :=
  rejected dot next ordered bad

theorem run_positive (next : Packed → List ℕ) (hn : 3 ≤ n) (hd : Metric d)
    (hl : a.length = (edgePairs n).length)
    (hp : 0 < TSPGap.lpCost (realCost d) (edgeVec n a)) :
    run next (input d,a) = next (prepared (input d,a)) :=
  by rw [run,dispatch,ite_eq_left ((valid_ready dot_scores hn hd hl).mpr hp)]; rfl

theorem run_delivers {next : Packed → List ℕ} (solver : PositiveGuarantee next)
    (hn : 3 ≤ n) (hd : Metric d) (hl : a.length = (edgePairs n).length)
    (hx : IsHeldKarpFeasible (edgeVec n a)) :
    Delivers d (edgeVec n a) (run next (input d,a)) :=
  supplied_delivers input_cut dot_scores solver ordered (ordered_tour d)
    hn hd hl hx

theorem run_zero (next : Packed → List ℕ) (hd : Metric d)
    (hl : a.length = (edgePairs n).length)
    (hz : TSPGap.lpCost (realCost d) (edgeVec n a) = 0) :
    run next (input d,a) = List.range n := by
  have he : dot (input d,a) = 0 := Rat.cast_eq_zero (α := ℝ) |>.mp ((dot_scores d hd a hl).trans hz)
  rw [(run_rejected next _ (.inr (.inl he.le))).2,ordered,width_input]

theorem malformed (next : Packed → List ℕ) (p : Packed)
    (bad : p.1.1 < 3 ∨ p.1.2.length ≠ p.1.1 * p.1.1 ∨
      p.2.length ≠ (edgePairs p.1.1).length) :
    prepared p = p ∧ run next p = ordered p.1 ∧ (run next p).length ≤ p.1.2.length := by
  have hshape : shape p = false := by
    rw [length_edgePairs] at bad
    simp only [shape,Bool.and_eq_false_iff,decide_eq_false_iff_not,not_le]
    tauto
  obtain ⟨eq,h⟩ := run_rejected next p (.inl hshape)
  exact ⟨eq,h,by rw [h,ordered,List.length_range]; exact min_le_left _ _⟩

theorem prepared_unconditional (p : Packed) :
    (prepared p).1 = p.1 ∧ (prepared p).2.length = p.2.length ∧
      (ready dot p → 0 < dot p + flatScore dot p) :=
  ⟨prepared_matrix p,same_size _ p,fun h => (guarded dot h).2.2.2.2⟩

end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.prepared_positive
#print axioms Reservations.Paper.Spread.run_delivers
#print axioms Reservations.Paper.Spread.run_zero
#print axioms Reservations.Paper.Spread.malformed
