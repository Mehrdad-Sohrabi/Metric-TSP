import Reservations.CloudLayerIntegral
import Reservations.PathAdvancePairPaid

/-! # Using one turn allowance on all three fee profiles

Apply the sharper integral to the maximal star assignment. If there
is a marked isolate, its height suffices to pay the extra turn.
Otherwise, the higher end allowance and the payment for two consecutive
assignments are used under their respective hypotheses. -/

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

def strongLayers (q : Schedule R R.children) (H : Labels q.final.card)
    (J : Finset (Piece n)) (disc : ℕ) : Prop :=
  ∀ (S : Labels q.final.card) (_ : q.Assignments J S) (o : q.Orientation H J) (w : ℝ),
    o.risk S disc w → 3*(disc:ℤ)+4 ≤ 2*((q.heavyClasses H J).card:ℤ) +
      (q.countedIsolates J w).card + (q.uncountedHeavy J w).card

def endFunds (k disc : ℕ) : ℝ := 0.23996*((k:ℝ)-1) - 0.0191 - 0.11602*(disc:ℝ)

theorem fee_cover {k disc : ℕ} {fee : ℤ} (shape : feeProfile k disc fee) :
    (Column.ell:ℝ)*(0.001*(fee:ℝ)) ≤ endFunds k disc + 0.00955 ∧
    0.3448 ≤ endFunds k disc := by
  rcases shape with ⟨hk,hd,hf⟩|⟨hk,hd,hf⟩|⟨hk,hd,hf⟩
  · rw [show k = 3 by omega,show disc = 1 by omega,hf]
    norm_num [endFunds,Column.ell]
  · rw [show k = 4 by omega,show disc = 1 by omega,hf]
    norm_num [endFunds,Column.ell]
  rw [show k = 5 by omega,show disc = 2 by omega,hf]
  norm_num [endFunds,Column.ell]

end Orientation
namespace BranchBatch.TracePlan
open Orientation (strongLayers endFunds feeProfile fee_cover)
open MissBatch (solo)
variable {B : q.BlockTrees} {N : q.BranchBatch (B.heavy J) T J} (C : N.TracePlan)
  {disc : ℕ} {fee : ℤ}

theorem profile_forest (hx : x ∈ subtourLP n) (hq : q.Full)
    (many : 2 ≤ (q.isolates J \ q.marked J).card)
    (ha : q.spare (B.heavy J) J = 0)
    (shape : feeProfile (q.heavyClasses (B.heavy J) J).card disc fee)
    (strong : strongLayers q (B.heavy J) J disc)
    (add : Piece n → ℝ)
    (safe : ∀ W ∈ q.isolates J \ q.marked J, ∀ z : ℝ, 0 ≤ z →
      (∀ V ∈ J ∩ q.ordinary, q.bond q.F V W ≤ z) → C.combined W + add W ≤ mixedDebt z) :
    (∑ W ∈ q.isolates J, C.combined W) + q.allMarks J +
      0.07*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) +
      (∑ W ∈ q.isolates J \ q.marked J, add W) ≤
    B.completionCap J + q.directBudget J +
      endFunds (q.heavyClasses (B.heavy J) J).card disc + 0.00955 + 0.038*q.endHeight J := by
  have hj := N.path.rel
  obtain ⟨S,g,p,_,top,eq⟩ := maximal_assignments hj
  have paid := Orientation.sharp_integral hx hq hj N.path.base (B.best _ (mem_filter.mp hj.1).1)
    g 1.212 (-0.426) (0.001*(fee:ℝ))
    (fun o w => o.profile_layer g hj N.path.base many ha shape w (strong S g o w))
  rw [←eq] at paid
  have stars : (∑ W ∈ q.isolates J \ q.marked J, (C.combined W + add W)) ≤
      ∑ W ∈ q.isolates J \ q.marked J, mixedDebt (q.bond q.F (p W) W) :=
    sum_le_sum fun W hw => safe W hw _ (q.bond_nn hx ..) (top W)
  rw [sum_add_distrib] at stars
  have splitMarks := sum_inter_add_sum_sdiff (q.marked J) (q.isolates J) (q.height J)
  rw [inter_comm] at splitMarks
  rw [←sum_inter_add_sum_sdiff (q.isolates J) (q.marked J)]
  unfold BlockTrees.completionCap endHeight
  linarith only [stars,C.mixed_height hx hq,paid,splitMarks,(fee_cover shape).1]

theorem profile_payment (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full)
    (many : 2 ≤ (q.isolates J \ q.marked J).card)
    (ha : q.spare (B.heavy J) J = 0)
    (shape : feeProfile (q.heavyClasses (B.heavy J) J).card disc fee)
    (strong : strongLayers q (B.heavy J) J disc) :
    (∑ W ∈ q.isolates J, C.combined W) + q.allMarks J ≤
    B.completionCap J + q.directBudget J + endFunds (q.heavyClasses (B.heavy J) J).card disc +
      C.lossReserve + C.unusedTurns := by
  have pool := C.loss_reserve zero hx hq
  have free := C.unused_nn hx hq
  have base := C.profile_forest hx hq many ha shape strong (fun _ => 0) fun W hw _ nn top => by
    rw [add_zero]
    exact le_min (C.combined_cap (mem_sdiff.mp hw).1 nn top)
      (C.combined_peak (mem_sdiff.mp hw).1 nn top)
  rw [sum_const_zero,add_zero] at base
  rcases (q.isolates J ∩ q.marked J).eq_empty_or_nonempty with empty | hi
  · rw [empty,sum_empty] at base
    by_cases tight : C.unusedTurns < 0.00955
    · by_cases stack : C.stackedEnds
      · obtain ⟨U,hu,_,hit⟩ := stack
        obtain ⟨V,hv,rfl⟩ := mem_image.mp hit
        have h := C.profile_forest hx hq many ha shape strong
          (fun W => 0.2*solo (q.bond q.F (C.peer V) W))
          fun _ hw _ nn top => C.adjacent_cap hv (mem_sdiff.mp hu).1 (mem_sdiff.mp hw).1 nn top
        have clear : q.isolates J \ q.marked J = q.isolates J :=
          sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr empty)
        rw [empty,sum_empty,clear,←mul_sum] at h
        have p := C.adjacent_payment hx hq tight hv hu
        unfold singleFees at p
        linarith only [h,p,pool]
      have high := C.high_reserve zero hx hq tight stack
      have general := C.end_forest hx hq many
      rw [ha,Int.cast_zero,empty,sum_empty] at general
      linarith only [base,general,high,free,pool,(fee_cover shape).2]
    linarith only [base,pool,tight]
  have h : (1:ℝ) ≤ ((q.isolates J ∩ q.marked J).card:ℝ) := by
    exact_mod_cast (show 1 ≤ (q.isolates J ∩ q.marked J).card from card_pos.mpr hi)
  linarith only [h,isolate_height hx hq N.path.rel,base,pool,free]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.profile_payment
