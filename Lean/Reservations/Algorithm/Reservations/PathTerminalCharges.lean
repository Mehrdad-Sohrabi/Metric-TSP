import Reservations.PathBlockCount

/-! # Accounting for the terminal shortfall and its three incident surcharges -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Exposure
variable {A B C D : Finset (Piece n)} {s t : Step n}

abbrev thresholdQ : ℝ := Incidence.paperPolicy.θ
def oddsQ : ℝ := Incidence.odds thresholdQ

def isolatedByRemoval (U : Piece n) : Prop :=
  (∃ J ∈ q.cyclic, U ∈ J \ q.joints) ∧ ¬ ∃ a, q.Safe U a

def exposedFee (U : Piece n) :=
  if q.isolatedByRemoval U then max 0 (1-q.loss U) else 0

def otherFee (U : Piece n) :=
  if U ∈ q.other then Incidence.tau thresholdQ (q.loss U) else 0

def markPiece (J : Finset (Piece n)) (U : Piece n) :=
  if U ∈ q.marked J then q.mark U (usable R.graph J U) else 0

def markFee (U : Piece n) := ∑ J ∈ q.cyclic, q.markPiece J U

def endpointFee (U : Piece n) :=
  ∑ V ∈ q.final, if U ∈ q.sources V \ q.ordinary then surcharge x V else 0

def markTotal := ∑ J ∈ q.cyclic, ∑ U ∈ q.marked J, q.mark U (usable R.graph J U)

theorem oddsQ_pos : 0 < oddsQ := by
  exact div_pos theta_pos (sub_pos.mpr Incidence.paperPolicy.theta_lt)

theorem otherFee_nn (hx : x ∈ subtourLP n) (U) : 0 ≤ q.otherFee U := by
  rw [otherFee]
  split
  next ho =>
    obtain ⟨hu,_,_,_,_,h⟩ := mem_filter.mp (mem_sdiff.mp ho).1
    exact le_min (q.loss_nn hx hu) (mul_nonneg oddsQ_pos.le (sub_nonneg.mpr h.le))
  exact le_rfl

theorem exposedFee_nn (U) : 0 ≤ q.exposedFee U := ite_nonneg (le_max_left _ _) le_rfl

theorem markPiece_nn (J U) : 0 ≤ q.markPiece J U := by
  rw [markPiece]
  split
  next h => exact (mem_filter.mp h).2.2.2.2.le
  exact le_rfl

theorem markFee_nn (U) : 0 ≤ q.markFee U := sum_nonneg fun _ _ => q.markPiece_nn ..

theorem endpointFee_nn (U) : 0 ≤ q.endpointFee U :=
  sum_nonneg fun _ _ => ite_nonneg (surcharge_nn _) le_rfl

theorem otherFee_total : (∑ U ∈ q.final, q.otherFee U) = q.QX := by
  have h : q.other ⊆ q.final := sdiff_subset.trans (filter_subset _ _)
  simp only [otherFee,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]
  rfl

theorem markFee_total : (∑ U ∈ q.final, q.markFee U) = q.markTotal := by
  unfold markFee
  rw [sum_comm,markTotal]
  refine sum_congr rfl fun J hj => ?_
  have h : q.marked J ⊆ q.final := (filter_subset _ _).trans (q.blocks.sub _ (mem_filter.mp hj).1)
  simp only [markPiece,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]

theorem endpointFee_total : (∑ U ∈ q.final, q.endpointFee U) = ∑ V ∈ q.final, q.directInc V := by
  unfold endpointFee
  rw [sum_comm]
  refine sum_congr rfl fun V hv => ?_
  have h : q.sources V \ q.ordinary ⊆ q.final :=
    sdiff_subset.trans ((filter_subset _ _).trans (filter_subset _ _))
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]
  rfl

theorem positive_mark_le (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J) (ho : U ∈ q.other) (hl : q.loss U ≤ thresholdQ)
    (ha : A ⊆ usable R.graph J U) (hc : A.card = 3) :
    q.mark U A ≤ q.markFee U := by
  rcases le_or_gt (q.mark U A) 0 with h|h
  · exact h.trans (q.markFee_nn U)
  have hm := q.mark_of_triple hx hq hj hu ho hl ha hc h
  have he := (mem_filter.mp (mem_sdiff.mp ho).1).2.2.2.2.1
  have hh := q.marked_degree hx hq (q.blocks.sub _ (mem_filter.mp hj).1)
    (mem_filter.mp hj).2 hu (q.only_neighbors hj hu ho) he hl ha hc h
  refine le_trans ?_ (single_le_sum (s := q.cyclic) (f := fun J => q.markPiece J U)
    (fun _ _ => q.markPiece_nn ..) hj)
  rw [markPiece,ite_eq_left hm,hh]

theorem triple_surcharge (hj : J ∈ q.cyclic) (hu : U ∈ J)
    (ho : U ∈ q.other) (hl : q.loss U ≤ thresholdQ)
    (ha : A ⊆ usable R.graph J U) : (∑ V ∈ A, surcharge x V) ≤ q.endpointFee U := by
  have hs : A ⊆ q.final.filter fun V => U ∈ q.sources V \ q.ordinary := by
    intro V hv
    obtain ⟨hb,hj⟩ := mem_filter.mp hj
    obtain ⟨hc,hn⟩ := mem_sdiff.mp ho
    exact mem_filter.mpr ⟨q.blocks.sub _ hb (mem_usable.mp (ha hv)).1,
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hc,hl,J,hb,hj,hu,ha hv⟩,hn⟩⟩
  rw [endpointFee,← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => surcharge_nn _

end Reservations.Bands.Region.Schedule
