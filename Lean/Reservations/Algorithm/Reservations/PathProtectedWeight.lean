import Reservations.PathTestBalance

/-!
# Section 6.3, separating tests with outward chords

The two-color schedule keeps one half of all eligible prizes at
vertices with no further neighbors. On an edited block at most four
additional witnesses may have been affected. The positive-increment
payment bounds the total extra debit there by exactly four times f.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Polygon.Problem
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J F : Finset (Piece n)} {H T : Labels q.final.card}
  {S : q.PriceSeed} {B : q.BlockTrees} {U V W : Piece n}

def eligibleAt (q : Schedule R R.children) (T : Labels q.final.card) (J : Finset (Piece n))
    (G : Edges n) (U : Piece n) :=
  if Even (crossings U G) then q.prize T J U else 0

def clearPart (q : Schedule R R.children) (T : Labels q.final.card)
    (J : Finset (Piece n)) (G : Edges n) (F : Finset (Piece n)) (U : Piece n) :=
  if U ∉ F ∧ (q.neighbors U).card ≤ 2 then q.eligibleAt T J G U else 0

def chordPart (q : Schedule R R.children) (T : Labels q.final.card)
    (J : Finset (Piece n)) (G : Edges n) (U : Piece n) :=
  if (q.neighbors U).card ≤ 2 then 0 else q.eligibleAt T J G U

def chordWeight (q : Schedule R R.children) (T : Labels q.final.card)
    (J : Finset (Piece n)) (G : Edges n) := ∑ U ∈ J, q.chordPart T J G U

theorem eligibleAt_nn (q : Schedule R R.children) (T J G U) :
    0 ≤ q.eligibleAt T J G U := ite_nonneg (q.prize_nn _ _ _) le_rfl

theorem clear_nn (q : Schedule R R.children) (T J G F U) :
    0 ≤ q.clearPart T J G F U := ite_nonneg (q.eligibleAt_nn _ _ _ _) le_rfl

theorem chord_nn (q : Schedule R R.children) (T J G U) :
    0 ≤ q.chordPart T J G U := ite_nonneg le_rfl (q.eligibleAt_nn _ _ _ _)

theorem clear_and_chord (q : Schedule R R.children) (T J G) :
    (∑ U ∈ J, q.clearPart T J G ∅ U) = q.eligibleSum T J G - q.chordWeight T J G := by
  rw [chordWeight,eligibleSum,← sum_sub_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases h : (q.neighbors U).card ≤ 2 <;> simp [clearPart,chordPart,eligibleAt,h]

namespace OrientedBlock
variable (b : q.OrientedBlock J H T) (G : Edges n)

theorem weight_eligible (U) : b.dirs.weight G U ≤ q.eligibleAt T J G U := by
  rw [HeavyDirections.weight,eligibleAt]
  split
  · exact sum_le_sum_of_subset_of_nonneg (b.dirs.tests_sub U)
      fun _ _ _ => le_max_left _ _
  exact le_rfl

theorem remaining_positive (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ∈ q.cyclic) (ha : b.bypass = J) (hf : F.card ≤ 4) :
    (b.bill G).unblocked - (b.bill G).dPlus - 4*(Column.f:ℝ) - q.chordWeight T J G ≤
      ∑ U ∈ J, q.clearPart T J G F U := by
  have h₁ (U) (hu : U ∈ J ∩ q.ordinary) :
      b.dirs.weight G U - b.dirs.bypassShare G b.bypass U ≤
      q.clearPart T J G F U + q.chordPart T J G U + (if U ∈ F then (Column.f:ℝ) else 0) := by
    by_cases h : U ∈ F
    · rw [ite_eq_left h]
      refine (b.positive_cap G hx hq hj ha hu).trans ?_
      refine le_add_of_nonneg_of_le (add_nonneg (q.clear_nn ..) (q.chord_nn ..)) ?_
      split
      · exact le_rfl
      exact Incidence.paperPolicy.nonneg
    have eq : q.clearPart T J G F U + q.chordPart T J G U = q.eligibleAt T J G U := by
      by_cases hc : (q.neighbors U).card ≤ 2 <;> simp [clearPart,chordPart,h,hc]
    rw [eq,ite_eq_right h,add_zero]
    exact (sub_le_self _ (b.dirs.bypass_nn G b.bypass U)).trans (b.weight_eligible G U)
  have h₂ := sum_le_sum h₁
  have h₃ : (∑ U ∈ J ∩ q.ordinary, q.clearPart T J G F U) ≤ ∑ U ∈ J, q.clearPart T J G F U :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => q.clear_nn ..)
  have h₄ : (∑ U ∈ J ∩ q.ordinary, q.chordPart T J G U) ≤ q.chordWeight T J G :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => q.chord_nn ..)
  have hh : (((J ∩ q.ordinary ∩ F).card:ℝ)) ≤ 4 :=
    by exact_mod_cast (card_le_card (inter_subset_right (s₁:=J ∩ q.ordinary) (s₂:=F))).trans hf
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    sum_const,nsmul_eq_mul] at h₂
  rw [b.weight_total G hx hj]
  simp only [bill]
  linarith only [h₂,h₃,h₄,mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (Column.f:ℝ) from Incidence.paperPolicy.nonneg)]

end OrientedBlock
end Reservations.Bands.Region.Schedule
