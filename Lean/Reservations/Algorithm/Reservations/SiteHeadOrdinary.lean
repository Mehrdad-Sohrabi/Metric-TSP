import Reservations.HeadOrdinary
import Reservations.HeadDropDebit
import Reservations.MixedPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Ordinary charge with a smaller credited incoming amount
An assignment need not spend the entire incident pool. Extra initial
mass only increases the right hand side by its own volume, even
when the whole pool exceeds the range of the ordinary estimate.
-/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset
open scoped Classical
variable {I V : Type*} (D : Cell I V)

theorem ordinary_part {mass credit : ℝ} (hI : ∑ i ∈ D.live, D.mass i ≤ mass)
    (hc : credit ≤ mass)
    (h : (D.e ≤ 1/3 ∧ credit ≤ 2) ∨ (D.e < 1/2 ∧ credit ≤ 1)) :
    D.loss ≤ mass - credit/2 + D.debit/2 := by
  have hsum := D.total mass hI
  have hsmall := D.off_bound
  have h0 := D.off_nonneg
  have h1 := D.compare_kept
  have h2 := D.off_debit
  have he : D.e < 1/2 := h.elim (fun h => by linarith [h.1]) And.left
  have h4 := D.four_max he
  rcases show D.large.card ≤ 1 ∨ D.large.card = 2 ∨ D.large.card = 3 ∨ D.large.card = 4 by
    omega with hk|hk|hk|hk
  · have hp : 0 ≤ ∑ i ∈ D.live, D.kept i := sum_nonneg D.keep_nn
    linarith [D.small hk]
  · rw [hk] at h1
    norm_num at h1
    linarith
  · rw [hk] at h1 h2
    norm_num at h1 h2
    rcases h with ⟨he',hi⟩|⟨he',hi⟩ <;> linarith
  · rw [hk] at h1 h2
    norm_num at h1 h2
    rcases h with ⟨he',hi⟩|⟨he',hi⟩ <;> linarith

end Reservations.Laminar.HeadTripod.Cell

namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Column Grid Bands HeadPole HeadT1
open Exterior.Controls.Region (mixedBill phiBill φ)
open scoped Classical
set_option maxHeartbeats 3900000

def ordinaryRange (e credit : ℝ) :=
  (e ≤ (y:ℝ) ∧ credit ≤ 2) ∨ (e ≤ (y:ℝ)+0.0735 ∧ credit ≤ 1)

def halfExtra (e : ℝ) :=
  ((cStar:ℝ)*mixedBill e + (cQ:ℝ)*φ*e)/2 - (cQ:ℝ)*phiBill e

theorem range_ordinary {e credit : ℝ} (h : ordinaryRange e credit) :
    (e ≤ 1/3 ∧ credit ≤ 2) ∨ (e < 1/2 ∧ credit ≤ 1) := by
  rcases h with h|h
  · exact .inl ⟨h.1.trans (by norm_num [y]),h.2⟩
  · exact .inr ⟨h.1.trans_lt (by norm_num [y]),h.2⟩

theorem half_range {e credit : ℝ} (h : ordinaryRange e credit) :
    e ≤ (y:ℝ)+0.0735 := h.elim (fun h => h.1.trans (by linarith)) And.left

theorem saved_nn {b : ℝ} (hb : 0 ≤ b) (e : ℝ) : 0 ≤ saved e b := by
  unfold saved
  split_ifs <;> first | exact le_rfl | exact mul_nonneg gamma_nn hb |
    exact mul_nonneg (by norm_num) gamma_nn

theorem supp_nn {e r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (art : Prop) :
    0 ≤ supplement e r b art := by
  unfold supplement
  split_ifs <;> first | exact le_rfl | exact extra_nn hr e b | exact le_min hb (by norm_num)

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (P : d.Region)

theorem extra_ge_saved {U : Piece (n+1)} (hu : U ∈ (L.localPlan P).final) :
    saved (Grid.excess x U) (P.outer U) ≤ localExtra P U := by
  have h := (L.localPlan P).final_sub hu
  have hr : 0 ≤ Grid.excess x U := by rw [child_excess_eq P h]; exact P.child_excess hx h
  have hb := P.outer_nn hx U
  have ha : 0 ≤ (if Bands.Region.Schedule.articulation P U then min (P.outer U) (1/2) else 0) := by
    split
    · exact le_min hb (by norm_num)
    exact le_rfl
  have he := mul_nonneg head_nn (add_nonneg ha (mul_nonneg
    (supp_nn (e := Grid.excess x P.P) hr hb (Bands.Region.Schedule.articulation P U))
    (F_nn (parent_excess_nn P hx))))
  unfold localExtra chainJoint
  dsimp only
  linarith only [he]

theorem localExtra_nn {U : Piece (n+1)} (hu : U ∈ (L.localPlan P).final) :
    0 ≤ localExtra P U := (saved_nn (P.outer_nn hx U) _).trans (extra_ge_saved L P hu)

theorem localExtra_sum_nn :
    0 ≤ ∑ U ∈ (L.localPlan P).final, localExtra P U :=
  sum_nonneg fun _ hu => localExtra_nn L P hu

theorem localExtra_sum :
    savings L P ≤ ∑ U ∈ (L.localPlan P).final, localExtra P U :=
  sum_le_sum fun _ hu => extra_ge_saved L P hu

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadTripod.Cell.ordinary_part
