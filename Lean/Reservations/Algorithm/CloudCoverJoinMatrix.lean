import CloudCoverSignedData
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The explicit rational table charges each occurrence exactly
once. Non-edges have a penalty strictly exceeding every possible
cost of a subset of the original edges. -/
noncomputable section
namespace Reservations.Paper.SignedJoin
open Finset TSPGap DirectedLP
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000

variable {E : Type} [Fintype E] {A : List Item} {f : E → Item}

theorem listed_sum (h : Lists A f) (g : Item → ℚ) :
    (A.map g).sum = ∑ i, g (f i) := by
  exact (h.map g).sum_eq.trans (Finset.sum_map_toList _ _)

theorem listed_any (h : Lists A f) (g : Item → Bool) :
    A.any g = true ↔ ∃ i, g (f i) = true := by
  simp only [List.any_eq_true,h.mem_iff,List.mem_map,mem_toList,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hg⟩
    exact ⟨i,hg⟩
  exact fun ⟨i,hi⟩ => ⟨_,⟨i,rfl⟩,hi⟩

namespace Layout
variable {V : Type} {G : MGraph V E} {n k : ℕ} {B : Layout G n k} {d : E → ℚ}

theorem lookup_eq (h : Lists A (B.item d)) (u v : Fin (n+k)) :
    lookup (n,A) (u.val,v.val) =
      if s(u,v) ∈ B.lift univ then ∑ e, if s(u,v) = B.arm false e then |d e| else 0
      else 1 + ∑ e, |d e| := by
  have mem : (∃ e, s(u,v) = B.arm false e ∨ s(u,v) = B.arm true e) ↔
      s(u,v) ∈ B.lift univ := by
    simp only [lift,halves,mem_union,mem_image,mem_univ,true_and,exists_or,eq_comm]
  simp only [lookup,listed_any h,listed_sum h]
  simp only [Bool.or_eq_true,B.leg_eq,B.mag_eq,mem]

theorem weight_eq (h : Lists A (B.item d)) (e : Sym2 (Fin (n+k))) :
    weights (n+k) (n,A) e =
      if e ∈ B.lift univ then ∑ i, if e = B.arm false i then |d i| else 0
      else 1 + ∑ i, |d i| := by
  induction e using Sym2.ind with
  | _ u v => exact lookup_eq h u v

theorem weight_nn (h : Lists A (B.item d)) (e : Sym2 (Fin (n+k))) :
    0 ≤ weights (n+k) (n,A) e := by
  rw [weight_eq h]
  split
  · exact sum_nonneg (fun i _ => by split <;> simp)
  exact add_nonneg zero_le_one (sum_nonneg fun i _ => abs_nonneg _)

theorem prices (h : Lists A (B.item d)) :
    B.Pricing (fun i => |(d i:ℝ)|) (realCost (weights (n+k) (n,A))) := by
  constructor
  · intro i
    have hi : B.arm false i ∈ B.lift univ := (B.mem_halves_left ..).mpr (mem_univ _)
    simp only [realCost,weight_eq h,if_pos hi,(B.arm_inj false).eq_iff]
    rw [Finset.sum_ite_eq,if_pos (mem_univ _),Rat.cast_abs]
  · intro i
    have hi : B.arm true i ∈ B.lift univ :=
      mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ _)))
    have ne (j : E) : B.arm true i ≠ B.arm false j :=
      fun eq => (by decide : true ≠ false) (B.unique eq).2
    simp [realCost,weight_eq h,hi,ne]
  · intro z hz
    rw [realCost,weight_eq h,if_neg hz,Rat.cast_add,Rat.cast_one,Rat.cast_sum]
    simp only [Rat.cast_abs]
    exact lt_add_of_pos_left _ zero_lt_one
  exact fun z => Rat.cast_nonneg.mpr (weight_nn h z)

end Layout
end Reservations.Paper.SignedJoin
#print axioms Reservations.Paper.SignedJoin.Layout.prices
