import CloudThirdScore

/-! The complete conditional cost and the final quotient estimate. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
attribute [local irreducible] upper itemCost ownerCost toss
variable [Fintype I] [Fintype J] (k : ℕ) (x : Mask A) (s : J → Bool)
    (H : J → Hint J) (u : I → ℝ) (r t w : J → ℝ)

def thirdCost :=
  (∑ i, D.itemCost k x (D.raw i) (u i)) +
  (∑ j, D.ownerCost k x s j (H j) (w j) (r j) (t j))

theorem third_toss (hh : D.Distinct) (hc : D.Coordinates) (hk : k < D.n)
    (ha : ∀ j, D.advised j (H j)) :
    D.toss k x s (fun y z => D.thirdCost (k+1) y z H u r t w) ≤ D.thirdCost k x s H u r t w := by
  unfold thirdCost
  rw [D.toss_add,D.toss_sum,D.toss_sum]
  exact add_le_add (sum_le_sum (fun i _ => D.item_toss _ _ _ _ _))
    (sum_le_sum (fun j _ => D.owner_toss _ _ _ hh hc hk j (ha j) _ _ _))

theorem third_initial (hh : D.Distinct) (hc : D.Coordinates)
    (ha : ∀ j, D.advised j (H j)) (hb : ∀ i, D.Below D.n (D.raw i))
    (hu : D.UnmarkedSupport u) (hw : ∀ j, 0 ≤ w j) :
    D.thirdCost 0 0 (fun _ => false) H u r t w ≤
      -D.third u r t w + thirdError*((∑ i, |u i|) + ∑ j, (|w j|+|r j|+|t j|)) := by
  have ordinary (i : I) : D.itemCost 0 0 (D.raw i) (u i) ≤
      -(u i*(7/12)) + thirdError*|u i| := by
    have h := D.item_initial hc (hb i) (u i)
    have he : D.fairPart (D.raw i) (u i) = u i*(7/12) := by
      by_cases hz : u i = 0
      · simp [fairPart,hz]
      obtain ⟨k,hk,ht,ho⟩ := hu i hz
      rw [fairPart,c,D.unmarked_zero D.bias hk ht ho,zero_div,add_zero]
    rw [he] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by norm_num [tailCost,thirdError]) (abs_nonneg _)))
  have hp := add_le_add (sum_le_sum (s:=univ) (fun i _ => ordinary i))
    (sum_le_sum (s:=univ) (fun j _ => D.owner_initial hh hc j (ha j) (w j) (r j) (t j) (hw j)))
  simp only [sum_add_distrib,sum_neg_distrib,← mul_sum] at hp
  unfold thirdCost third
  simp only [sum_add_distrib]
  linarith only [hp]

theorem third_final (hb : ∀ i, D.Below D.n (D.raw i)) (hu : D.UnmarkedSupport u) :
    -(D.evaluation u r t w (selectionPrice (D.L x s D.n) x)) ≤ D.thirdCost D.n x s H u r t w := by
  have ordinary (i : I) :
      -(u i*selectionPrice (D.L x s D.n) x (D.raw i)) ≤ D.itemCost D.n x (D.raw i) (u i) := by
    have he := D.item_final x s (hb i) (u i)
    by_cases hz : u i = 0
    · rw [hz] at he ⊢
      linarith only [he]
    obtain ⟨k,hk,ht,ho⟩ := hu i hz
    have hn : D.raw i ∉ D.L x s D.n := D.unmarked x s ht ho
    rw [rowLoss,ind,ite_eq_right hn,mul_zero,mul_zero,mul_zero,add_zero] at he
    exact he.symm.le
  unfold thirdCost evaluation
  rw [neg_add,← sum_neg_distrib,← sum_neg_distrib]
  exact add_le_add (sum_le_sum fun i _ => ordinary i)
    (sum_le_sum fun j _ => D.owner_final x s j (H j) (w j) (r j) (t j))

theorem third_conclude (hh : D.Distinct) (hc : D.Coordinates)
    (ha : ∀ j, D.advised j (H j)) (hb : ∀ i, D.Below D.n (D.raw i))
    (hu : D.UnmarkedSupport u) (hw : ∀ j, 0 ≤ w j)
    (h : D.thirdCost D.n x s H u r t w ≤ D.thirdCost 0 0 (fun _ => false) H u r t w) :
    D.third u r t w ≤ D.evaluation u r t w (selectionPrice (D.L x s D.n) x) +
      1/1000000000*((∑ i, |u i|) + ∑ j, (|w j|+|r j|+|t j|)) := by
  have e := (D.third_final x s H u r t w hb hu).trans
    (h.trans (D.third_initial H u r t w hh hc ha hb hu hw))
  unfold thirdError at e
  linarith only [e]
end Reservations.Selection.System
#print axioms Reservations.Selection.System.third_conclude
