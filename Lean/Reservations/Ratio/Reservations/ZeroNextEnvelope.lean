import Reservations.ZeroNextCompanion
/-!
# §13. Aggregate prices with exceptional neighbors

Each represented edge is charged against a common discount, plus a
nonnegative payment at its owner. The discount is weighted by the
represented load. The owner payment may be counted at full weight.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}


variable {r : J × Bool}

theorem envelope (hh : D.Distinct) (T : ZeroData Z) (z : zeroOwner D j)
    {δ : ℝ} (a : J → ℝ) (disc : δ ≤ 0) (nn : ∀ k, 0 ≤ a k)
    (limit : ∀ k r, boundary D k j r → cost Z j k r ≤ T.scale j + δ + a k) :
    T.margin j ≤ δ * T.burden {j} + ∑ k, a k := by
  unfold margin burden
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases t : touched D {j} k
  swap
  · have off (r) : ¬ boundary D k j r := fun e => t (touched_at e)
    simp only [net,correction,t,off,↓reduceIte,sum_const_zero,mul_zero,zero_add]
    exact nn k
  rw [net_at hh T z t]
  obtain ⟨nz,w,hw,r,edge⟩ := t
  rw [mem_singleton.mp hw] at edge
  have e : boundary D k j r := ⟨nz,z,edge⟩
  rw [Fintype.sum_eq_single r (fun s ne => by
    simp only [correction,ite_eq_right (show ¬boundary D k j s from
      fun b => ne (edge_index hh b.2.2 edge))])]
  rw [correction,ite_eq_left e]
  have lo : 0 ≤ 1 - T.room k := by linarith only [T.small _ nz]
  have hi : 1 - T.room k ≤ 1 := sub_le_self _ (T.nn _)
  have bound : cost Z j k r - T.scale j ≤ δ + a k := by linarith only [limit k r e]
  refine max_le (bound.trans (add_le_add_left ?_ _))
    ((mul_le_mul_of_nonneg_right bound lo).trans ?_)
  · simpa only [mul_one] using mul_le_mul_of_nonpos_left hi disc
  rw [add_mul]
  exact add_le_add_right (mul_le_of_le_one_right (nn k) hi) _

theorem payment_one (P : J → Prop) {a : ℝ} (nn : 0 ≤ a)
    (unique : ∀ k w, P k → P w → k = w) :
    (∑ k, if P k then a else 0) ≤ a := by
  by_cases h : ∃ k, P k
  · obtain ⟨k,hk⟩ := h
    rw [Fintype.sum_eq_single k (fun l ne => ite_eq_right (show ¬ P l from
      fun hl => ne (unique l k hl hk))),ite_eq_left hk]
  push Not at h
  simpa only [ite_eq_right (h _),sum_const_zero] using nn

def expensive (Z : D.Family) (j M k : J) :=
  ¬twoSides D M k ∧ ∃ r, boundary D k j r ∧ 9/4 < cost Z j k r

def jointAt (D : System I J A) (j M k : J) := twoSides D M k ∧ adj D j k

def uniqueExpense (Z : D.Family) (j M : J) :=
  ∀ k w, expensive Z j M k → expensive Z j M w → k = w

theorem expense_at (hh : D.Distinct) {r : J × Bool}
    (loc : ∀ k t,boundary D k j t → ¬twoSides D M k → 9/4 < cost Z j k t → t = r) :
    uniqueExpense Z j M := by
  rintro k w ⟨one,t,a,x⟩ ⟨one',u,b,y⟩
  obtain rfl := loc k t a one x
  obtain rfl := loc w u b one' y
  exact hh.inj (a.2.2.2.trans b.2.2.2.symm)

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.envelope
