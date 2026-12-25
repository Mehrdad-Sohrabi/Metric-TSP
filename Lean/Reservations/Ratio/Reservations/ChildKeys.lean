import Reservations.ChildPanels

/-!
# Keys 33 and 55: a type-three child of a type-one parent

This is the step "A type 1 parent and its child" of the manuscript
(lines 7502–7548) in the form of `Notes/Payments.md`, step 1. A double owner
`j` whose parent `P.i` is of type one has two lower slots. Their sources
`L₀, L₁` are nonnegative draws that do not depend on the parent designation.
The parent designation selects one of them (`lowerSel`); flipping the
designation exchanges them.

* On the exceptional B panel (parent key 33) the child pays
  `max(rebateB − lower, 0)`.
* On the exceptional C panel (parent key 55) it saves
  `1 − rebateC + min(rebateC, lower)`.

Both are zero outside their panels. If the two sources together dominate the
parent rebates on these panels (`LowerSources.sumB`, `sumC`), these choices give
a `ChildSources` (`LowerSources.childSources`) whose cap is the parent's B
reserve. Its payment covers the two exceptional child inequalities of
`Support` (`child` and `rebate`) as soon as five sixths of the selected source
is at most the surplus of the paired lower slot (`key33_bound`,
`key55_bound`).

What remains for this step is therefore exactly:
* the lower sources;
* their sum bounds on the two panels;
* the bound `5/6·L ≤ surplus` at the lower slot.

These are the source estimates of lines 7549ff. and the recovery of the surplus at
the lower slots, lines 7460ff.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
  {j : J} (P : D.Doubled j) (q : D.SinglePair P.i)

/-- The lower source selected by the designation of `i`. -/
def lowerSel (i : J) (L₀ L₁ : Draw J A) : Draw J A :=
  fun x s => if s i then L₁ x s else L₀ x s

omit [Fintype J] in
theorem lowerSel_flip {i : J} {L₀ L₁ : Draw J A} (h₀ : CoinFree i L₀) (h₁ : CoinFree i L₁)
    (x : Mask A) (s : J → Bool) :
    lowerSel i L₀ L₁ x (flip i s) = (if s i then L₀ x s else L₁ x s) := by
  unfold lowerSel
  have hf : flip i s i = !s i := by simp [flip]
  rw [hf, h₀ x s, h₁ x s]
  cases s i <;> rfl

/-- Two lower sources for a double owner with a type-one parent: nonnegative,
independent of the parent designation, and together dominating the parent
rebates on the two exceptional panels. -/
structure LowerSources (t : SingleSources (Profile.single q)) where
  L₀ : Draw J A
  L₁ : Draw J A
  nn₀ : ∀ x s, 0 ≤ L₀ x s
  nn₁ : ∀ x s, 0 ≤ L₁ x s
  free₀ : CoinFree P.i L₀
  free₁ : CoinFree P.i L₁
  sumB : ∀ x s, Bkey ((Profile.double P).item x s).key →
    t.rebateB false false x s ≤ L₀ x s + L₁ x s
  sumC : ∀ x s, Ckey ((Profile.double P).item x s).key →
    t.rebateC false true x s ≤ L₀ x s + L₁ x s

namespace LowerSources
variable {P q} {t : SingleSources (Profile.single q)} (a : LowerSources P q t)

/-- The selected lower source. -/
def sel : Draw J A := lowerSel P.i a.L₀ a.L₁

theorem sel_nn (x : Mask A) (s : J → Bool) : 0 ≤ a.sel x s := by
  unfold sel lowerSel
  split
  · exact a.nn₁ x s
  · exact a.nn₀ x s

/-- The child's cost on the exceptional B panel. -/
def cost : Draw J A := fun x s =>
  (Profile.double P).jointB x s * max (t.rebateB false false x s - a.sel x s) 0

/-- The child's saving on the exceptional C panel. -/
def saving : Draw J A := fun x s =>
  (Profile.double P).jointC x s *
    (1 - t.rebateC false true x s + min (t.rebateC false true x s) (a.sel x s))

theorem rebateB_unit (x : Mask A) (s : J → Bool) :
    0 ≤ t.rebateB false false x s ∧ t.rebateB false false x s ≤ 1 := by
  have h := t.rebateB_limits false false x s
  have r := t.rangeB x s
  exact ⟨h.1, h.2.trans (r.2.trans (ind_le_one _))⟩

theorem rebateC_unit (x : Mask A) (s : J → Bool) :
    0 ≤ t.rebateC false true x s ∧ t.rebateC false true x s ≤ 1 := by
  have h := t.rebateC_limits false true x s
  have r := t.rangeC x s
  exact ⟨h.1, h.2.trans (r.2.trans (ind_le_one _))⟩

omit [Fintype J] in
theorem keys_exclusive {k : ℕ} (hb : Bkey k) (hc : Ckey k) : False := by
  unfold Bkey at hb
  unfold Ckey at hc
  omega

theorem cost_range (x : Mask A) (s : J → Bool) :
    0 ≤ a.cost x s ∧ a.cost x s ≤ (Profile.double P).jointB x s := by
  have hj := (Profile.double P).jointB_ind x s
  have hr := rebateB_unit (t := t) x s
  have hs := a.sel_nn x s
  have hm : max (t.rebateB false false x s - a.sel x s) 0 ≤ 1 := max_le (by linarith) zero_le_one
  have hm0 : 0 ≤ max (t.rebateB false false x s - a.sel x s) 0 := le_max_right _ _
  unfold cost
  rw [hj]
  exact ⟨mul_nonneg (ind_nonneg _) hm0, mul_le_of_le_one_right (ind_nonneg _) hm⟩

theorem saving_range (x : Mask A) (s : J → Bool) :
    0 ≤ a.saving x s ∧ a.saving x s ≤ (Profile.double P).jointC x s := by
  have hj := (Profile.double P).jointC_ind x s
  have hr := rebateC_unit (t := t) x s
  have hs := a.sel_nn x s
  have h1 : min (t.rebateC false true x s) (a.sel x s) ≤ t.rebateC false true x s :=
    min_le_left _ _
  have h2 : 0 ≤ min (t.rebateC false true x s) (a.sel x s) := le_min hr.1 hs
  unfold saving
  rw [hj]
  constructor
  · exact mul_nonneg (ind_nonneg _) (by linarith)
  · exact mul_le_of_le_one_right (ind_nonneg _) (by linarith)

/-- On a B panel of the child, the parent's B reserve equals its rebate. -/
theorem reserve_on_B {x : Mask A} {s : J → Bool}
    (h : Bkey ((Profile.double P).item x s).key) :
    t.B_reserve x s = t.rebateB false false x s := by
  have hm := P.B_active x s h
  obtain ⟨hk, hl⟩ := P.B_lower x s h
  have tk := ((digit_three _ _ _).mp hk).1
  have tl := ((digit_three _ _ _).mp hl).1
  obtain ⟨hmi, hv⟩ := P.parent_state x hm tk tl
  unfold SingleSources.B_reserve
  rw [show ind (x (D.mark P.i) = 0 ∧ x (D.value P.i false) = 1) = 1 from by
    simp [ind, hmi, hv false], one_mul]

theorem rebateB_flip (freeB : CoinFree P.i t.excessB) (x : Mask A) (s : J → Bool) :
    t.rebateB false false x (flip P.i s) = t.rebateB false false x s := by
  simp only [SingleSources.rebateB, takeFee, freeB x s]

theorem rebateC_flip (freeC : CoinFree P.i t.excessC) (x : Mask A) (s : J → Bool) :
    t.rebateC false true x (flip P.i s) = t.rebateC false true x s := by
  simp only [SingleSources.rebateC, takeFee, freeC x s]

theorem paired_cost (hh : D.Distinct) (freeB : CoinFree P.i t.excessB)
    (x : Mask A) (s : J → Bool) :
    a.cost x s + a.cost x (flip P.i s) ≤ t.B_reserve x s := by
  have hflip := P.B_flip x s q hh
  have hjB := (Profile.double P).jointB_ind x s
  have hjB' := (Profile.double P).jointB_ind x (flip P.i s)
  unfold cost
  rw [rebateB_flip freeB x s]
  have hsel : a.sel x (flip P.i s) = (if s P.i then a.L₀ x s else a.L₁ x s) :=
    lowerSel_flip a.free₀ a.free₁ x s
  by_cases hb : Bkey ((Profile.double P).item x s).key
  · have hb' : Bkey ((Profile.double P).item x (flip P.i s)).key := hflip.mpr hb
    rw [hjB, hjB', reserve_on_B (t := t) hb]
    simp only [ind, hb, hb', ite_true, one_mul]
    have hsum := a.sumB x s hb
    have hr := rebateB_unit (t := t) x s
    have n0 := a.nn₀ x s
    have n1 := a.nn₁ x s
    rw [hsel]
    unfold sel lowerSel
    cases s P.i
    · simp only [Bool.false_eq_true, ite_false]
      rcases le_total (t.rebateB false false x s - a.L₀ x s) 0 with h1|h1 <;>
      rcases le_total (t.rebateB false false x s - a.L₁ x s) 0 with h2|h2 <;>
      simp only [max_eq_right h1, max_eq_left h1, max_eq_right h2, max_eq_left h2] <;>
      linarith
    · simp only [ite_true]
      rcases le_total (t.rebateB false false x s - a.L₀ x s) 0 with h1|h1 <;>
      rcases le_total (t.rebateB false false x s - a.L₁ x s) 0 with h2|h2 <;>
      simp only [max_eq_right h1, max_eq_left h1, max_eq_right h2, max_eq_left h2] <;>
      linarith
  · have hb' : ¬ Bkey ((Profile.double P).item x (flip P.i s)).key := fun h => hb (hflip.mp h)
    rw [hjB, hjB']
    simp only [ind, hb, hb', ite_false, zero_mul, add_zero]
    exact SingleSources.B_reserve_nn t x s

theorem paired_saving (hh : D.Distinct) (freeC : CoinFree P.i t.excessC)
    (x : Mask A) (s : J → Bool) :
    (Profile.double P).jointC x s ≤ a.saving x s + a.saving x (flip P.i s) := by
  have hflip := P.C_flip x s q hh
  have hjC := (Profile.double P).jointC_ind x s
  have hjC' := (Profile.double P).jointC_ind x (flip P.i s)
  unfold saving
  rw [rebateC_flip freeC x s]
  have hsel : a.sel x (flip P.i s) = (if s P.i then a.L₀ x s else a.L₁ x s) :=
    lowerSel_flip a.free₀ a.free₁ x s
  by_cases hc : Ckey ((Profile.double P).item x s).key
  · have hc' : Ckey ((Profile.double P).item x (flip P.i s)).key := hflip.mpr hc
    rw [hjC, hjC']
    simp only [ind, hc, hc', ite_true, one_mul]
    have hsum := a.sumC x s hc
    have hr := rebateC_unit (t := t) x s
    have n0 := a.nn₀ x s
    have n1 := a.nn₁ x s
    rw [hsel]
    unfold sel lowerSel
    cases s P.i
    · simp only [Bool.false_eq_true, ite_false]
      rcases le_total (t.rebateC false true x s) (a.L₀ x s) with h1|h1 <;>
      rcases le_total (t.rebateC false true x s) (a.L₁ x s) with h2|h2 <;>
      simp only [min_eq_left h1, min_eq_right h1, min_eq_left h2, min_eq_right h2] <;>
      linarith
    · simp only [ite_true]
      rcases le_total (t.rebateC false true x s) (a.L₀ x s) with h1|h1 <;>
      rcases le_total (t.rebateC false true x s) (a.L₁ x s) with h2|h2 <;>
      simp only [min_eq_left h1, min_eq_right h1, min_eq_left h2, min_eq_right h2] <;>
      linarith
  · rw [hjC]
    simp only [ind, hc, ite_false]
    have h1 := (a.saving_range x s).1
    have h2 := (a.saving_range x (flip P.i s)).1
    unfold saving at h1 h2
    rw [rebateC_flip freeC x s] at h2
    linarith

/-- The child statement built from the lower sources. -/
def childSources (hh : D.Distinct) (layout : number (Profile.double P).code / 10 = 31)
    (gain : ((Profile.double P).rates.g : ℝ) ≤ D.gain j)
    (freeB : CoinFree P.i t.excessB) (freeC : CoinFree P.i t.excessC)
    (early : D.early j t.excessB) : ChildSources (Profile.double P) where
  layout := layout
  gain := gain
  parent := P.i
  earlier := P.top
  cost := a.cost
  saving := a.saving
  cap := t.B_reserve
  costRange := a.cost_range
  savingRange := a.saving_range
  pairedCost := a.paired_cost hh freeB
  pairedSaving := a.paired_saving hh freeC
  budget := fun b C => t.child_budget P.top early freeB b C

/-- The payment of a child statement is at least five sixths of its cost minus
its saving. -/
theorem child_payment (c : ChildSources (Profile.double P)) (x : Mask A) (s : J → Bool) :
    5/6*(c.cost x s - c.saving x s) ≤ (Settlement.child c).payment x s := by
  have hs := (c.savingRange x s).1
  have hc := (c.costRange x s).1
  by_cases hx1 : x (D.value j true) = 0 <;> by_cases hx0 : x (D.value j false) = 0 <;>
    cases h : s j <;>
    simp [Settlement.payment, Settlement.cost, Settlement.inc, ChildSources.shift, hx1, hx0, h] <;>
    linarith

/-- The exceptional B inequality of `Support.child`, given that five sixths of the
selected lower source is covered by the surplus `σ` of the paired lower slot. -/
theorem key33_bound (hh : D.Distinct) (layout : number (Profile.double P).code / 10 = 31)
    (gain : ((Profile.double P).rates.g : ℝ) ≤ D.gain j)
    (freeB : CoinFree P.i t.excessB) (freeC : CoinFree P.i t.excessC)
    (early : D.early j t.excessB) {x : Mask A} {s : J → Bool} {b : Bool} {σ : ℝ}
    (act : x (D.mark j) = 0) (key : ((Profile.single q).item x s).key = 33)
    (hσ : 5/6 * a.sel x s ≤ σ) :
    5/6 * t.rebateB b false x s ≤
      (Settlement.child (a.childSources hh layout gain freeB freeC early)).payment x s + σ := by
  have hpay := child_payment (a.childSources hh layout gain freeB freeC early) x s
  have hb : Bkey ((Profile.double P).item x s).key := (P.B_parent x s q hh).mpr ⟨act, key⟩
  have hnc : ¬ Ckey ((Profile.double P).item x s).key := fun hc => keys_exclusive hb hc
  have hsav : a.saving x s = 0 := by
    unfold saving
    rw [(Profile.double P).jointC_ind x s]
    simp [ind, hnc]
  have hcost : a.cost x s = max (t.rebateB false false x s - a.sel x s) 0 := by
    unfold cost
    rw [(Profile.double P).jointB_ind x s]
    simp [ind, hb]
  change 5/6*(a.cost x s - a.saving x s) ≤ _ at hpay
  rw [hsav, hcost] at hpay
  rw [t.B_same freeB b false x s]
  have hm := le_max_left (t.rebateB false false x s - a.sel x s) 0
  linarith

/-- The exceptional C inequality of `Support.rebate`, under the same bound. -/
theorem key55_bound (hh : D.Distinct) (layout : number (Profile.double P).code / 10 = 31)
    (gain : ((Profile.double P).rates.g : ℝ) ≤ D.gain j)
    (freeB : CoinFree P.i t.excessB) (freeC : CoinFree P.i t.excessC)
    (early : D.early j t.excessB) {x : Mask A} {s : J → Bool} {b : Bool} {σ : ℝ}
    (act : x (D.mark j) = 0) (key : ((Profile.single q).item x s).key = 55)
    (hσ : 5/6 * a.sel x s ≤ σ) :
    5/6 * (t.rebateC b true x s - 1) ≤
      (Settlement.child (a.childSources hh layout gain freeB freeC early)).payment x s + σ := by
  have hpay := child_payment (a.childSources hh layout gain freeB freeC early) x s
  have hc : Ckey ((Profile.double P).item x s).key := (P.C_parent x s q hh).mpr ⟨act, key⟩
  have hnb : ¬ Bkey ((Profile.double P).item x s).key := fun hb => keys_exclusive hb hc
  have hcost : a.cost x s = 0 := by
    unfold cost
    rw [(Profile.double P).jointB_ind x s]
    simp [ind, hnb]
  have hsav : a.saving x s = 1 - t.rebateC false true x s +
      min (t.rebateC false true x s) (a.sel x s) := by
    unfold saving
    rw [(Profile.double P).jointC_ind x s]
    simp [ind, hc]
  change 5/6*(a.cost x s - a.saving x s) ≤ _ at hpay
  rw [hsav, hcost] at hpay
  rw [t.C_same freeC b true x s]
  have hm := min_le_right (t.rebateC false true x s) (a.sel x s)
  linarith

end LowerSources
end Reservations.Selection.System
