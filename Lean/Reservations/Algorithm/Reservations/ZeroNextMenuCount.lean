import Reservations.ZeroNextMenuEvent
/-!
# §13. Counting the selected strict and triple events on the local basis
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
set_option maxHeartbeats 4300000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {q : D.SinglePair j} {B : RowPair D (row q)}
    (reg : D.Regular) (hh : D.Distinct)

variable {R : Type} (B : RowPair D (row q))
    (lt : D.ht q.i < D.ht B.u) (no : ¬paired q)
    (once : ¬twice D (row q)) (hz : Z j = .single q)
include reg hh lt no once hz
theorem counted {block : Bool} (un : block = true → ¬D.Represented (D.mark q.k)) [Fintype R] [DecidableEq R] {r : R → A}
    (fr : D.Fresh r) (lo : ∀ i, D.Below (D.ht B.u) (r i))
    (z : (R → F) → Bits) (d : (R → F) → F)
    (he : ∀ x, z (observe r x) = observe (OneLow.basis B) x)
    (hd : ∀ x, d (observe r x) = x (D.mark B.u))
    (k : ℕ) (n : 16384 * 2 / (2:ℝ)^(Fintype.card R+6) = k) :
    remainingCount Z q ≤ ((k * ∑ w, ∑ s, countEvent (decide (owned q)) block (z w) (d w) s : ℕ) : ℝ) := by
  let v := fun w => (z w) 0
  let u := fun w => (z w) 0 + (z w) 2
  let g := fun w s => (countEvent (decide (owned q)) block (z w) (d w) s : ℝ)
  have up : D.ht B.u < D.ht q.k := (OneLow.panel B lt no).ki
  have f := D.adjoin_fresh fr (D.top B.u B.a) (D.bound _) lo
  have f' := D.adjoin_fresh f (D.top q.k q.c) (D.bound _) (by
    rintro (_|i)
    · exact value_below_of_lt _ up
    exact fun l hl => lo i l (up.le.trans hl))
  have h := D.oriented_table reg.complete f' (ids B) (orient_indep B hh lt no)
    (tags B) (activate v u g)
  rw [activate_eq] at h
  simp only [Fintype.card_option,Fintype.card_fin,add_assoc] at h
  refine remaining_pre.trans ?_
  rw [←norm_count (fun w s => countEvent (decide (owned q)) block (z w) (d w) s) k n]
  erw [← h,preCount,chargeMean,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change miss (D.mark j) x * ind (preliminary Z q x s) ≤
    if x (D.value q.k q.c) = v (observe r x) then
      if x (D.value B.u B.a) = u (observe r x) then g (observe r x) (OneHigh.read B s) else 0 else 0
  have nn : 0 ≤ g (observe r x) (OneHigh.read B s) := by unfold g; positivity
  by_cases hact : x (D.mark j) = 0
  swap
  · simp only [miss,ind,ite_eq_right hact,zero_mul]
    split_ifs <;> first | exact nn | exact le_rfl
  by_cases ev : preliminary Z q x s
  swap
  · rw [ind,ite_eq_right ev,mul_zero]
    split_ifs <;> first | exact nn | exact le_rfl
  have xa : x (D.value q.i q.b) = x (row q) := by
    rw [row,map_add,active_test Z q ev,zero_add]
  have xp : x (D.value q.k q.c) = x (row q) := by
    have eq := hact
    rw [q.pair,map_add] at eq
    rw [←xa,←cancel_left eq.symm,zero_add]

  have hv : v (observe r x) = x (D.value q.i q.b) := by unfold v;rw [he]; rfl
  have xu : x (D.value B.u B.a) = u (observe r x) := by
    change x (D.value B.u B.a) = v (observe r x) + z (observe r x) 2
    rw [hv,he,xa,(congrArg x B.eq).trans (map_add _ _ _)]
    change _ = _ + _ + x (D.value B.t B.b)
    rw [add_assoc,double_zero,add_zero]
  rw [ite_eq_left (xp.trans (xa.symm.trans hv.symm)),ite_eq_left xu]

  have on : countEvent (decide (owned q)) block (z (observe r x)) (d (observe r x))
      (OneHigh.read B s) = 1 := by
    rw [hd,he]
    exact LowerOne.realized hh B lt no once hz un ev xp xa
  unfold g
  rw [on]
  simp [miss,ind,ev,hact]

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne

#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.counted
