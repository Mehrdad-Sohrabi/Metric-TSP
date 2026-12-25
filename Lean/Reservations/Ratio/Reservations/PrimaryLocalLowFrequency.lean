import Reservations.PrimaryLocalLowEvent
/-!
# Probability normalization of the low panel

Both owner pivots are fixed on the preliminary event. Their values
are X and X+C. Five distinct slot owners supply the orientations.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel
open Finset Parity Classical LocalBits UpperPanel
set_option maxHeartbeats 3100000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family} {R : Type}
    (P : ResidualPair D (row q)) (reg : D.Regular) (hh : D.Distinct)
    (lt : D.ht q.i < D.ht P.k) (no : ¬ paired q) (hz : Z j = .single q)

def expanded (a u : (R → F) → F) (g : (R → F) → Coins → ℝ)
    (x : Option (Option R) → F) (s : Coins) :=
  let w := fun i => x (some (some i))
  if x none = a w then if x (some none) = u w then g w s else 0 else 0

theorem expanded_eq [Fintype R] (a u : (R → F) → F) (g : (R → F) → Coins → ℝ) :
    tally (expanded a u g) = tally g := by
  unfold tally
  trans ∑ z : (R → F) × F × F, ∑ s, expanded a u g (UpperPanel.split.symm z) s
  · symm
    convert (UpperPanel.split (R:=R)).symm.sum_comp (fun x => ∑ s,expanded a u g x s)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  change (∑ p : F, ∑ v : F, ∑ s : Coins,
    if p = a w then if v = u w then g w s else 0 else 0) = _
  simp only [← ite_sum_zero, sum_ite_eq',mem_univ,ite_true]
  congr 1; ext i; simp

include hh lt no in
theorem sign_independent : Function.Injective (indices P) := by
  have h : D.ht P.k < D.ht q.k := (fstLow P lt no).ki
  have h' := P.tk
  have h'' := P.zk
  have diff : D.ht P.t ≠ D.ht P.z := fun he => P.distinct hh (D.inj he)
  have a : D.ht P.t ≠ D.ht q.i := fun he => (fstLow P lt no).distinct hh (D.inj he)
  have b : D.ht P.z ≠ D.ht q.i := fun he => (sndLow P lt no).distinct hh (D.inj he)
  intro i j he
  have e := congrArg D.ht he
  fin_cases i <;> fin_cases j <;> simp [indices] at e ⊢ <;> omega

def total [Fintype R] (z : (R → F) → Base) (a d : (R → F) → F) : ℝ :=
  16384 * 2 * (tally (fun w s => (hit (z w) (a w) (d w) s : ℝ)) /
    ((2:ℝ)^(Fintype.card R + 7)))

include reg hh lt no hz
theorem frequency [Fintype R] {r : R → A}
    (fr : D.Fresh r) (lo : ∀ i, D.Below (D.ht P.k) (r i))
    (z : (R → F) → Base) (a d : (R → F) → F)
    (he : ∀ x, z (observe r x) = observe (base P) x)
    (ha : ∀ x, a (observe r x) = x (D.value q.i q.b))
    (hd : ∀ x, d (observe r x) = x (D.mark q.i)) :
    remainingCount Z q ≤ total z a d := by
  let u := fun w => a w + z w 0
  let g := fun w s => (hit (z w) (a w) (d w) s : ℝ)
  have up := (fstLow P lt no).ki
  have f := D.adjoin_fresh fr (D.top P.k P.d) (D.bound _) lo
  have f' := D.adjoin_fresh f (D.top q.k q.c) (D.bound _) (by
    rintro (_|i)
    · exact value_below_of_lt _ up
    exact fun l hl => lo i l (up.le.trans hl))
  have h := D.oriented_table reg.complete f' (indices P) (sign_independent P hh lt no)
    (flags P) (expanded a u g)
  rw [expanded_eq] at h
  simp only [Fintype.card_option,Fintype.card_fin,add_assoc] at h
  refine remaining_pre.trans ?_
  change preCount _ _ ≤ 16384 * 2 * (tally g / ((2:ℝ)^(Fintype.card R + 7)))
  erw [← h,preCount,chargeMean,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change miss (D.mark j) x * ind (preliminary Z q x s) ≤
    if x (D.value q.k q.c) = a (observe r x) then
      if x (D.value P.k P.d) = u (observe r x) then g (observe r x) (coins P s) else 0 else 0
  have nn : 0 ≤ g (observe r x) (coins P s) := by unfold g; positivity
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
  have xu : x (D.value P.k P.d) = u (observe r x) := by
    unfold u
    rw [ha,he,xa,(congrArg x P.left).trans (map_add _ _ _)]
    change _ = _ + _ + x (D.value P.t P.e)
    rw [add_assoc,double_zero,add_zero]
  rw [ite_eq_left (xp.trans (xa.symm.trans (ha x).symm)),ite_eq_left xu]
  unfold g
  rw [ha,hd,he,hit_one P hh lt no hz ev xp xa]
  simp [miss,ind,ev,hact]

#print axioms frequency
end Reservations.Selection.System.Transfer.LowerPanel
