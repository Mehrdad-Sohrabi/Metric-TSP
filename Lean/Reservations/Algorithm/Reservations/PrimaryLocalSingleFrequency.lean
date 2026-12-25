import Reservations.PrimaryLocalSingleEvent
/-!
# Transport of the one-pair upper grid to the realized measure

The mark of the owner and the upper pivot take the residual value.
All four orientations are independent.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.OneHigh
open Finset Parity Classical LocalBits UpperPanel
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family} {R : Type}
    (B : RowPair D (row q)) (reg : D.Regular) (hh : D.Distinct)
    (lt : D.ht B.u < D.ht q.i) (once : ¬twice D (row q)) (hz : Z j = .single q)

def foldRows (b : (R → F) → F) (g : (R → F) → Signs → ℝ)
    (x : Option (Option R) → F) (s : Signs) :=
  let w := fun i => x (some (some i))
  if x none = b w then if x (some none) = b w then g w s else 0 else 0

theorem tally_foldRows [Fintype R] (b : (R → F) → F) (g : (R → F) → Signs → ℝ) :
    tally (foldRows b g) = tally g := by
  unfold tally
  trans ∑ z : (R → F) × F × F, ∑ s, foldRows b g (UpperPanel.split.symm z) s
  · symm
    convert (UpperPanel.split (R:=R)).symm.sum_comp (fun x => ∑ s,foldRows b g x s)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  change (∑ u : F, ∑ v : F, ∑ s : Signs,
    if u = b w then if v = b w then g w s else 0 else 0) = _
  simp only [← ite_sum_zero, sum_ite_eq',mem_univ,ite_true]
  congr 1; ext i; simp

include lt in
theorem below_rows : ∀ i, D.Below (D.ht q.i) (rows B i) :=
  D.pair_lower B.a B.b lt (B.lt.trans lt)

theorem independent (hh : D.Distinct) : D.Fresh (rows B) :=
  D.pair_fresh hh (D.ht_ne B.lt) _ _

theorem norm_count {R : Type} [Fintype R] [DecidableEq R]
    (g : (R → F) → Signs → ℕ) (k : ℕ)
    (n : 16384 * 2 / (2:ℝ)^(Fintype.card R+6) = k) :
    16384 * 2 * (tally (fun w s => (g w s:ℝ)) / (2:ℝ)^(Fintype.card R+6)) =
      ((k * ∑ w, ∑ s, g w s : ℕ) : ℝ) := by
  simp only [tally,Nat.cast_mul,Nat.cast_sum]
  rw [←mul_div_assoc,mul_div_right_comm,n]
  apply congrArg (fun v : ℝ => (k:ℝ) * v)
  refine sum_congr (by ext i; simp) fun w _ => ?_
  exact sum_congr (by ext i; simp) (fun _ _ => rfl)

include reg hh lt once hz
theorem count_bound [Fintype R] [DecidableEq R] {r : R → A}
    (fr : D.Fresh r) (lo : ∀ i, D.Below (D.ht q.i) (r i))
    (z : (R → F) → Bits) (d : (R → F) → F)
    (he : ∀ x, z (observe r x) = observe (rows B) x)
    (hd : ∀ x, d (observe r x) = x (D.mark q.i))
    (k : ℕ) (n : 16384 * 2 / (2:ℝ)^(Fintype.card R+6) = k) :
    remainingCount Z q ≤ ((k * ∑ w, ∑ s, hit (z w) (d w) s : ℕ) : ℝ) := by
  let u := fun w => value (z w)
  let g := fun w s => (hit (z w) (d w) s : ℝ)
  have f := D.adjoin_fresh fr (D.top q.i q.b) (D.bound _) lo
  have f' := D.adjoin_fresh f (D.top q.k q.c) (D.bound _) (by
    rintro (_|i)
    · exact value_below_of_lt _ q.earlier
    exact fun l hl => lo i l (q.earlier.le.trans hl))
  have h := D.oriented_table reg.complete f' (ids B) (signs_inj B lt)
    (tags B) (foldRows u g)
  rw [tally_foldRows] at h
  simp only [Fintype.card_option,Fintype.card_fin,add_assoc] at h
  refine remaining_pre.trans ?_
  rw [←norm_count (fun w s => hit (z w) (d w) s) k n]
  erw [← h,preCount,chargeMean,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change miss (D.mark j) x * ind (preliminary Z q x s) ≤
    if x (D.value q.k q.c) = u (observe r x) then
      if x (D.value q.i q.b) = u (observe r x) then g (observe r x) (read B s) else 0 else 0
  have nn : 0 ≤ g (observe r x) (read B s) := by unfold g; positivity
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
  have xu : x (row q) = u (observe r x) := by unfold u;rw [he]; exact row_read B x
  rw [ite_eq_left (xp.trans xu),ite_eq_left (xa.trans xu)]
  unfold g
  rw [hd,he,realized B hh once hz ev xp xa]
  simp [miss,ind,ev,hact]

#print axioms count_bound
end Reservations.Selection.System.Transfer.OneHigh
