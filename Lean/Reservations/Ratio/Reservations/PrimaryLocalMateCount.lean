import Reservations.PrimaryLocalPartners
/-!
# Exact tally at a paired lower owner
The spare orientation of the owner is ignored. The two partner
signs are opposite in every outcome.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel.Mate
open Finset Parity Classical LocalBits UpperPanel
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}
    (P : ResidualPair D (row q)) (reg : D.Regular) (hh : D.Distinct) (lt : D.ht q.i < D.ht P.k)
    (same : q.i = P.t) (bit : q.b = !P.e) (hz : Z j = .single q)

def orient (s : Coins) : Coins := ![s 0,!(s 3),s 2,s 3,s 4]
def slot (w : Base) := w 0 + w 1
def hitAt (w : Base) (s : Coins) := hit w (slot w) (w 1) (orient s)

theorem count : 16 * ∑ w : Base, ∑ s, hitAt w s = 1728 := by decide +kernel

private theorem cast_tally {R : Type} [Fintype R] [DecidableEq R] (g : (R → F) → Coins → ℕ) :
    tally (fun w s => (g w s:ℝ)) = ((∑ w, ∑ s, g w s : ℕ):ℝ) := by
  simp only [tally,Nat.cast_sum]
  refine sum_congr (by ext i; simp) fun w _ => ?_
  exact sum_congr (by ext i; simp) (fun _ _ => rfl)

def ids := ![q.k,j,P.k,P.t,P.z]
def signs (s : J → Bool) : Coins := fun i => decide (s (ids P i) = flags P i)

include same bit in
theorem orient_signs (s : J → Bool) : orient (signs P s) = coins P s := by
  funext i
  fin_cases i <;> try rfl
  change (!(decide (s P.t = P.e))) = decide (s q.i = q.b)
  rw [same,bit,flip_flag]

include hh lt in
theorem sign_ok : Function.Injective (ids P) := by
  have eq := cancel_right (show row q = D.mark q.k + D.value q.i q.b from rfl)
  have h := D.lower_top (top_add_below P.top (below_of_top_lt (D.top _ _) lt))
    (show D.Below (D.ht q.k) (row q + D.value q.i q.b) by rw [eq]; exact D.mark_lower _)
  have hi := q.below
  have h' := P.tk
  have h'' := P.zk
  have diff : D.ht P.t ≠ D.ht P.z := fun he => P.distinct hh (D.inj he)
  intro i j he
  have e := congrArg D.ht he
  fin_cases i <;> fin_cases j <;> simp [ids] at e ⊢ <;> omega

private theorem exact_units (v : ℕ) (check : 16*v = 1728) :
    16384 * 2 * ((v:ℝ) / ((2:ℝ)^(Fintype.card (Option (Option (Fin 4))) +
      Fintype.card (Fin 5)))) ≤ 1728 := by
  have h : v = 108 := by omega
  rw [h]
  norm_num

include reg hh lt same bit hz in
theorem bound : remainingCount Z q ≤ 1728 := by
  let g := fun w s => (hitAt w s:ℝ)
  let r := base P
  let u := fun w : Base => slot w + w 0
  have eq := cancel_right (show row q = D.mark q.k + D.value q.i q.b from rfl)
  have up := D.lower_top (top_add_below P.top (below_of_top_lt (D.top _ _) lt))
    (show D.Below (D.ht q.k) (row q + D.value q.i q.b) by rw [eq]; exact D.mark_lower _)
  have f := D.adjoin_fresh (fresh_base P hh) (D.top P.k P.d) (D.bound _) (below_base P)
  have f' := D.adjoin_fresh f (D.top q.k q.c) (D.bound _) (by
    rintro (_|i)
    · exact value_below_of_lt _ up
    exact fun l hl => below_base P i l (up.le.trans hl))
  have h := D.oriented_table reg.complete f' (ids P) (sign_ok P hh lt)
    (flags P) (expanded slot u g)
  rw [expanded_eq] at h
  refine remaining_pre.trans ?_
  rw [preCount,chargeMean,←mul_assoc]
  trans 16384 * 2 * (tally g / ((2:ℝ)^(Fintype.card (Option (Option (Fin 4))) + Fintype.card (Fin 5))))
  swap
  · unfold g
    rw [cast_tally hitAt]
    exact exact_units _ count
  rw [←h]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change miss (D.mark j) x * ind (preliminary Z q x s) ≤
    if x (D.value q.k q.c) = slot (observe r x) then
      if x (D.value P.k P.d) = u (observe r x) then g (observe r x) (signs P s) else 0 else 0
  have nn : 0 ≤ g (observe r x) (signs P s) := by unfold g; positivity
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
    have eq' := hact
    rw [q.pair,map_add] at eq'
    rw [←xa,←cancel_left eq'.symm,zero_add]
  have ha : slot (observe r x) = x (D.value q.i q.b) := by
    rw [same,bit,←D.mark_partner,map_add]
    rfl
  have hd : observe r x 1 = x (D.mark q.i) := by rw [same];rfl
  have xu : x (D.value P.k P.d) = u (observe r x) := by
    unfold u
    rw [ha,xa,(congrArg x P.left).trans (map_add _ _ _)]
    change _ = _ + _ + x (D.value P.t P.e)
    rw [add_assoc,double_zero,add_zero]
  rw [ite_eq_left (xp.trans (xa.symm.trans ha.symm)),ite_eq_left xu]
  unfold g hitAt
  rw [ha,hd,orient_signs P same bit, hit_one P hh lt same bit hz ev xp xa]
  simp [miss,ind,ev,hact]

include reg hh hz in
theorem low_mate (tw : twice D (row q)) (low : D.ht q.i < D.height (D.mark q.k))
    (mate : paired q) : remainingCount Z q ≤ 1728 := by
  obtain ⟨S⟩ := tw.pair
  have top : D.Top (D.height (D.mark q.k)) (row q) :=
    top_add_below (D.height_top reg (hh.nz q.k)) (below_of_top_lt (D.top _ _) low)
  have lt : D.ht q.i < D.ht S.k := low.trans_eq (D.unique_top top S.top)
  obtain ⟨Q,l,a,b⟩ := choose_side S hh lt mate
  exact bound Q reg hh l a b hz

#print axioms low_mate
end Reservations.Selection.System.Transfer.LowerPanel.Mate
