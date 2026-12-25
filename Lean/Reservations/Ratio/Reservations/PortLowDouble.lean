import Reservations.PortLowCharge
/-! # §13. The positive orientation at a paired double owner
The extra event forces an active upper member of the residual pair,
opposite signs at the owner and the mate, and a positive singleton.
It therefore fits the double-owner grid even with the omission tests.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.PartnerCharge.Doubled
open Finset Parity Classical LocalBits UpperPanel LowerPanel LowerPanel.Mate
open Isolated (counted)
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}
    (P : ResidualPair D (row q)) (reg : D.Regular) (hh : D.Distinct) (lt : D.ht q.i < D.ht P.k)
    (same : q.i = P.t) (bit : q.b = !P.e) (hz : Z j = .single q)


private theorem pattern (a c f k : F) (g : Bool) (e : c + f = 0) :
    pass a 0 c 0 f k false true true false g = true := by
  simp [pass, UpperPanel.accepted,e]

include hh lt same bit hz in
theorem on_union {x : Mask A} {s : J → Bool} (h : unionAt Z q x s)
    (hp : x (D.value q.k q.c) = x (row q)) (ha : x (D.value q.i q.b) = x (row q)) :
    hit (observe (base P) x) (x (D.value q.i q.b)) (x (D.mark q.i)) (coins P s) = 1 := by
  rcases h with ev|h
  · exact hit_one P hh lt same bit hz ev hp ha
  have eq : D.mark q.k + D.mark q.i = D.value P.k P.d := by
    have h₀ : row q + D.value P.t P.e = D.value P.k P.d := cancel_right P.left
    refine Eq.trans ?_ h₀
    change _ = D.mark q.k + D.value q.i q.b + D.value P.t P.e
    rw [same,bit,add_assoc,add_comm (D.value P.t (!P.e)),D.partner]
  obtain ⟨m,sg⟩ := extra_at hh eq h
  rw [P.owner,map_add] at m
  have no : s q.k ≠ q.c := by rw [h.2.2.2.2.1];cases q.c <;> decide
  have yes := h.2.2.2.1
  have off : s P.t ≠ P.e := by rw [same,bit] at yes;rw [yes];cases P.e <;> decide
  have t := h.2.2.1
  rw [same] at t
  unfold hit
  apply ite_eq_left
  change pass _ _ (x (D.value P.t P.e)) (x (D.mark P.t)) (x (D.value P.z P.f)) _
    (decide (s q.k = q.c)) (decide (s q.i = q.b)) (decide (s P.k = P.d))
    (decide (s P.t = P.e)) _ = true
  simp only [h.2.2.1,t,no,yes,sg,off,decide_false,decide_true]
  exact pattern _ _ _ _ _ m

private theorem cast_tally {R : Type} [Fintype R] [DecidableEq R] (g : (R → F) → Coins → ℕ) :
    tally (fun w s => (g w s:ℝ)) = ((∑ w, ∑ s, g w s : ℕ):ℝ) := by
  simp only [tally,Nat.cast_sum]
  refine sum_congr (by ext i; simp) fun w _ => ?_
  exact sum_congr (by ext i; simp) (fun _ _ => rfl)

private theorem exact_units (v : ℕ) (check : 16*v = 1728) :
    16384 * 2 * ((v:ℝ) / ((2:ℝ)^(Fintype.card (Option (Option (Fin 4))) +
      Fintype.card (Fin 5)))) ≤ 1728 := by
  have h : v = 108 := by omega
  rw [h]
  norm_num

include reg hh lt same bit hz in
theorem bound : counted D j (unionAt Z q) ≤ 1728 := by
  let g := fun w s => (hitAt w s:ℝ)
  let r := base P
  let u := fun w : Base => LowerPanel.Mate.slot w + w 0
  have eq := cancel_right (show row q = D.mark q.k + D.value q.i q.b from rfl)
  have up := D.lower_top (top_add_below P.top (below_of_top_lt (D.top _ _) lt))
    (show D.Below (D.ht q.k) (row q + D.value q.i q.b) by rw [eq]; exact D.mark_lower _)
  have f := D.adjoin_fresh (fresh_base P hh) (D.top P.k P.d) (D.bound _) (below_base P)
  have f' := D.adjoin_fresh f (D.top q.k q.c) (D.bound _) (by
    rintro (_|i)
    · exact value_below_of_lt _ up
    exact fun l hl => below_base P i l (up.le.trans hl))
  have h := D.oriented_table reg.complete f' (ids P) (sign_ok P hh lt)
    (flags P) (expanded LowerPanel.Mate.slot u g)
  rw [expanded_eq] at h
  rw [counted,chargeMean,←mul_assoc]
  trans 16384 * 2 * (tally g / ((2:ℝ)^(Fintype.card (Option (Option (Fin 4))) + Fintype.card (Fin 5))))
  swap
  · unfold g
    rw [cast_tally hitAt]
    exact exact_units _ LowerPanel.Mate.count
  rw [←h]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change miss (D.mark j) x * ind (unionAt Z q x s) ≤
    if x (D.value q.k q.c) = LowerPanel.Mate.slot (observe r x) then
      if x (D.value P.k P.d) = u (observe r x) then g (observe r x) (signs P s) else 0 else 0
  have nn : 0 ≤ g (observe r x) (signs P s) := by unfold g; positivity
  by_cases hact : x (D.mark j) = 0
  swap
  · simp only [miss,ind,ite_eq_right hact,zero_mul]
    split_ifs <;> first | exact nn | exact le_rfl
  by_cases ev : unionAt Z q x s
  swap
  · rw [ind,ite_eq_right ev,mul_zero]
    split_ifs <;> first | exact nn | exact le_rfl
  have xa : x (D.value q.i q.b) = x (row q) := by
    rw [row,map_add,active ev,zero_add]
  have xp : x (D.value q.k q.c) = x (row q) := by
    have eq' := hact
    rw [q.pair,map_add] at eq'
    rw [←xa,←cancel_left eq'.symm,zero_add]
  have ha : LowerPanel.Mate.slot (observe r x) = x (D.value q.i q.b) := by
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
  rw [ha,hd,orient_signs P same bit, on_union P hh lt same bit hz ev xp xa]
  simp [miss,ind,ev,hact]

include reg hh hz in
theorem double_bound (tw : twice D (row q)) (low : D.ht q.i < D.height (D.mark q.k))
    (mate : paired q) : counted D j (unionAt Z q) ≤ 1728 := by
  obtain ⟨S⟩ := tw.pair
  have top : D.Top (D.height (D.mark q.k)) (row q) :=
    top_add_below (D.height_top reg (hh.nz q.k)) (below_of_top_lt (D.top _ _) low)
  have lt : D.ht q.i < D.ht S.k := low.trans_eq (D.unique_top top S.top)
  obtain ⟨Q,l,a,b⟩ := choose_side S hh lt mate
  exact PartnerCharge.Doubled.bound Q reg hh l a b hz


end Reservations.Selection.System.Transfer.PartnerCharge.Doubled
#print axioms Reservations.Selection.System.Transfer.PartnerCharge.Doubled.double_bound
