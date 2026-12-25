import Reservations.PaperSourceJoint

/-!
# A free lower donor below the residual pivot

When the lower mark ends earlier than the top witness of the
residual row, the positive residual bit is independent of all lower
tests through that mark top. A full regime suffices at a marked top.
At an unmarked top the entire interpolated singleton contribution
is readable there.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

theorem payment_earlier_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k))
    {m : ℕ} (tm : D.Top m (row q)) (Y : Draw J A)
    (hy : D.Readable m (fun x s => miss (D.mark q.i) x * Y x s))
    (pay : ∀ x s, ((Profile.single q).item x s).key = 33 →
      Y x s ≤ 1 ∧ Y x s ≤ w.src j q.i q.b x s)
    (b C : Bool) :
    1/16 * D.mean (fun x s => miss (D.mark q.i) x * Y x s) ≤
      D.stageMean j b C false
        (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have lo : D.Below (D.ht q.i) (row q) := D.translate _ top _
  have kt := D.lower_top tm lo
  let W : Draw J A := fun x s => miss (D.mark q.i) x * Y x s
  have bound (x : Mask A) (s : J → Bool) :
      (Profile.single q).event 33 x s * Y x s ≤
        panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    by_cases a : ((Profile.single q).item x s).key = 33
    · obtain ⟨cap,h⟩ := pay x s a
      apply mul_le_mul_of_nonneg_left _ (ind_nonneg _)
      exact le_min cap (le_add_of_nonneg_of_le (w.src_range _ _ _ _ _).1 h)
    simp [Profile.event,panelExcess,ind,a]
  have half : D.mean (fun x s => miss (row q) x * W x s) = D.mean W / 2 := by
    have e (s : J → Bool) : D.Earlier m (fun x => W x s) := fun n hn x => hy.1 n hn x s
    rw [D.mean_swap,D.mean_swap]
    have hs (s : J → Bool) := D.fair_draw tm (kt.trans (D.bound q.i)) (e s)
    simp only [hs,←sum_div]
    ring
  have split (x : Mask A) (s : J → Bool) :
      (1 - miss (row q) x) * (miss (D.mark q.i) x * Y x s) =
        W x s - miss (row q) x * W x s := by unfold W;ring
  refine le_trans ?_ (D.stage_mono j b C false bound)
  rw [stage_row_B reg hh q hpc lo Y (hy.mono kt.le),funext fun x => funext (split x),
    D.mean_sub,half]
  unfold W
  linarith

theorem free_marked_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (no : ¬D.Represented (D.mark q.i)) {m : ℕ} (tm : D.Top m (row q))
    {M : J} (ta : D.Top (D.ht M) (D.mark q.i)) (lt : D.ht M < m)
    (hβ : (w.numbers j).β ≤ 64) (b C : Bool) : bSide w q b C := by
  let u := D.mark q.i + D.value M true
  let v := D.mark M
  let Y : Draw J A := fun x _ => ind (x u = 0 ∧ x v = 0)
  have low (a : A) (ha : D.Below m a) :
      D.Readable m (fun x (_ : J → Bool) => miss a x) :=
    (Readable.mask ha).comp (fun y => ind (y = 0))
  have hu : D.Below m u := D.below_add (below_of_top_lt ta lt)
    (below_of_top_lt (D.top M true) lt)
  have hv : D.Below m v := fun n hn => D.mark_lower _ n (lt.le.trans hn)
  have hy : D.Readable m (fun x s => miss (D.mark q.i) x * Y x s) := by
    simp only [Y,ind_and]
    exact (low _ (below_of_top_lt ta lt)).comp₂
      ((low _ hu).comp₂ (low _ hv) (fun a c => a*c)) (fun a c => a*c)
  have h0 : number (Z q.i).code = 0 := no_code no
  have pay (x : Mask A) (s : J → Bool) (a : ((Profile.single q).item x s).key = 33) :
      Y x s ≤ 1 ∧ Y x s ≤ w.src j q.i q.b x s := by
    refine ⟨ind_le_one _,?_⟩
    by_cases e : x u = 0 ∧ x v = 0
    · obtain ⟨l,_,n⟩ := symbol_three.mp ((key33_iff q x s).mp a).1
      exact (ind_le_one _).trans (src_lower_one reg hh Z w hw hfr q true ta h0 l n e.1 e.2)
    exact (ind_zeroP e).le.trans (w.src_range _ _ _ _ _).1
  have mass : 1/8 ≤ D.mean (fun x s => miss (D.mark q.i) x * Y x s) := by
    unfold Y
    simp_rw [ind_and]
    rw [D.mean_ignore]
    have hn : D.Below D.n u := D.below_add (D.mark_below _) (D.value_below _ _)
    have ax : 1/4 ≤ D.E 0 (fun x => miss (D.mark q.i) x * miss u x) := by
      have hs := D.E_halving reg.complete ({()} : Finset Unit) (fun _ => D.mark q.i)
        (fun _ _ => D.mark_below q.i) u hn
      simp only [prod_singleton,D.miss_mean,D.fair_mark hh reg.complete] at hs
      simp_rw [mul_comm (miss u _) (miss (D.mark q.i) _)] at hs
      linarith only [hs]
    have hx := D.E_halving_two reg.complete (D.mark_below q.i) hn (D.mark_below M)
    change 1/8 ≤ D.E 0 (fun x => miss (D.mark q.i) x * (miss u x * miss (D.mark M) x))
    simp_rw [←mul_assoc]
    linarith only [ax,hx]
  have main := payment_earlier_B reg hh Z w q hpc top tm Y hy pay b C
  unfold bSide Totals.takeB
  linarith only [mass,main,hβ]

theorem free_plain_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ha : AssignedSingletons w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (no : ¬D.Represented (D.mark q.i)) {m : ℕ} (tm : D.Top m (row q))
    {n : ℕ} (ta : D.Top n (D.mark q.i)) (lt : n < m) (hum : ∀ M : J, D.ht M ≠ n)
    (b C : Bool) : bSide w q b C := by
  have h0 : number (Z q.i).code = 0 := no_code no
  obtain ⟨rf,fee,one,cap⟩ := lower_fee_facts reg hh Z w ha.readable q ta hum h0 false
  have ma : D.mean (fun x (_ : J → Bool) => ind (x (D.mark q.i) = 0)) = 1/2 := by
    change D.mean (fun x (_ : J → Bool) => miss (D.mark q.i) x) = 1/2
    rw [D.mean_ignore,D.miss_mean,D.fair_mark hh reg.complete]
    norm_num
  rw [ma] at one
  let Y := D.extendFee q.i q.b false (w.zeroNeed q.i) (fun _ _ => 1) (1/2)
  have me : D.mean (fun x s => miss (D.mark q.i) x * Y x s) = 1/4 := by
    let H : Draw J A := fun x s => lowerHigh q false (observe ![D.value q.i q.b] x) (s ∘ ![q.i])
    have hH : D.mean H = 1/4 := by unfold H; linarith only [one]
    change 8 * D.mean (fun x s => miss (D.mark q.i) x * Y x s) * D.mean H = 1/2 at fee
    rw [hH] at fee
    linarith only [fee]
  have pay (x : Mask A) (s : J → Bool) (a : ((Profile.single q).item x s).key = 33) :
      Y x s ≤ 1 ∧ Y x s ≤ w.src j q.i q.b x s := by
    obtain ⟨on,v,n⟩ := symbol_three.mp ((key33_iff q x s).mp a).1
    exact ⟨cap x s,src_ge_fee_zero reg hh Z w hw q.b false (q.earlier.trans q.below) h0
      on (by simp [v]) n⟩
  have main := payment_earlier_B reg hh Z w q hpc top tm Y (rf.mono lt) pay b C
  unfold bSide Totals.takeB
  linarith only [me,main,(w.numbers j).beta.2]

theorem double_plain_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (ht : TrianglesNeed w) (hfr : FullRegimeNeed w) (ha : AssignedSingletons w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (no : ¬D.Represented (D.mark q.k))
    (tw : twice D (row q)) (lo : ¬D.Represented (D.mark q.i))
    (hβ : (w.numbers j).β ≤ 56) (b C : Bool) : bSide w q b C := by
  obtain ⟨P⟩ := tw.pair
  have ta := D.height_top reg (hh.nz q.i)
  by_cases lt : D.height (D.mark q.i) < D.ht P.k
  · by_cases hit : ∃ M : J, D.ht M = D.height (D.mark q.i)
    · obtain ⟨M,h⟩ := hit
      rw [←h] at ta lt
      exact free_marked_B reg hh Z w hw hfr q hpc top lo P.top ta lt (by linarith) b C
    push Not at hit
    exact free_plain_B reg hh Z w hw ha q hpc top lo P.top ta lt hit b C
  exact two_triples_B reg hh Z w hw ht q hpc top no P ta (le_of_not_gt lt)
    (off_lower P.tk P.left lo) (off_lower P.zk P.right lo) hβ b C

end Reservations.Selection.System.Transfer
