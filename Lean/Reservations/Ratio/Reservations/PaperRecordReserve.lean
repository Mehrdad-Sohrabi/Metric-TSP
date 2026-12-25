import Reservations.PaperRecordEstimate

/-!
# Combining a full lower regime and a triple union

At record 1569 an unmarked lower top has the full free B mean.
At a marked lower top the lower regime depends only on mask bits.
The paired sign outcomes pay twice when this regime occurs, and at
least once when either triple is available. This supports 5/16
without needing independence of the two kinds of success.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

def full_mask (D : System I J A) (M : J) (d : Bool) (x : Mask A) : Prop :=
  x (D.mark M) = 0 ∧ x (D.value M d) = 0

theorem combine_full_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w)
    (hfr : FullRegimeNeed w) (q : D.SinglePair j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (no : ¬D.Represented (D.mark q.k))
    (lo : ¬D.Represented (D.mark q.i)) (P : ResidualPair D (row q))
    {M : J} (ta : D.Top (D.ht M) (D.mark q.i)) (d : Bool)
    (hβ : (w.numbers j).β ≤ 80) (b C : Bool)
    (high : 3/256 ≤ ResidualPair.eventMass q P .any b C)
    (low : 1/128 ≤ D.stageMean j b C false
      (fun x s => (Profile.single q).event 33 x s * ind (full_mask D M d x))) :
    bSide w q b C := by
  let X := panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)
  let E := (Profile.single q).event 33
  have h0 : number (Z q.i).code = 0 := no_code lo
  have step (x : Mask A) (s : J → Bool) :
      E x s * ind (P.mask .any x) + E x s * ind (full_mask D M d x) ≤
        X x s + X x (P.bothflip q s) := by
    by_cases e : ((Profile.single q).item x s).key = 33
    · rw [show E x s = 1 from ind_oneP e,one_mul,one_mul]
      by_cases y : full_mask D M d x
      · have pay (v : J → Bool) (ev : ((Profile.single q).item x v).key = 33) :
            1 ≤ X x v := by
          obtain ⟨a,_,n⟩ := symbol_three.mp ((key33_iff q x v).mp ev).1
          have f : x (D.mark q.i + D.value M d) = 0 := by rw [map_add,a,y.2,zero_add]
          have h := src_lower_one reg hh Z w hw hfr q d ta h0 a n f y.1
          unfold X panelExcess Profile.event
          rw [ind_oneP ev,one_mul]
          exact le_min le_rfl (le_add_of_nonneg_of_le (w.src_range _ _ _ _ _).1 h)
        have ki := D.lower_top P.top (D.translate _ top q.b)
        have ev := jb_flip q (P.tk.trans ki) x _ (jb_flip q (P.zk.trans ki) x s e)
        exact add_le_add ((ind_le_one _).trans (pay s e)) ((ind_le_one _).trans (pay _ ev))
      rw [ind_zeroP y,add_zero]
      exact (le_add_of_nonneg_right (mul_nonneg (ind_nonneg _) (ind_nonneg _))).trans
        (P.record_point q reg hh Z w hw ht top no x s e)
    rw [show E x s = 0 from ind_zeroP e,zero_mul,zero_mul,zero_add]
    exact add_nonneg (jb_nonnegative Z w q _ _) (jb_nonnegative Z w q _ _)
  have h := D.stage_mono j b C false step
  unfold E X at h
  rw [D.stage_add,D.stage_add,P.bothflip_mean q top] at h
  unfold ResidualPair.eventMass at high
  unfold bSide Totals.takeB
  linarith only [h,high,low,hβ]

theorem below_full_mass (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (P : ResidualPair D (row q)) {M : J} (ta : D.Top (D.ht M) (D.mark q.i))
    (lt : D.ht M < D.ht P.k) (b C : Bool) :
    1/128 ≤ D.stageMean j b C false
      (fun x s => (Profile.single q).event 33 x s * ind (full_mask D M true x)) := by
  have lo : D.Below (D.ht q.i) (row q) := D.translate _ top _
  have ki := D.lower_top P.top lo
  have mi := lt.trans ki
  let Y : Draw J A := fun x _ => ind (full_mask D M true x)
  let W := fun x : Mask A => miss (D.mark q.i) x * ind (full_mask D M true x)
  have ni : D.mark q.i ≠ D.mark M := fun h => D.ht_ne mi (hh.inj h)
  have neq : D.mark q.i ≠ D.mark M + D.value M true := by
    rw [add_comm,D.mark_partner]; exact hh.sep _ _ _
  have first : D.E 0 W = 1/8 := by
    unfold W full_mask
    simp_rw [ind_and,←mul_assoc]
    exact D.disjoint_char reg.complete (D.mark_below _) (D.mark_below _) (D.value_below _ _)
      (hh.nz _) (hh.nz _) (D.slot_ne _ _) ni (hh.sep _ _ _) (hh.sep _ _ _) neq
  have hy : D.Readable (D.ht P.k) (fun x s => miss (D.mark q.i) x * Y x s) := by
    have a := Readable.mask (below_of_top_lt ta lt)
    have v := Readable.mask (below_of_top_lt (D.top M true) lt)
    have u := (readable_mark (D:=D) M).mono lt.le
    exact a.comp₂ (u.comp₂ v Prod.mk) (fun z w => ind (z=0) * ind (w.1=0 ∧ w.2=0))
  have early : D.Earlier (D.ht P.k) W := fun l hl x => hy.1 l hl x (fun _ => false)
  have half := D.fair_draw P.top (D.bound P.k) early
  have eq (x : Mask A) : (1 - miss (row q) x) * (miss (D.mark q.i) x *
      ind (full_mask D M true x)) = W x - miss (row q) x * W x := by unfold W;ring
  have st := stage_row_B reg hh q hpc lo Y (hy.mono ki.le) b C
  unfold Y at st
  rw [st,D.mean_ignore,funext eq,D.E_sub,half,first]
  norm_num

omit [Fintype J] in
theorem four_cases (q : D.SinglePair j) (P : ResidualPair D (row q)) {a : RecordForm}
    (rel : D.mark q.i = P.form a) (tag : a.four) :
    D.Below (D.ht P.k) (D.mark q.i) ∨ D.Top (D.ht P.k) (D.mark q.i) := by
  have h : D.Below (D.ht P.k) (D.mark P.t) := fun l hl => D.mark_lower _ l (P.tk.le.trans hl)
  have k : D.Below (D.ht P.k) (D.mark P.z) := fun l hl => D.mark_lower _ l (P.zk.le.trans hl)
  rw [rel]
  rcases tag with rfl|rfl|rfl|rfl
  · exact .inl (D.below_add (D.below_add (below_of_top_lt (D.top P.t P.e) P.tk) h) k)
  · exact .inl (D.below_add (D.below_add (below_of_top_lt (D.top P.z P.f) P.zk) h) k)
  · exact .inr (top_add_below (top_add_below (D.top P.k P.d) h) k)
  right
  change D.Top (D.ht P.k) (D.value P.k P.d + (D.value P.t P.e + D.value P.z P.f) +
    D.mark P.t + D.mark P.z)
  rw [←P.owner,D.mark_partner P.k P.d]
  exact top_add_below (top_add_below (D.top P.k (!P.d)) h) k

theorem high_plain_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (ht : TrianglesNeed w) (hfr : FullRegimeNeed w) (ha : AssignedSingletons w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (no : ¬D.Represented (D.mark q.k))
    (lo : ¬D.Represented (D.mark q.i)) (P : ResidualPair D (row q))
    {a : RecordForm} (rel : D.mark q.i = P.form a) (tag : a.four)
    (hβ : (w.numbers j).β ≤ 80) (b C : Bool) : bSide w q b C := by
  have high : 3/256 ≤ ResidualPair.eventMass q P .any b C := by
    rw [P.record_event reg hh q hpc top rel]
    rcases tag with rfl|rfl|rfl|rfl <;> norm_num [RecordForm.qty]
  rcases four_cases q P rel tag with low|highTop
  · have ta := D.height_top reg (hh.nz q.i)
    have lt := D.lower_top ta low
    by_cases hit : ∃ M : J, D.ht M = D.height (D.mark q.i)
    · obtain ⟨M,e⟩ := hit
      rw [←e] at ta lt
      exact combine_full_B reg hh Z w hw ht hfr q top no lo P ta true hβ b C high
        (below_full_mass reg hh q hpc top P ta lt b C)
    push Not at hit
    exact free_plain_B reg hh Z w hw ha q hpc top lo P.top ta lt hit b C
  apply combine_full_B reg hh Z w hw ht hfr q top no lo P highTop P.d hβ b C high
  change 1/128 ≤ ResidualPair.eventMass q P .full b C
  rw [P.record_event reg hh q hpc top rel]
  norm_num [RecordForm.qty]

end Reservations.Selection.System.Transfer
