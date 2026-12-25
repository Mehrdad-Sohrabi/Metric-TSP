import Reservations.PaperRecordMass
import Reservations.PaperRecordSigns

/-!
# Marked lower donor estimates for the high records

The two parity tests jointly give half of the union mass and one
quarter of the intersection mass. This supplies 7/32, or 3/16 in
the two narrow records.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

theorem record_lower (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w)
    (q : D.SinglePair j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (no : ¬D.Represented (D.mark q.k)) (P : ResidualPair D (row q))
    (b C : Bool) :
    ResidualPair.eventMass q P .any b C + ResidualPair.eventMass q P .all b C / 2 ≤
      2 * D.stageMean j b C false
        (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  let X := panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)
  let E := (Profile.single q).event 33
  have step (x : Mask A) (s : J → Bool) :
      E x s * ind (P.mask .any x) + E x s * (ind (P.mask .all x) * ind (P.mismatch q s)) ≤
        X x s + X x (P.bothflip q s) := by
    by_cases e : ((Profile.single q).item x s).key = 33
    · rw [show E x s = 1 from ind_oneP e,one_mul,one_mul]
      exact P.record_point q reg hh Z w hw ht top no x s e
    rw [show E x s = 0 from ind_zeroP e,zero_mul,zero_mul,zero_add]
    exact add_nonneg (jb_nonnegative Z w q _ _) (jb_nonnegative Z w q _ _)
  have h := D.stage_mono j b C false step
  unfold E at h
  rw [D.stage_add,D.stage_add,P.mismatch_mean q hh top,P.bothflip_mean q top b C X] at h
  unfold X at h
  unfold ResidualPair.eventMass at h ⊢
  linarith only [h]

theorem tagged_marked_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (no : ¬D.Represented (D.mark q.k))
    (P : ResidualPair D (row q)) {a : RecordForm} (rel : D.mark q.i = P.form a)
    (hβ : (w.numbers j).β ≤ 48 ∨ (w.numbers j).β ≤ 56 ∧ a.wide)
    (b C : Bool) : bSide w q b C := by
  have h := record_lower reg hh Z w hw ht q top no P b C
  rw [P.record_event reg hh q hpc top rel,P.record_event reg hh q hpc top rel] at h
  unfold bSide Totals.takeB
  rcases hβ with sm|⟨big,wide⟩
  · cases a <;> norm_num [RecordForm.qty] at h <;> linarith only [h,sm]
  cases a <;> simp [RecordForm.wide,RecordForm.four] at wide <;>
    norm_num [RecordForm.qty] at h <;> linarith only [h,big]

theorem fresh_marked_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (no : ¬D.Represented (D.mark q.k))
    (P : ResidualPair D (row q)) (fr : D.Fresh (adjoin (D.mark q.i) P.rows))
    (hβ : (w.numbers j).β ≤ 56)
    (b C : Bool) : bSide w q b C := by
  have h := record_lower reg hh Z w hw ht q top no P b C
  rw [P.fresh_event reg hh q hpc top fr,P.fresh_event reg hh q hpc top fr] at h
  unfold bSide Totals.takeB
  norm_num [RecordForm.qty] at h
  linarith only [h,hβ]

end Reservations.Selection.System.Transfer
