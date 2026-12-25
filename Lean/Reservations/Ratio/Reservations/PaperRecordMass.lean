import Reservations.PaperRecordShapes

/-!
# From a high-record row to its conditional event probabilities

The five coordinates are independent by the two lower planes and
the fresh common witness slot. If the donor mark is outside those
coordinates it contributes a sixth independent bit.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1600000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {r : A}

theorem uniform_precise {R : Type} [Fintype R] [Fintype (R → F)] {r : R → A}
    (reg : D.Regular) (fr : D.Fresh r) (g : (R → F) → ℝ) :
    D.E 0 (fun x => g (observe r x)) = (∑ w,g w)/(Fintype.card (R → F) : ℝ) := by
  convert D.uniform_table reg.complete fr g

theorem test_indicator (T : TrialTest) (u c h f k d : F) :
    (testMass T u c h f k d : ℝ) =
      (1 - ind (u+c = 0)) * (ind (d = 0) *
        ind (c+f=0 ∧ match T with
          | .any => h = 0 ∨ k = 0
          | .all => h = 0 ∧ k = 0
          | .full => u = 0)) := by
  cases T <;> rcases binary (u+c) with e|e <;>
    simp only [testMass,e,ind] <;> split_ifs <;> norm_num <;> tauto

namespace ResidualPair
variable (P : ResidualPair D r)

theorem observed (T : TrialTest) (x : Mask A) (d : F) :
    (testAt T (observe P.rows x) d : ℝ) =
      (1 - miss r x) * (ind (d = 0) * ind (P.mask T x)) := by
  have hr : x r = x (D.value P.k P.d) + x (D.value P.t P.e) :=
    (congrArg x P.left).trans (map_add _ _ _)
  unfold testAt
  rw [test_indicator]
  unfold mask miss
  rw [hr,P.owner,map_add]
  cases T <;> rfl

variable [Fintype J]

def eventMass (q : D.SinglePair j) (P : ResidualPair D (row q)) (T : TrialTest)
    (b C : Bool) :=
  D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s * ind (P.mask T x))

theorem observed_B (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (P : ResidualPair D (row q)) (T : TrialTest) (b C : Bool) :
    eventMass q P T b C =
      1/8 * D.E 0 (fun x => (testAt T (observe P.rows x) (x (D.mark q.i)) : ℝ)) := by
  have lo : D.Below (D.ht q.i) (row q) := D.translate _ top _
  have kt := D.lower_top P.top lo
  let Y : Draw J A := fun x _ => ind (P.mask T x)
  have read (i : J) (hi : D.ht i ≤ D.ht q.i) :
      D.Readable (D.ht q.i) (fun x (_ : J → Bool) => x (D.mark i)) :=
    Readable.mask (fun l hl => D.mark_lower i l (hi.trans hl))
  have ready : D.Readable (D.ht q.i) Y := by
    have a := read P.k kt.le
    have h := read P.t (P.tk.trans kt).le
    have k := read P.z (P.zk.trans kt).le
    have u := Readable.mask (below_of_top_lt (D.top P.k P.d) kt)
    cases T
    · exact a.comp₂ (h.comp₂ k Prod.mk) (fun x p => ind (x = 0 ∧ (p.1 = 0 ∨ p.2 = 0)))
    · exact a.comp₂ (h.comp₂ k Prod.mk) (fun x p => ind (x = 0 ∧ p.1 = 0 ∧ p.2 = 0))
    exact a.comp₂ u (fun x y => ind (x=0 ∧ y=0))
  have hy : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * Y x s) :=
    (read q.i le_rfl).comp₂ ready (fun a c => ind (a=0)*c)
  change D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s * Y x s) = _
  rw [stage_row_B reg hh q hpc lo Y hy]
  unfold Y
  rw [D.mean_ignore]
  simp_rw [P.observed]
  rfl

theorem record_event (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (P : ResidualPair D (row q)) {a : RecordForm} (rel : D.mark q.i = P.form a)
    (T : TrialTest) (b C : Bool) :
    eventMass q P T b C = (a.qty T : ℝ)/256 := by
  rw [observed_B reg hh q hpc top P T b C]
  have h := uniform_precise reg (P.fresh hh)
    (fun w => (testAt T w (a.read w) : ℝ))
  have hc : (Fintype.card (Option (Fin 4) → F) : ℝ) = 32 := by simp [F,ZMod.card]
  simp_rw [rel,P.form_read]
  rw [h,←Nat.cast_sum,hc]
  rw [record_table a T]
  ring

theorem fresh_event (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (P : ResidualPair D (row q)) (fr : D.Fresh (adjoin (D.mark q.i) P.rows))
    (T : TrialTest) (b C : Bool) :
    eventMass q P T b C = (RecordForm.CHK.qty T : ℝ)/256 := by
  rw [observed_B reg hh q hpc top P T b C]
  have h := uniform_precise reg fr
    (fun w => (testAt T (w ∘ some) (w none) : ℝ))
  have hc : (Fintype.card (Option (Option (Fin 4)) → F) : ℝ) = 64 := by simp [F,ZMod.card]
  rw [←Nat.cast_sum,hc] at h
  rw [fresh_table T] at h
  change D.E 0 (fun x => (testAt T (observe P.rows x) (x (D.mark q.i)) : ℝ)) = _ at h
  rw [h]
  push_cast
  ring

end ResidualPair
end Reservations.Selection.System.Transfer
