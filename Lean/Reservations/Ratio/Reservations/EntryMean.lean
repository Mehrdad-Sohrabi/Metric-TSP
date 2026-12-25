import Reservations.EntryPlan

/-!
# Reading the mean mark and slot debit of the reference plan
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1000000

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

def jointMean (f : Payments J A) (j : J) : ℝ :=
  2*D.mean (fun x s => miss (D.mark j) x * (f j true x s+f j false x s))

def singleMean (f : Payments J A) (j : J) (b : Bool) : ℝ :=
  D.mean (fun x s => miss (D.value j b) x * D.dir j b x s * f j b x s)

def free (f : Payments J A) (j : J) (b : Bool) : ℝ :=
  8*D.mean (fun x s => ind (D.Cneg j b x s) * (3/2 - f j b x s))

theorem ref_own (Z : D.Family) (w : J → Bool → ℝ) (g : D.Regular)
    (hh : D.Distinct) (j : J) :
    D.jointMean (reference Z w) j = ((Z j).rates.own:ℝ) := by
  have h := ((Z j).family_base Z g hh).1
  have eq : (Z j).quoteAt Z markBill = fun x s => 1/2 + 1/10*miss (D.mark j) x -
      1/5*(miss (D.mark j) x * (reference Z w j true x s+reference Z w j false x s)) :=
    funext fun x => funext fun s => ref_mark Z x s w j
  dsimp only at h
  rw [eq,D.mean_sub,D.mean_add,D.mean_const,D.mean_mul,D.mean_mul,
    D.mean_ignore,D.miss_mean,D.fair_mark hh g.complete] at h
  change D.jointMean _ _ = ((averages (Z j).code).own:ℝ)
  unfold jointMean
  linarith only [h]

theorem ref_error (Z : D.Family) (w : J → Bool → ℝ) (g : D.Regular)
    (hh : D.Distinct) (j : J) (b : Bool) :
    let p := Z j
    let i := p.zero ^^ b
    let good := decide (0 ≤ w j b)
    D.singleMean (reference Z w) j b =
      Aprice (averages p.code) i good / 4 - (p.rates.diff i:ℝ) / 8 := by
  intro p i good
  have h := (p.family_base Z g hh).2 i good
  have eq : p.quoteAt Z (slotBill i good) = fun x s =>
      1/2 + 3/10*(miss (D.value j b) x * D.dir j b x s) -
      1/5*(miss (D.value j b) x * D.dir j b x s * reference Z w j b x s) :=
    funext fun x => funext fun s => ref_slot Z x s w j b
  dsimp only at h
  rw [eq,D.mean_sub,D.mean_add,D.mean_const,D.mean_mul,D.mean_mul,D.dir_mean hh g] at h
  have he : (p.rates.diff i:ℝ) = difference (averages p.code) i := by cases i <;> rfl
  rw [he]
  unfold singleMean
  linarith only [h]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.ref_own
#print axioms Reservations.Selection.System.ref_error
