import Reservations.Rebate

/-!
# Conditional statistics of changes to active entries

A state is determined by a zero mark and the common bit of the two
slots. The third argument of the indicator is the designation, true
for the positive slot. The means are normalized by the probability 1/8.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1200000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

def stage (j : J) (b C pos : Bool) (x : Mask A) (s : J → Bool) : ℝ :=
  ind (x (D.mark j) = 0 ∧ decide (x (D.value j b) = 0) = C ∧ decide (s j = b) = pos)

def stageMean (j : J) (b C pos : Bool) (f : Draw J A) :=
  8*D.mean (fun x s => D.stage j b C pos x s * f x s)

def csum (j : J) (b : Bool) (f : Draw J A) :=
  D.stageMean j b false false f + D.stageMean j b false true f +
  D.stageMean j b true false f + D.stageMean j b true true f

theorem stage_add (j : J) (b C pos : Bool) (f g : Draw J A) :
    D.stageMean j b C pos (fun x s => f x s+g x s) =
    D.stageMean j b C pos f+D.stageMean j b C pos g := by
  simp only [stageMean,mul_add,D.mean_add]
theorem stage_sub (j : J) (b C pos : Bool) (f g : Draw J A) :
    D.stageMean j b C pos (fun x s => f x s-g x s) =
    D.stageMean j b C pos f-D.stageMean j b C pos g := by
  simp only [stageMean,mul_sub,D.mean_sub]
theorem stage_mul (j : J) (b C pos : Bool) (r : ℝ) (f : Draw J A) :
    D.stageMean j b C pos (fun x s => r*f x s) = r * D.stageMean j b C pos f := by
  simp only [stageMean,mul_left_comm (D.stage _ _ _ _ _ _) r,D.mean_mul]
  ring

omit [Fintype J] in
theorem stage_neg (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    D.stage j b true false x s = ind (D.Cneg j b x s) := by simp [stage,Cneg]

theorem close_stage (j : J) (b : Bool) (f : Payments J A) :
    D.free f j b = D.stageMean j b true false (fun x s => 3/2-f j b x s) := by
  simp only [free,stageMean,D.stage_neg]

theorem stage_const_neg (hh : D.Distinct) (g : D.Regular) (j : J) (b : Bool) (r : ℝ) :
    D.stageMean j b true false (fun _ _ => r) = r := by
  simp only [stageMean,D.stage_neg,mul_comm _ r,D.mean_mul]
  have h := D.cFrequency hh g j b
  linarith only [congrArg (fun v => r*v) h]

theorem stage_partition (j : J) (b : Bool) (f : Draw J A) :
    D.csum j b f = 8*D.mean (fun x s => miss (D.mark j) x * f x s) := by
  have he (x : Mask A) (s : J → Bool) : miss (D.mark j) x * f x s =
      D.stage j b false false x s * f x s + D.stage j b false true x s * f x s +
      D.stage j b true false x s * f x s + D.stage j b true true x s * f x s := by
    by_cases hm : x (D.mark j) = 0 <;> by_cases hv : x (D.value j b) = 0 <;>
      by_cases hs : s j = b <;> simp [stage,miss,ind,hm,hv,hs]
  simp only [csum,stageMean,he,D.mean_add,mul_add]

theorem stage_joint (j : J) (f : Payments J A) :
    D.jointMean f j = (D.csum j true (f j true)+D.csum j false (f j false))/4 := by
  rw [D.stage_partition,D.stage_partition]
  simp only [jointMean,mul_add,D.mean_add]
  ring

theorem stage_credit (j : J) (b : Bool) (f : Payments J A)
    (h : ∀ (x : Mask A) s, x (D.mark j) ≠ 0 → f j b x s = 0) :
    -8 * D.singleMean f j b =
    D.stageMean j b true false (f j b) - D.stageMean j b true true (f j b) := by
  have he (x : Mask A) (s : J → Bool) :
      miss (D.value j b) x * D.dir j b x s * f j b x s =
      D.stage j b true true x s * f j b x s - D.stage j b true false x s * f j b x s := by
    by_cases hm : x (D.mark j) = 0
    · by_cases hv : x (D.value j b) = 0 <;> by_cases hs : s j = b <;>
        simp [stage,miss,ind,dir,hm,hv,hs]
    · simp [h x s hm]
  simp only [singleMean,stageMean,he,D.mean_sub]
  ring

end Reservations.Selection.System
#print axioms Reservations.Selection.System.stage_joint
#print axioms Reservations.Selection.System.stage_credit
