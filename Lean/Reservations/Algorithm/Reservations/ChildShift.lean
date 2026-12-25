import Reservations.EntryShift
import Reservations.Early

/-!
# Type-three child reimbursements

The two signs at a type-one parent interchange the two donor slots.
Pairing samples at this parent proves the required half-saving bound
and the half-cost bound by finite sums.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1300000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j i : J} {p : D.Profile j}

theorem stage_flip (ne : i ≠ j) (b C pos : Bool) (f : Draw J A) :
    D.stageMean j b C pos (fun x s => f x (flip i s)) =
      D.stageMean j b C pos f := by
  have eq : (fun x s => D.stage j b C pos x s * f x (flip i s)) =
      fun x s => D.stage j b C pos x (flip i s) * f x (flip i s) := by
    funext x s
    simp [stage,flip,ne.symm]
  rw [stageMean,eq]
  exact congrArg ((8:ℝ) * ·) (D.mean_flip i (fun x s => D.stage j b C pos x s*f x s))

def Profile.jointB (p : D.Profile j) (x : Mask A) (s : J → Bool) :=
  p.event 3343 x s + p.event 4333 x s

def Profile.jointC (p : D.Profile j) (x : Mask A) (s : J → Bool) :=
  p.event 5565 x s + p.event 6555 x s

theorem Profile.jointC_mean (p : D.Profile j) (reg : D.Regular) (hh : D.Distinct)
    (hl : number p.code / 10 = 31) (b C pos : Bool) :
    D.stageMean j b C pos p.jointC = 1/64 := by
  unfold jointC
  rw [D.stage_add,p.type31_freq reg hh hl _ _ _ 5565 (by simp),
    p.type31_freq reg hh hl _ _ _ 6555 (by simp)]
  norm_num

structure ChildSources (p : D.Profile j) where
  layout : number p.code / 10 = 31
  gain : (p.rates.g:ℝ) ≤ D.gain j
  parent : J
  earlier : D.ht parent < D.ht j
  cost : Draw J A
  saving : Draw J A
  cap : Draw J A
  costRange : ∀ x s, 0 ≤ cost x s ∧ cost x s ≤ p.jointB x s
  savingRange : ∀ x s, 0 ≤ saving x s ∧ saving x s ≤ p.jointC x s
  pairedCost : ∀ x s, cost x s + cost x (flip parent s) ≤ cap x s
  pairedSaving : ∀ x s, p.jointC x s ≤ saving x s + saving x (flip parent s)
  budget : ∀ b C, D.stageMean j b C false cap ≤ 1/128

namespace ChildSources
variable (a : ChildSources p)

theorem ne : a.parent ≠ j := fun e => a.earlier.ne (congrArg D.ht e)

def shift (a : ChildSources p) : Shift J A
  | _,_,false => fun x s => 5/6*a.cost x s
  | _,false,true => fun x s => -(5/6)*a.saving x s
  | _,true,true => fun _ _ => 0

theorem charge (b C : Bool) :
    0 ≤ D.statistic j a.shift b C false ∧ D.statistic j a.shift b C false ≤ (5/6)/256 := by
  have ht := D.stage_mono j b C false a.pairedCost
  rw [D.stage_add,stage_flip a.ne] at ht
  have hp := D.stage_mono j b C false (g := fun _ _ => 0) (fun x s => (a.costRange x s).1)
  simp only [statistic,shift]
  rw [D.stage_mul]
  have zero : D.stageMean j b C false (fun _ _ => 0) = 0 := by
    simp [stageMean,D.mean_const]
  constructor <;> linarith only [ht,a.budget b C,hp,zero]

theorem decrease (reg : D.Regular) (hh : D.Distinct) (b : Bool) :
    D.statistic j a.shift b false true ≤ -(5/6)/128 := by
  have ht := D.stage_mono j b false true a.pairedSaving
  rw [D.stage_add,stage_flip a.ne,p.jointC_mean reg hh a.layout] at ht
  simp only [statistic,shift]
  rw [D.stage_mul]
  linarith only [ht]

theorem limits (reg : D.Regular) (hh : D.Distinct) : Limits p a.shift 0 0 := by
  have he : number p.code/100 = 3 := by have h := a.layout; omega
  have eq : (p.rates.charge:ℝ) = 0 := by
    norm_num [Profile.rates,Rates.ofLayout,Rates.data,Rates.charge,he]
  have ex : (p.rates.extra:ℝ) = 0 := by norm_num [Profile.rates,Rates.ofLayout,Rates.data,he]
  have dn : (p.rates.debit:ℝ) = (5/6)/256 := by
    norm_num [Profile.rates,Rates.ofLayout,Rates.data,he,a.layout,Signed.E]
  have z (b) : D.statistic j a.shift b true true = 0 := p.stage_const reg hh b true true 0
  constructor
  · exact D.zero_allowance hh reg _ _ p.calibrated a.gain
  · intro b
    have hn : ¬number p.code < 200 := by omega
    norm_num [holdback,hn,a.layout,Signed.E]
    linarith only [a.charge b true]
  · unfold totalShift
    rw [eq,z,z]
    linarith only [a.charge true false,a.charge false false,a.charge true true,a.charge false true,
      a.decrease reg hh true,a.decrease reg hh false]
  · intro b
    rw [creditShift,z,eq,ex]
    linarith only [a.charge b true]
  · intro b
    rw [creditShift,z,eq,ex,dn]
    linarith only [a.charge b true]

end ChildSources
end Reservations.Selection.System
#print axioms Reservations.Selection.System.ChildSources.limits
