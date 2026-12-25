import Reservations.EntryShift

/-!
# Interpolating the type-zero charges

A charge is required only where its owner is active and only the
negative slot pays it. Exact interpolation takes the same conditional
mean in either orientation and either active state.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1100000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j : J} {p : D.Profile j}

structure ZeroSources (p : D.Profile j) where
  layout : number p.code = 0
  need : Draw J A
  range : ∀ x s, 0 ≤ need x s ∧ need x s ≤ 1
  budget : ∀ b C, D.stageMean j b C false need ≤ 1/2

namespace ZeroSources
variable (a : ZeroSources p) (reg : D.Regular) (hh : D.Distinct)

def raise (a : ZeroSources p) (b C : Bool) :=
  D.extendFee j b C a.need (fun _ _ => 1) (1/2)

def shift (a : ZeroSources p) : Shift J A
  | b,C,false => fun x s => 5/6*a.raise b C x s
  | _,_,true => fun _ _ => 0

include reg hh

theorem raised (b C : Bool) :
    D.stageMean j b C false (a.raise b C) = 1/2 :=
  D.extend_mean (a.budget b C)
    (by rw [p.stage_const reg hh]; norm_num)

theorem pointwise (b C : Bool) (x : Mask A) (s : J → Bool) :
    a.need x s ≤ a.raise b C x s ∧ a.raise b C x s ≤ 1 :=
  D.extend_bounds (cap := fun _ _ => 1) (fun x s => (a.range x s).2)
    (a.budget b C) (by rw [p.stage_const reg hh]; norm_num) x s

theorem limits : Limits p a.shift 0 0 := by
  have hg : (p.rates.g:ℝ) = 0 := by
    norm_num [Profile.rates,Rates.ofLayout,Rates.data,a.layout]
  have neg (b C) : D.statistic j a.shift b C false = 5/6*(1/2) := by
    simp only [statistic,shift]
    rw [D.stage_mul,a.raised reg hh]
  have pos (b C) : D.statistic j a.shift b C true = 0 :=
    p.stage_const reg hh b C true 0
  constructor
  · exact D.zero_allowance hh reg j _ p.calibrated (hg.le.trans (D.gain_nonneg hh reg.complete _))
  · intro b
    rw [neg,a.layout]
    norm_num [holdback,Signed.E]
  · norm_num [totalShift,neg,pos,Profile.rates,Rates.ofLayout,Rates.charge,Rates.data,
      a.layout,Signed.E]
  · intro b
    norm_num [creditShift,neg,pos,Profile.rates,Rates.ofLayout,Rates.charge,Rates.data,
      a.layout,Signed.E]
  · intro b
    norm_num [creditShift,neg,pos,Profile.rates,Rates.ofLayout,Rates.charge,Rates.data,
      a.layout,Signed.E]

end ZeroSources
end Reservations.Selection.System
#print axioms Reservations.Selection.System.ZeroSources.limits
