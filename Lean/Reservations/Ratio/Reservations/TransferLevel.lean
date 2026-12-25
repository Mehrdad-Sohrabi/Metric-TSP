import Reservations.RateScale

/-!
# A transfer using the measured mask collapse

For the second comparison use the actual collapse instead of first
taking its worst case. The difference between the available collapse
budget and the actual loss can be transferred for either sign of the
joint coefficient. For the third comparison use the ordinary joint
transfer, which depends on the nonnegative parts of the two slot prices.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1200000

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

/-- The debits e and k are measured in the same units as the table entries.
The first shifts the mean active sum and the second shifts each C difference. -/
structure Allowance (j : J) (a : Rates) (e k : ℝ) : Prop where
  nonnegative : 0 ≤ e
  collapse : 2*e ≤ 20*T*((a.c:ℝ)-D.collapse j)/3
  gain : 2*e ≤ k+10*T*(D.gain j-(a.g:ℝ))/3

def level (j : J) (a : Rates) (e m r t : ℝ) :=
  20*T*((a.c:ℝ)-D.collapse j)/3 - 2*e + 20*V*D.offset j m r t/12

theorem zero_allowance (hh : D.Distinct) (g : D.Regular) (j : J) (a : Rates)
    (hc : D.Calibrated j a) (hg : (a.g:ℝ) ≤ D.gain j) : D.Allowance j a 0 0 := by
  have h : D.collapse j ≤ (a.c:ℝ) := by
    rw [hc.reserve]
    split
    next hd => exact (D.uniform_double j hd).le
    exact D.uniform_cap hh g.complete j
  constructor
  · exact le_rfl
  · unfold T; linarith only [h]
  · unfold T; linarith only [hg]

/-- The manuscript's type-one bookkeeping in its integer normalization. -/
theorem type_one_allowance {j : J} {a : Rates} {τ ρ e : ℝ}
    (hn : 0 ≤ τ) (hb : 443+τ ≤ ρ+e)
    (h₁ : D.collapse j ≤ (a.c:ℝ)-τ/(4*16384*T))
    (h₂ : (a.g:ℝ)+e/(4*16384*T) ≤ D.gain j) :
    D.Allowance j a ((5/6)*τ/16384) ((5/6)*(τ+ρ-443)/16384) := by
  unfold T at *
  ring_nf at h₁ h₂
  constructor
  · linarith only [hn]
  · unfold T; linarith only [h₁]
  · unfold T; linarith only [h₂,hb]

omit [Fintype J] in
theorem offset_cap (j : J) (m r t : ℝ) :
    D.offset j m r t ≤ D.markCap j + D.capL j := by
  unfold offset delta
  split
  · exact le_rfl
  by_cases hd : D.Double j
  · have hr := D.double_repr j hd
    norm_num [markCap,capL,hr,hd,b₃,sig,eta]
  · by_cases hr : D.Represented (D.mark j) <;>
      norm_num [markCap,capL,hr,hd,b₀,b₁,lowQ,eta,q]

theorem level_bounds' {j : J} {a : Rates} {e k : ℝ}
    (hc : D.Calibrated j a) (h : D.Allowance j a e k) (m r t : ℝ) :
    0 ≤ D.level j a e m r t ∧ D.level j a e m r t ≤ (a.transfer:ℝ) := by
  have hn : 0 ≤ D.collapse j :=
    mul_nonneg (by norm_num) (D.loss_nonneg 0 (fun _ => fair) (D.mark j))
  have hp := h.collapse
  have hu := D.offset_cap j m r t
  have hm := (D.offset_bounds j m r t).1
  unfold level
  simp only [Rates.transfer,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,
    Rates.real_T,Rates.real_V,hc.cap,hc.lower]
  unfold T V at *
  constructor <;> linarith only [hn,hp,hm,hu,h.nonnegative]

theorem level_room {j : J} {a : Rates} {e k : ℝ}
    (hc : D.Calibrated j a) (hz : a.Bounds) (h : D.Allowance j a e k) (m r t : ℝ) :
    0 ≤ D.level j a e m r t ∧ D.level j a e m r t + 3/10 < (a.room:ℝ) := by
  obtain ⟨hl,hu⟩ := D.level_bounds' hc h m r t
  exact ⟨hl,lt_of_le_of_lt (add_le_add_left hu _) hz.room⟩

end Reservations.Selection.System
#print axioms Reservations.Selection.System.level_room
#print axioms Reservations.Selection.System.type_one_allowance
