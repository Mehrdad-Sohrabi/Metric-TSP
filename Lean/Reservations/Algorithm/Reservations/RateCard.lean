import Reservations.PurchasePanels
import Reservations.Topup

/-!
# Real inequalities from the rational price certificates

Only the two witness lists and their already checked integer and rational
equalities are used here. The rate for a slot is indexed in layout order.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap
open scoped Classical
set_option maxHeartbeats 1400000

structure Rates where
  z : Rat
  c : Rat
  g : Rat
  b : Rat
  d : Rat
  gate : Rat
  extra : Rat
  debit : Rat
  room : Rat
  own : Rat
  retained : Bool → Rat
  diff : Bool → Rat

namespace Rates

def data (l : ℕ) (m : Signed.Table.Means) : Rates :=
  let k := l/100
  ⟨if k == 0 then Signed.q else Signed.σ,
    if k < 3 then 1/16 else 0,
    if k == 0 then 0 else if k < 3 then 33/256 else 60/256,
    if k == 0 then Signed.b₀ else if k < 3 then Signed.b₁ else Signed.b₃,
    if k == 0 then Signed.D₀ else if k < 3 then Signed.D₁ else Signed.D₃,
    if k == 0 then 1/2 else if k == 1 then 2112/Signed.N else 0,
    if k == 1 then Signed.E*1339/Signed.N else 0,
    if k == 1 then Signed.E*400/Signed.N else if l/10 == 31 then Signed.E/256 else 0,
    if k == 0 then Signed.E/2 else if k == 1 then
      Signed.E*(14/16-(2112+1339+448+256+400)/Signed.N) else m.room,
    m.own,fun s => if s then m.rightA else m.leftA,fun s => if s then m.diff₁ else m.diff₀⟩

def ofLayout (L : Signed.Layout) := data (number L) (averages L)

variable (a : Rates)

def transfer : Rat := 20*Signed.T*a.c/3 + 20*Signed.V*(a.b+Signed.L a.z)/12

def charge : Rat := Signed.E*a.gate

def mark : Rat := 11/20 - (a.own+a.charge)/10

def high (i : Bool) : Rat :=
  23/40 - a.retained i/20 + (a.diff i+a.charge+a.extra)/40

def low (i : Bool) : Rat :=
  23/40 - (3/2)/20 + (a.diff i+a.charge+a.extra+a.debit+a.transfer)/40

def certificate : Signed.Table.Prices :=
  let pos := fun i => Signed.mix (a.high i) (1/2+(2*a.c+a.g)/12)
    (1/2+(a.z+a.b-a.d)/24)
  let neg := fun i => Signed.mix (a.low i) (7/12) (7/12)
  ⟨Signed.mix a.mark (7/12-a.c/3) (7/12-a.b/12),
   pos false,pos true,neg false,neg true,a.room-a.transfer⟩

theorem valid (L : Signed.Layout) : Signed.PriceBounds (ofLayout L).certificate :=
  price_certificate L

structure Bounds : Prop where
  mark : weightFactor ≤ (a.mark : ℝ) + T*(7/12-(a.c:ℝ)/3) + V*(7/12-(a.b:ℝ)/12)
  high : ∀ i, weightFactor ≤ (a.high i : ℝ) +
    T*(1/2+(2*(a.c:ℝ)+(a.g:ℝ))/12)+V*(1/2+((a.z:ℝ)+(a.b:ℝ)-(a.d:ℝ))/24)
  low : ∀ i, (a.low i : ℝ) + T*(7/12) + V*(7/12) ≤ weightFactor
  room : (a.transfer:ℝ)+3/10 < (a.room:ℝ)

theorem mix_high {u v w : Rat} (h : Signed.target+Signed.margin ≤ Signed.mix u v w) :
    weightFactor ≤ (u:ℝ)+T*(v:ℝ)+V*(w:ℝ) := by
  have ht : ((Signed.target+Signed.margin:Rat):ℝ) ≤ ((Signed.mix u v w):ℝ) := by exact_mod_cast h
  norm_num [Signed.mix,Signed.target,Signed.margin,Signed.T,Signed.V] at ht
  unfold weightFactor Cover.pHat T V
  linarith

theorem mix_low {u v w : Rat} (h : Signed.mix u v w ≤ Signed.target-Signed.margin) :
    (u:ℝ)+T*(v:ℝ)+V*(w:ℝ) ≤ weightFactor := by
  have ht : ((Signed.mix u v w):ℝ) ≤ ((Signed.target-Signed.margin:Rat):ℝ) := by exact_mod_cast h
  norm_num [Signed.mix,Signed.target,Signed.margin,Signed.T,Signed.V] at ht
  unfold weightFactor Cover.pHat T V
  linarith

theorem real_bounds (h : Signed.PriceBounds a.certificate) : a.Bounds := by
  obtain ⟨hm,h₀,h₁,k₀,k₁,hr⟩ := h
  simp only [certificate] at hm h₀ h₁ k₀ k₁ hr
  constructor
  · simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_one] using mix_high hm
  · intro i
    cases i
    · simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_one] using mix_high h₀
    · simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_one] using mix_high h₁
  · intro i
    cases i
    · simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_one] using mix_low k₀
    · simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_one] using mix_low k₁
  · have he : (3:ℝ)/10 < ((a.room - a.transfer : Rat):ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hr
    rw [Rat.cast_sub] at he
    linarith

theorem checked (L : Signed.Layout) : (ofLayout L).Bounds := real_bounds _ (valid L)

end Rates
end Reservations.Selection.System
#print axioms Reservations.Selection.System.Rates.checked
