import Reservations.TailRamp
import Reservations.TailNonmixed
import Reservations.TailHigh

/-!
# Explicit price schedules for the two types of region

Each breakpoint uses the lower interval. The rate, floor and fallback
are computed from the selected row. At b = 0 the singleton contribution
is zero. The price inequalities are needed only at positive b.
-/
noncomputable section
namespace Reservations.Exterior.Score
set_option maxHeartbeats 4000000

structure Tariff where
  β : ℝ
  γ : ℝ
  t : ℝ
  w : ℝ
  u : ℝ
  v : ℝ
  c : ℝ

def Tariff.S (r : Tariff) (b : ℝ) := upperSlope b r.β r.t r.w + 1/1000000
def Tariff.K (r : Tariff) (b : ℝ) := upperSlope b r.β r.t r.w - firstSlope b r.β r.γ r.t r.w
def Tariff.H (r : Tariff) (b z : ℝ) := pay b r.β r.γ r.t r.w z
def Tariff.valid (r : Tariff) (b lam ρ π ζ : ℝ) :=
  Priced b lam ρ r.β r.γ r.t r.w π ζ r.u r.v r.c

def rampRow (b lam ρ β γ : ℝ) (mixed : Bool) : Tariff :=
  ⟨β,γ,b/2,ramp b,rampU mixed b lam β,psi b β+γ*b,cActual b lam ρ⟩

def flatRow (b lam ρ β γ t w : ℝ) : Tariff :=
  ⟨β,γ,t,w,initial b lam β t w,psi b β+γ*b,cActual b lam ρ⟩

def mixedRow (b lam ρ t w : ℝ) : Tariff :=
  ⟨0.516,0.015,t,w,initial b lam 0.516 t w,mixedV b,cActual b lam ρ⟩

def plainRow (b lam β : ℝ) : Tariff :=
  ⟨β,0,0.20,nonW b,initial b lam β 0.20 (nonW b),nonV b β,nonRate b⟩

def lastRow (b lam β γ w : ℝ) : Tariff :=
  ⟨β,γ,0.125,w,initial b lam β 0.125 w,lastV b lam β w,0⟩

def mixedPlan (b lam ρ : ℝ) : Tariff :=
  if b ≤ 0.335 then rampRow b lam ρ 0.516 0.015 true
  else if b ≤ 0.355 then flatRow b lam ρ 0.516 0.015 0.2 0.105
  else if b ≤ 0.36 then flatRow b lam ρ 0.516 0.015 0.212 0.1105
  else if b ≤ 0.42 then flatRow b lam ρ 0.516 0.015 0.218 0.11775
  else if b ≤ 0.46 then flatRow b lam ρ 0.516 0.015 0.25 0.129
  else if b ≤ 0.495 then flatRow b lam ρ 0.516 0.015 0.265 0.131
  else if b ≤ 0.60 then flatRow b lam ρ 0.516 0.015 0.275 (0.132-(2/21)*(b-0.495))
  else if b ≤ 0.70 then mixedRow b lam ρ 0.25 (0.122-0.11*(b-0.60))
  else if b ≤ 0.75 then mixedRow b lam ρ 0.25 (0.111-0.16*(b-0.70))
  else if b ≤ 0.90 then mixedRow b lam ρ 0.20 (0.105-(8/75)*(b-0.75))
  else lastRow b lam 0.516 0.015 (0.106-0.04*b)

def plainPlan (b lam ρ β : ℝ) : Tariff :=
  if b ≤ 0.275 then rampRow b lam ρ β 0 false
  else if b ≤ 0.3 then flatRow b lam ρ β 0.021 0.163 0.098
  else if b ≤ 0.33 then flatRow b lam ρ β 0.021 0.18 0.105
  else if b ≤ 0.355 then flatRow b lam ρ β 0.021 0.2 0.1215
  else if b ≤ 0.4 then flatRow b lam ρ β 0.021 0.2 0.124
  else if b ≤ 0.5 then flatRow b lam ρ β 0 0.2 (0.09725-0.0525*(b-0.40))
  else if b ≤ 0.60 then flatRow b lam ρ β 0 0.2 (0.092-0.125*(b-0.50))
  else if b ≤ 0.90 then plainRow b lam β
  else lastRow b lam β 0 (0.135-0.10*b)

theorem valid_mixed {b lam ρ π ζ : ℝ} (b0 : 0 < b) (b1 : b ≤ 0.934)
    (hl : 1/1.64 ≤ lam) (hl' : lam ≤ 0.62) (hr : 0 ≤ ρ) (hr' : ρ ≤ 0.073)
    (ch : Chances b lam π ζ) : (mixedPlan b lam ρ).valid b lam ρ π ζ := by
  unfold mixedPlan
  split_ifs with a d e f g i j k l m
  · exact price_ramp (β:=0.516) (γ:=0.015) true b0 a (by norm_num) (by norm_num)
      (by norm_num) le_rfl hl hl' hr hr' ch
  · exact price_flat Flat.row6 (by linarith only [a]) (by linarith only [d])
        le_rfl le_rfl le_rfl le_rfl hl hl' hr hr' ch
  · exact price_flat Flat.row7 (by linarith only [d]) (by linarith only [e])
        le_rfl le_rfl le_rfl le_rfl hl hl' hr hr' ch
  · by_cases ts : b ≤ 0.365
    · exact price_flat Flat.row8 (by linarith only [e]) (by linarith only [ts])
        le_rfl le_rfl le_rfl le_rfl hl hl' hr hr' ch
    · exact price_flat Flat.row9 (by linarith only [ts]) (by linarith only [f])
        le_rfl le_rfl le_rfl le_rfl hl hl' hr hr' ch
  · exact price_flat Flat.row10 (by linarith only [f]) (by linarith only [g])
        le_rfl le_rfl le_rfl le_rfl hl hl' hr hr' ch
  · exact price_flat Flat.row11 (by linarith only [g]) (by linarith only [i])
        le_rfl le_rfl le_rfl le_rfl hl hl' hr hr' ch
  · exact price_flat (w:=0.132-(2/21)*(b-0.495)) Flat.row12 (by linarith only [i]) (by linarith only [j])
        (by linarith) (by linarith) le_rfl le_rfl hl hl' hr hr' ch
  · exact price_mixed (.first (le_of_not_ge j) k) hl hl' hr hr' ch
  · exact price_mixed (.second (le_of_not_ge k) l) hl hl' hr hr' ch
  · exact price_mixed (.third (le_of_not_ge l) m) hl hl' hr hr' ch
  · exact price_last .mixed (le_of_not_ge m) b1 hl hl' ch

theorem valid_plain {b β lam ρ π ζ : ℝ} (b0 : 0 < b) (b1 : b ≤ 0.934)
    (be : 0.53 ≤ β) (be' : β ≤ 0.69)
    (hl : 1/1.64 ≤ lam) (hl' : lam ≤ 0.62) (hr : 0 ≤ ρ) (hr' : ρ ≤ 0.073)
    (ch : Chances b lam π ζ) : (plainPlan b lam ρ β).valid b lam ρ π ζ := by
  unfold plainPlan
  split_ifs with a d e f g i j k
  · exact price_ramp (β:=β) (γ:=0) false b0 (by linarith) (by linarith) be'
      le_rfl (by norm_num) hl hl' hr hr' ch
  · exact price_flat Flat.row0 (by linarith only [a]) (by linarith only [d])
      le_rfl le_rfl be be' hl hl' hr hr' ch
  · exact price_flat Flat.row1 (by linarith only [d]) (by linarith only [e])
      le_rfl le_rfl be be' hl hl' hr hr' ch
  · exact price_flat Flat.row2 (by linarith only [e]) (by linarith only [f])
      le_rfl le_rfl be be' hl hl' hr hr' ch
  · exact price_flat Flat.row3 (by linarith only [f]) (by linarith only [g])
      le_rfl le_rfl be be' hl hl' hr hr' ch
  · exact price_flat (w:=0.09725-0.0525*(b-0.40)) Flat.row4 (by linarith only [g]) (by linarith only [i])
      (by linarith) (by linarith) be be' hl hl' hr hr' ch
  · exact price_flat (w:=0.092-0.125*(b-0.50)) Flat.row5 (by linarith only [i]) (by linarith only [j])
      (by linarith) (by linarith) be be' hl hl' hr hr' ch
  · exact price_nonmixed (le_of_not_ge j) k be be' hl hl' hr hr' ch
  · exact price_last (.plain be be') (le_of_not_ge k) b1 hl hl' ch

end Reservations.Exterior.Score
