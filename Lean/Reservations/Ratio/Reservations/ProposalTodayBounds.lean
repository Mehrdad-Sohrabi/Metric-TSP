import Reservations.ProposalTodayConvex

noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Vertex
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000

/-! # The seventeen affine endpoint tests

The b rows correspond to reserve zero, the c rows to the meeting of
the two margins at m=0.15 or 0.25. The y rows use the smaller bound
max (u+e/2) (1-2u) for the second singleton argument.
-/
def Slope (e d : ℝ) := (d = 3.1 ∧ e ≤ 0.18) ∨ d = 3.6

structure Bounds (e q d : ℝ) : Prop where
  b1 : Good 1 (q * (1-0.0091) * (1-e)) (1-(e/2)-(2.5-2.5*(0))*e) (1) (e/2) (1-(e/2)-e)
  b2 : Good 1 (q * (1-0.0091) * (1-e)) (1-(0.15)-(2.5-2.5*(0))*e) (1) (0.15) (1-(0.15)-e)
  b3 : Good 1 (q * (1-0.0091) * (1-e)) (1-(0.15)-(2.5-2.5*(1/4))*e) (1) (0.15) (1-(0.15)-e)
  b4 : Good 1 (q * (1-0.0091) * (1-e)) (1-(0.25)-(2.5-2.5*(1/4))*e) (1) (0.25) (1-(0.25)-e)
  b5 : Good 1 (q * (1-0.0091) * (1-e)) (1-(0.25)-(2.5-2.5*(1/3))*e) (1) (0.25) (1-(0.25)-e)
  b6 : Good 1 (q * (1-0.0091) * (1-e)) (1-(0.5-1.125*e)-(2.5-2.5*(1/3))*e) (1) (0.5-1.125*e) (1-(0.5-1.125*e)-e)
  b7 : Good 1 (q * (1-0.0091) * (1-e)) (0.5+e/12) (1) (0.5-e/2) (0.5-e/2)
  c1 : Good 1 (q * (1-0.0091) * (1-e)) (((1+(0.15)-(1.25-1.5*(0))*e)/3)+((0)-1/4)*e) ((23/9-125*e/27)) (0.15) (1-((1+(0.15)-(1.25-1.5*(0))*e)/3)-e/2)
  c2 : Good 1 (q * (1-0.0091) * (1-e)) (((1+(0.25)-(1.25-1.5*(1/4))*e)/3)+((1/4)-1/4)*e) ((5/3-d*e)) (0.25) (1-((1+(0.25)-(1.25-1.5*(1/4))*e)/3)-e/2)
  y1 : Good 1 (q * (1-0.0091) * (1-(e+(e))/2)) (1-(e)-e-(e)+(0)*(e/2+2*(e))) (1) (e) (1-2*(e))
  y2 : Good 1 (q * (1-0.0091) * (1-(e+(e))/2)) (1-(0.15)-e-(e)+(0)*(e/2+2*(e))) (1) (0.15) (1-2*(0.15))
  y3 : Good 1 (q * (1-0.0091) * (1-(e+(e))/2)) (1-(0.15)-e-(e)+(1/4)*(e/2+2*(e))) (1) (0.15) (1-2*(0.15))
  y4 : Good 1 (q * (1-0.0091) * (1-(e+(e))/2)) (1-(0.25)-e-(e)+(1/4)*(e/2+2*(e))) (1) (0.25) (1-2*(0.25))
  y5 : Good 1 (q * (1-0.0091) * (1-(e+(e))/2)) (1-(0.25)-e-(e)+(1/3)*(e/2+2*(e))) (1) (0.25) (1-2*(0.25))
  y6 : Good 1 (q * (1-0.0091) * (1-(e+(e))/2)) (1-(1/3-e/6)-e-(e)+(1/3)*(e/2+2*(e))) (1) (1/3-e/6) (1-2*(1/3-e/6))
  y7 : Good 1 (q * (1-0.0091) * (1-(e+(e))/2)) (1-(0.5-e/2)-e-(e)+(1/3)*(e/2+2*(e))) (1) (0.5-e/2) (0.5)
  y8 : Good 1 (q * (1-0.0091) * (1-(e+(0))/2)) (1-(0.5)-e-(0)+(1/3)*(e/2+2*(0))) (1) (0.5) (0.5+e/2)

def checks (e q d : ℚ) : Bool :=
  Record.check 1 ⟨q * (1-0.0091) * (1-e), 1-(e/2)-(2.5-2.5*(0))*e, 1, e/2, 1-(e/2)-e⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-e), 1-(0.15)-(2.5-2.5*(0))*e, 1, 0.15, 1-(0.15)-e⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-e), 1-(0.15)-(2.5-2.5*(1/4))*e, 1, 0.15, 1-(0.15)-e⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-e), 1-(0.25)-(2.5-2.5*(1/4))*e, 1, 0.25, 1-(0.25)-e⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-e), 1-(0.25)-(2.5-2.5*(1/3))*e, 1, 0.25, 1-(0.25)-e⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-e), 1-(0.5-1.125*e)-(2.5-2.5*(1/3))*e, 1, 0.5-1.125*e, 1-(0.5-1.125*e)-e⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-e), 0.5+e/12, 1, 0.5-e/2, 0.5-e/2⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-e), ((1+(0.15)-(1.25-1.5*(0))*e)/3)+((0)-1/4)*e, (23/9-125*e/27), 0.15, 1-((1+(0.15)-(1.25-1.5*(0))*e)/3)-e/2⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-e), ((1+(0.25)-(1.25-1.5*(1/4))*e)/3)+((1/4)-1/4)*e, (5/3-d*e), 0.25, 1-((1+(0.25)-(1.25-1.5*(1/4))*e)/3)-e/2⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-(e+(e))/2), 1-(e)-e-(e)+(0)*(e/2+2*(e)), 1, e, 1-2*(e)⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-(e+(e))/2), 1-(0.15)-e-(e)+(0)*(e/2+2*(e)), 1, 0.15, 1-2*(0.15)⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-(e+(e))/2), 1-(0.15)-e-(e)+(1/4)*(e/2+2*(e)), 1, 0.15, 1-2*(0.15)⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-(e+(e))/2), 1-(0.25)-e-(e)+(1/4)*(e/2+2*(e)), 1, 0.25, 1-2*(0.25)⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-(e+(e))/2), 1-(0.25)-e-(e)+(1/3)*(e/2+2*(e)), 1, 0.25, 1-2*(0.25)⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-(e+(e))/2), 1-(1/3-e/6)-e-(e)+(1/3)*(e/2+2*(e)), 1, 1/3-e/6, 1-2*(1/3-e/6)⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-(e+(e))/2), 1-(0.5-e/2)-e-(e)+(1/3)*(e/2+2*(e)), 1, 0.5-e/2, 0.5⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-(e+(0))/2), 1-(0.5)-e-(0)+(1/3)*(e/2+2*(0)), 1, 0.5, 0.5+e/2⟩

theorem checks_bounds {e q d : ℚ} (h : checks e q d = true) : Bounds e q d := by
  simp only [checks,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b1,b2⟩,b3⟩,b4⟩,b5⟩,b6⟩,b7⟩,c1⟩,c2⟩,y1⟩,y2⟩,y3⟩,y4⟩,y5⟩,y6⟩,y7⟩,y8⟩ := h
  constructor
  · have hx := from_record b1
    push_cast at hx
    exact hx
  · have hx := from_record b2
    push_cast at hx
    exact hx
  · have hx := from_record b3
    push_cast at hx
    exact hx
  · have hx := from_record b4
    push_cast at hx
    exact hx
  · have hx := from_record b5
    push_cast at hx
    exact hx
  · have hx := from_record b6
    push_cast at hx
    exact hx
  · have hx := from_record b7
    push_cast at hx
    exact hx
  · have hx := from_record c1
    push_cast at hx
    exact hx
  · have hx := from_record c2
    push_cast at hx
    exact hx
  · have hx := from_record y1
    push_cast at hx
    exact hx
  · have hx := from_record y2
    push_cast at hx
    exact hx
  · have hx := from_record y3
    push_cast at hx
    exact hx
  · have hx := from_record y4
    push_cast at hx
    exact hx
  · have hx := from_record y5
    push_cast at hx
    exact hx
  · have hx := from_record y6
    push_cast at hx
    exact hx
  · have hx := from_record y7
    push_cast at hx
    exact hx
  · have hx := from_record y8
    push_cast at hx
    exact hx

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.checks_bounds
