import Reservations.ProposalTodayBase

noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Vertex
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000

/-! # Endpoints for the width cap 0.28 in §8 -/
structure Cap (e q : ℝ) : Prop where
  b1 : Good 1 (q * (1-0.0091) * (1-e)) (1-(e/2)-(2.5-2.5*(0))*e) (1) (e/2) (1-(e/2)-e)
  b2 : Good 1 (q * (1-0.0091) * (1-e)) (1-(0.15)-(2.5-2.5*(0))*e) (1) (0.15) (1-(0.15)-e)
  b3 : Good 1 (q * (1-0.0091) * (1-e)) (1-(0.15)-(2.5-2.5*(1/4))*e) (1) (0.15) (1-(0.15)-e)
  tip : Good 1 (q * (1-0.0091) * (1-e)) (1-(0.28-e/2)-(2.5-2.5*(1/4))*e) (1) (0.28-e/2) (1-(0.28-e/2)-e)
  short : Good 1 (q * (1-0.0091) * (1-e)) (0.59-1.5*e) (1.75) (0.15) (0.72-e/2)
  y1 : Good 1 (q * (1-0.0091) * (1-(e+(e))/2)) (1-(e)-e-(e)+(0)*(e/2+2*(e))) (1) (e) (1-2*(e))
  y2 : Good 1 (q * (1-0.0091) * (1-(e+(e))/2)) (1-(0.15)-e-(e)+(0)*(e/2+2*(e))) (1) (0.15) (1-2*(0.15))
  y3 : Good 1 (q * (1-0.0091) * (1-(e+(e))/2)) (1-(0.15)-e-(e)+(1/4)*(e/2+2*(e))) (1) (0.15) (1-2*(0.15))
  y4 : Good 1 (q * (1-0.0091) * (1-(e+(e))/2)) (1-(0.25)-e-(e)+(1/4)*(e/2+2*(e))) (1) (0.25) (1-2*(0.25))
  y5 : Good 1 (q * (1-0.0091) * (1-(e+(e))/2)) (1-(0.25)-e-(e)+(1/3)*(e/2+2*(e))) (1) (0.25) (1-2*(0.25))
  y6 : Good 1 (q * (1-0.0091) * (1-(e+(e))/2)) (1-(0.28)-e-(e)+(1/3)*(e/2+2*(e))) (1) (0.28) (1-2*(0.28))

def capTests (e q : ℚ) : Bool :=
  Record.check 1 ⟨q * (1-0.0091) * (1-e), 1-(e/2)-(2.5-2.5*(0))*e, 1, e/2, 1-(e/2)-e⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-e), 1-(0.15)-(2.5-2.5*(0))*e, 1, 0.15, 1-(0.15)-e⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-e), 1-(0.15)-(2.5-2.5*(1/4))*e, 1, 0.15, 1-(0.15)-e⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-e), 1-(0.28-e/2)-(2.5-2.5*(1/4))*e, 1, 0.28-e/2, 1-(0.28-e/2)-e⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-e), 0.59-1.5*e, 1.75, 0.15, 0.72-e/2⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-(e+(e))/2), 1-(e)-e-(e)+(0)*(e/2+2*(e)), 1, e, 1-2*(e)⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-(e+(e))/2), 1-(0.15)-e-(e)+(0)*(e/2+2*(e)), 1, 0.15, 1-2*(0.15)⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-(e+(e))/2), 1-(0.15)-e-(e)+(1/4)*(e/2+2*(e)), 1, 0.15, 1-2*(0.15)⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-(e+(e))/2), 1-(0.25)-e-(e)+(1/4)*(e/2+2*(e)), 1, 0.25, 1-2*(0.25)⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-(e+(e))/2), 1-(0.25)-e-(e)+(1/3)*(e/2+2*(e)), 1, 0.25, 1-2*(0.25)⟩ &&
  Record.check 1 ⟨q * (1-0.0091) * (1-(e+(e))/2), 1-(0.28)-e-(e)+(1/3)*(e/2+2*(e)), 1, 0.28, 1-2*(0.28)⟩

theorem capTests_bounds {e q : ℚ} (h : capTests e q = true) : Cap e q := by
  simp only [capTests,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b1,b2⟩,b3⟩,tip⟩,short⟩,y1⟩,y2⟩,y3⟩,y4⟩,y5⟩,y6⟩ := h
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
  · have hx := from_record tip
    push_cast at hx
    exact hx
  · have hx := from_record short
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

theorem Cap.interval {q e l r : ℝ} (L : Cap l q) (R : Cap r q)
    (hl : l ≤ e) (hr : e ≤ r) : Cap e q := by
  obtain ⟨t,ht,hu,rfl⟩ := weights hl hr
  constructor
  · convert (L.b1).mix R.b1 zero_lt_one ht hu using 1 <;> ring
  · convert (L.b2).mix R.b2 zero_lt_one ht hu using 1 <;> ring
  · convert (L.b3).mix R.b3 zero_lt_one ht hu using 1 <;> ring
  · convert (L.tip).mix R.tip zero_lt_one ht hu using 1 <;> ring
  · convert (L.short).mix R.short zero_lt_one ht hu using 1 <;> ring
  · convert (L.y1).mix R.y1 zero_lt_one ht hu using 1 <;> ring
  · convert (L.y2).mix R.y2 zero_lt_one ht hu using 1 <;> ring
  · convert (L.y3).mix R.y3 zero_lt_one ht hu using 1 <;> ring
  · convert (L.y4).mix R.y4 zero_lt_one ht hu using 1 <;> ring
  · convert (L.y5).mix R.y5 zero_lt_one ht hu using 1 <;> ring
  · convert (L.y6).mix R.y6 zero_lt_one ht hu using 1 <;> ring

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Cap.interval
