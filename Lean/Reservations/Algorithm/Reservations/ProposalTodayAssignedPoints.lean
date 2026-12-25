import Reservations.ProposalTodayConvex
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
open Vertex
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

/-! # Assigned endpoints for §8

The width break is (0.845-l)/2. The flag f selects its position relative
to m=0.25. The b rows have full reserve denominator one. The c rows
apply at the width break. The y rows handle the second branch.
-/
structure Points (l e q c η f A B : ℝ) : Prop where
  b1 : Good 1 (q*(1-0.0091)*(1-e/2)*c) (1-(e/2+e/2)-e+(0)*e/2) (1) (e/2) (1-(e/2)-e)
  b2 : Good 1 (q*(1-0.0091)*(1-e/2)*c) (1-(0.15+e/2)-e+(0)*e/2) (1) (0.15) (1-(0.15)-e)
  b3 : Good 1 (q*(1-0.0091)*(1-e/2)*c) (1-(0.15+e/2)-e+(1/4)*e/2) (1) (0.15) (1-(0.15)-e)
  b4 : Good 1 (q*(1-0.0091)*(1-e/2)*c) (1-((0.25+f*((((0.845-l)/2)-e/2)-0.25))+e/2)-e+(1/4)*e/2) (1) ((0.25+f*((((0.845-l)/2)-e/2)-0.25))) (1-((0.25+f*((((0.845-l)/2)-e/2)-0.25)))-e)
  b5 : Good 1 (q*(1-0.0091)*(1-e/2)*c) (1-((0.25+f*((((0.845-l)/2)-e/2)-0.25))+e/2)-e+((1/3-f/12))*e/2) (1) ((0.25+f*((((0.845-l)/2)-e/2)-0.25))) (1-((0.25+f*((((0.845-l)/2)-e/2)-0.25)))-e)
  b6 : Good 1 (q*(1-0.0091)*(1-e/2)*c*η) (1-((((0.845-l)/2)-e/2)+e/2)-e+((1/3-f/12))*e/2) (1) ((((0.845-l)/2)-e/2)) (1-((((0.845-l)/2)-e/2))-e)
  b7 : Good 1 (q*(1-0.0091)*(1-e/2)*c) (1-(0.5-e/2+e/2)-e+((1/3-f/12))*e/2) (((1-2.5*l)/(0.845-3.5*l))) (0.5-e/2) (1-(0.5-e/2)-e)
  c1 : Good 1 (q*(1-0.0091)*(1-e/2)*c) (1-2*((0.845-l)/2)+(0.15)+((0)/2-1/2)*e) (A) (0.15) (1-((0.845-l)/2)-e/2)
  c2 : Good 1 (q*(1-0.0091)*(1-e/2)*c) (1-2*((0.845-l)/2)+((0.25+f*((((0.845-l)/2)-e/2)-0.25)))+((1/4)/2-1/2)*e) (B) ((0.25+f*((((0.845-l)/2)-e/2)-0.25))) (1-((0.845-l)/2)-e/2)
  y1 : Good 1 (q*(1-0.0091)*(1-e/2)) (1-(e)-e+(0)*e/2) (1) (e) (1-2*(e))
  y2 : Good 1 (q*(1-0.0091)*(1-e/2)) (1-(0.15)-e+(0)*e/2) (1) (0.15) (1-2*(0.15))
  y3 : Good 1 (q*(1-0.0091)*(1-e/2)) (1-(0.15)-e+(1/4)*e/2) (1) (0.15) (1-2*(0.15))
  y4 : Good 1 (q*(1-0.0091)*(1-e/2)) (1-(0.25)-e+(1/4)*e/2) (1) (0.25) (1-2*(0.25))
  y5 : Good 1 (q*(1-0.0091)*(1-e/2)) (1-(0.25)-e+(1/3)*e/2) (1) (0.25) (1-2*(0.25))
  y6 : Good 1 (q*(1-0.0091)*(1-e/2)) (1-(1/3-e/6)-e+(1/3)*e/2) (1) (1/3-e/6) (1-2*(1/3-e/6))
  y7 : Good 1 (q*(1-0.0091)*(1-e/2)) (1-(((0.845-l)/2))-e+(1/3)*e/2) (1) (((0.845-l)/2)) (((0.845-l)/2)+e/2)
  y8 : Good 1 (q*(1-0.0091)*(1-e/2)) (1-(0.5)-e+(1/3)*e/2) (((1-2.5*l)/(0.845-3.5*l))) (0.5) (0.5+e/2)

def test (l e q c η f A B : ℚ) : Bool :=
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2)*c,1-(e/2+e/2)-e+(0)*e/2,1,e/2,1-(e/2)-e⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2)*c,1-(0.15+e/2)-e+(0)*e/2,1,0.15,1-(0.15)-e⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2)*c,1-(0.15+e/2)-e+(1/4)*e/2,1,0.15,1-(0.15)-e⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2)*c,1-((0.25+f*((((0.845-l)/2)-e/2)-0.25))+e/2)-e+(1/4)*e/2,1,(0.25+f*((((0.845-l)/2)-e/2)-0.25)),1-((0.25+f*((((0.845-l)/2)-e/2)-0.25)))-e⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2)*c,1-((0.25+f*((((0.845-l)/2)-e/2)-0.25))+e/2)-e+((1/3-f/12))*e/2,1,(0.25+f*((((0.845-l)/2)-e/2)-0.25)),1-((0.25+f*((((0.845-l)/2)-e/2)-0.25)))-e⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2)*c*η,1-((((0.845-l)/2)-e/2)+e/2)-e+((1/3-f/12))*e/2,1,(((0.845-l)/2)-e/2),1-((((0.845-l)/2)-e/2))-e⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2)*c,1-(0.5-e/2+e/2)-e+((1/3-f/12))*e/2,((1-2.5*l)/(0.845-3.5*l)),0.5-e/2,1-(0.5-e/2)-e⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2)*c,1-2*((0.845-l)/2)+(0.15)+((0)/2-1/2)*e,A,0.15,1-((0.845-l)/2)-e/2⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2)*c,1-2*((0.845-l)/2)+((0.25+f*((((0.845-l)/2)-e/2)-0.25)))+((1/4)/2-1/2)*e,B,(0.25+f*((((0.845-l)/2)-e/2)-0.25)),1-((0.845-l)/2)-e/2⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2),1-(e)-e+(0)*e/2,1,e,1-2*(e)⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2),1-(0.15)-e+(0)*e/2,1,0.15,1-2*(0.15)⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2),1-(0.15)-e+(1/4)*e/2,1,0.15,1-2*(0.15)⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2),1-(0.25)-e+(1/4)*e/2,1,0.25,1-2*(0.25)⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2),1-(0.25)-e+(1/3)*e/2,1,0.25,1-2*(0.25)⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2),1-(1/3-e/6)-e+(1/3)*e/2,1,1/3-e/6,1-2*(1/3-e/6)⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2),1-(((0.845-l)/2))-e+(1/3)*e/2,1,((0.845-l)/2),((0.845-l)/2)+e/2⟩ &&
  Record.check 1 ⟨q*(1-0.0091)*(1-e/2),1-(0.5)-e+(1/3)*e/2,((1-2.5*l)/(0.845-3.5*l)),0.5,0.5+e/2⟩

theorem checked {l e q c η f A B : ℚ} (h : test l e q c η f A B = true) :
    Points l e q c η f A B := by
  simp only [test,Bool.and_eq_true] at h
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

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.checked
