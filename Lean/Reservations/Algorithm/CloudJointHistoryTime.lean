import CloudJointHistory
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-! # The sequential solver preserves polynomial running time

A probe takes the instance and the list of earlier answers and returns
the parity pair at the new position. The growth bound holds even for
histories that cannot arise on a valid instance. -/
namespace Reservations.Paper.Cable
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1200000

abbrev bitCode := encPair encBool encBool
abbrev historyCode := encList bitCode

theorem bit_length (b : Bits) :
    (bitCode b).length = (bitCode (false,false)).length := by
  obtain ⟨x,y⟩ := b
  cases x <;> cases y <;> rfl

section
attribute [local irreducible] encPair encUnary encList

variable {α : Type} {e : α ↪ List Bool}
    {count : α → ℕ} {probe : α × History → Bits}

theorem compute_poly
    (hc : ComputableInPolyTime count e encUnary)
    (hp : ComputableInPolyTime probe (encPair e historyCode) bitCode) :
    ComputableInPolyTime (compute count probe) e historyCode := by
  have bound : ComputableInPolyTime (fun _ : α => [(false,false)]) e historyCode :=
    const [(false,false)]
  refine iterateWithInput_of_bounded_growth (step:=step probe) hc (const [])
    ((cons bitCode).comp (hp.prod (snd e historyCode)))
    (growth:=fun _ => (historyCode [(false,false)]).length)
    ⟨bound.polyBounded_length,?_⟩
  intro a s
  simp only [step,historyCode,encList_cons,List.length_append,length_frame,encList_nil,
    List.length_nil,bit_length]
  omega

end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.compute_poly
