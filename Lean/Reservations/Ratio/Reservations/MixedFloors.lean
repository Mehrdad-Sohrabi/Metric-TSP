import Reservations.MixedInputs
import Reservations.MixedFloorRow00
import Reservations.MixedFloorRow01
import Reservations.MixedFloorRow02
import Reservations.MixedFloorRow03
import Reservations.MixedFloorRow04
import Reservations.MixedFloorRow05
import Reservations.MixedFloorRow06
import Reservations.MixedFloorRow07
import Reservations.MixedFloorRow08
import Reservations.MixedFloorRow09
import Reservations.MixedFloorRow10
import Reservations.MixedFloorRow11
import Reservations.MixedFloorRow12
import Reservations.MixedFloorRow13
import Reservations.MixedFloorRow14
import Reservations.MixedFloorRow15
import Reservations.MixedFloorRow16
import Reservations.MixedFloorRow17
import Reservations.MixedFloorRow18
import Reservations.MixedFloorRow19
import Reservations.MixedFloorRow20
import Reservations.MixedFloorRow21

/-! All 22 mixed endpoints, 25 floors per endpoint, 48 outcomes and 64 entries
per matrix. Each comparison includes both coordinate mixtures. -/
namespace Reservations.Exterior.CertKernel.Mixed
open ScaleCheck
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

private def AllRows : List (Spec × Endpoint) → Prop
  | [] => True
  | p :: ps => AllFloors p ∧ AllRows ps

private theorem each_row {l : List (Spec × Endpoint)} (h : AllRows l) :
    ∀ p ∈ l, AllFloors p := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rw [AllRows] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact ih h.2 q hq

theorem floors : ∀ p ∈ inputs, ∀ t ∈ p.2.tab0 :: p.2.tabs, AtFloor (decodeM p.1) t := by
  apply each_row
  exact ⟨floor00,floor01,floor02,floor03,floor04,floor05,floor06,floor07,floor08,floor09,floor10,floor11,floor12,floor13,floor14,floor15,floor16,floor17,floor18,floor19,floor20,floor21,trivial⟩

end Reservations.Exterior.CertKernel.Mixed
#print axioms Reservations.Exterior.CertKernel.Mixed.floors
