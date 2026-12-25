import Reservations.CertGridAssembly
import Reservations.FloorRow00
import Reservations.FloorRow01
import Reservations.FloorRow02
import Reservations.FloorRow03
import Reservations.FloorRow04
import Reservations.FloorRow05
import Reservations.FloorRow06
import Reservations.FloorRow07
import Reservations.FloorRow08
import Reservations.FloorRow09
import Reservations.FloorRow10
import Reservations.FloorRow11
import Reservations.FloorRow12
import Reservations.FloorRow13
import Reservations.FloorRow14
import Reservations.FloorRow15
import Reservations.FloorRow16
import Reservations.FloorRow17
import Reservations.FloorRow18
import Reservations.FloorRow19
import Reservations.FloorRow20

/-! All 21 endpoints, 29 floors per endpoint, 48 outcomes and 64 entries
per matrix. Each comparison includes both coordinate mixtures. -/
namespace Reservations.Exterior.CertKernel
open Floor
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

theorem frozen_floors : FrozenFloors := by
  apply each_row
  exact ⟨floor00,floor01,floor02,floor03,floor04,floor05,floor06,floor07,floor08,floor09,floor10,floor11,floor12,floor13,floor14,floor15,floor16,floor17,floor18,floor19,floor20,trivial⟩

end Reservations.Exterior.CertKernel
#print axioms Reservations.Exterior.CertKernel.frozen_floors
