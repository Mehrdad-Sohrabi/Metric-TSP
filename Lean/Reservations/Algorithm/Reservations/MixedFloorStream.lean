import Reservations.MixedFloorSound
import Reservations.FloorFast

/-! The two lists must have exactly the same length. All entries must pass
both the scale test and the full matrix comparison. -/
namespace Reservations.Exterior.CertKernel.Mixed.ScaleCheck
open PanelChart Reservations.Exterior.CertKernel.Floor

def certify (s : Spec) : List Units → List TB → Bool
  | u::w, t::ts => scale s t.low u && packed u t && certify s w ts
  | [], [] => true
  | _, _ => false

theorem certify_eq (s : Spec) (w : List Units) (ts : List TB) :
    certify s w ts = check s w ts := by
  induction w generalizing ts with
  | nil => cases ts <;> rfl
  | cons u w ih =>
    cases ts with
    | nil => rfl
    | cons t ts => rw [certify, check, packed_eq, ih]

def AllFloors (p : Spec × Endpoint) : Prop :=
  ∀ T ∈ p.2.tab0 :: p.2.tabs, AtFloor (decodeM p.1) T

theorem certified {p : Spec × Endpoint} {w : List Units}
    (h : certify p.1 w (p.2.tab0 :: p.2.tabs) = true) : AllFloors p :=
  check_sound ((certify_eq _ _ _).symm.trans h)

end Reservations.Exterior.CertKernel.Mixed.ScaleCheck
