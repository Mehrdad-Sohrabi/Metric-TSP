import Reservations.CertReduction
import Reservations.CertHeaders
import Reservations.CertificateAssembly

/-!
# The graph conclusion from the frozen nonmixed calculation

`FrozenFloors` and `FrozenNodes` are finite arithmetic requirements.
The two curvature estimates are analytic requirements. The signed and
joint payment hypotheses concern different parts of the proof.
-/
namespace Reservations.Exterior.CertKernel
open PanelChart

def FrozenFloors : Prop :=
  ∀ p ∈ frozen, ∀ T ∈ p.2.tab0 :: p.2.tabs, AtFloor (decode p.1) T

def FrozenNodes : Prop := ∀ p ∈ frozen, NodeChecks p.2

theorem finite_of_frozen (floors : FrozenFloors) (nodes : FrozenNodes) : finiteChecks := by
  intro t ht
  rw [← frozen_order] at ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hdr,low,hb,ha⟩ := frozen_metadata p hp
  exact ⟨p.2,⟨hdr,low,hb,ha,floors p hp⟩,nodes p hp⟩

theorem endpoints_of_frozen (floors : FrozenFloors) (nodes : FrozenNodes)
    (mean : meanEstimates) (recip : reciprocalEstimates) : Endpoints :=
  endpoints_of_grid (finite_of_frozen floors nodes) mean recip

end Reservations.Exterior.CertKernel

namespace Reservations.Assembly
open TSPGap RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed Exterior.CertKernel

theorem gap_of_frozen (floors : FrozenFloors) (nodes : FrozenNodes)
    (mean : meanEstimates) (recip : reciprocalEstimates)
    (signed : PaperSignedOpen) (pay : JointPaymentOpen) :
    integralityRatio Set.univ < advertised :=
  gap_of_endpoints (endpoints_of_frozen floors nodes mean recip) signed pay

theorem draft_of_frozen (floors : FrozenFloors) (nodes : FrozenNodes)
    (mean : meanEstimates) (recip : reciprocalEstimates)
    (signed : PaperSignedOpen) (pay : JointPaymentOpen) {n : ℕ} {c x : Vec n}
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  draft_of_endpoints (endpoints_of_frozen floors nodes mean recip) signed pay hn hc hx

end Reservations.Assembly
