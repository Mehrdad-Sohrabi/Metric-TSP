import Reservations.UltraVerify
import Reservations.MixInput05
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables05 : Tables data05 dataPacked05 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
