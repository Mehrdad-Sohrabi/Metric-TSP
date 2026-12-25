import Reservations.UltraVerify
import Reservations.MixInput13
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables13 : Tables data13 dataPacked13 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
