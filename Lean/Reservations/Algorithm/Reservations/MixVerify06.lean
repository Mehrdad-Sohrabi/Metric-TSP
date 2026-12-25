import Reservations.UltraVerify
import Reservations.MixInput06
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables06 : Tables data06 dataPacked06 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
