import Reservations.UltraVerify
import Reservations.MixInput21
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables21 : Tables data21 dataPacked21 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
