import Reservations.UltraVerify
import Reservations.MixInput03
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables03 : Tables data03 dataPacked03 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
