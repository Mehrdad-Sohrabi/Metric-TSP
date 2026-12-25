import Reservations.UltraVerify
import Reservations.MixInput16
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables16 : Tables data16 dataPacked16 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
