import Reservations.UltraVerify
import Reservations.MixInput08
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables08 : Tables data08 dataPacked08 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
