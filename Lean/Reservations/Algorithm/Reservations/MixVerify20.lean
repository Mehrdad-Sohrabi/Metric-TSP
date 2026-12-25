import Reservations.UltraVerify
import Reservations.MixInput20
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables20 : Tables data20 dataPacked20 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
