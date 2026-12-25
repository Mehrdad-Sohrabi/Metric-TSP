import Reservations.UltraVerify
import Reservations.MixInput15
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables15 : Tables data15 dataPacked15 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
