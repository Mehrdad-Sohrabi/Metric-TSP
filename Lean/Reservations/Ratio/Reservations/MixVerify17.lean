import Reservations.UltraVerify
import Reservations.MixInput17
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables17 : Tables data17 dataPacked17 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
