import Reservations.UltraVerify
import Reservations.MixInput10
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables10 : Tables data10 dataPacked10 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
