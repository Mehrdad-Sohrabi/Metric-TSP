import Reservations.UltraVerify
import Reservations.MixInput04
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables04 : Tables data04 dataPacked04 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
