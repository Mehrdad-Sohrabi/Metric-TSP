import Reservations.UltraVerify
import Reservations.MixInput00
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables00 : Tables data00 dataPacked00 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
