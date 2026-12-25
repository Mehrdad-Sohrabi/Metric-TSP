import Reservations.UltraVerify
import Reservations.MixInput12
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables12 : Tables data12 dataPacked12 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
