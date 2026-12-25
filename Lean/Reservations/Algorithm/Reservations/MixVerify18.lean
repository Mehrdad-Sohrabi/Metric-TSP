import Reservations.UltraVerify
import Reservations.MixInput18
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables18 : Tables data18 dataPacked18 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
