import Reservations.UltraVerify
import Reservations.MixInput09
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables09 : Tables data09 dataPacked09 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
