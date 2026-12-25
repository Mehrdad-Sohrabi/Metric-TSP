import Reservations.UltraVerify
import Reservations.MixInput02
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables02 : Tables data02 dataPacked02 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
