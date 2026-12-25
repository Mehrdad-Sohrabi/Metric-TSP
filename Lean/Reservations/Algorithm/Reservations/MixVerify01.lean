import Reservations.UltraVerify
import Reservations.MixInput01
namespace Reservations.Exterior.CertKernel.Mixed
open Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables01 : Tables data01 dataPacked01 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Mixed
