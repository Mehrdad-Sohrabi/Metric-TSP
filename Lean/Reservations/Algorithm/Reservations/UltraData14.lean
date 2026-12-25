import Reservations.UltraVerify
import Reservations.UltraInput14
namespace Reservations.Exterior.CertKernel.Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables14 : Tables data14 dataPacked14 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Ultra
