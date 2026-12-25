import Reservations.UltraVerify
import Reservations.UltraInput13
namespace Reservations.Exterior.CertKernel.Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables13 : Tables data13 dataPacked13 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Ultra
