import Reservations.UltraVerify
import Reservations.UltraInput11
namespace Reservations.Exterior.CertKernel.Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables11 : Tables data11 dataPacked11 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Ultra
