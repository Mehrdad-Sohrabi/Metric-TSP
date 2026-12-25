import Reservations.UltraVerify
import Reservations.UltraInput18
namespace Reservations.Exterior.CertKernel.Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables18 : Tables data18 dataPacked18 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Ultra
