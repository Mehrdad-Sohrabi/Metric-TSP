import Reservations.UltraVerify
import Reservations.UltraInput12
namespace Reservations.Exterior.CertKernel.Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables12 : Tables data12 dataPacked12 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Ultra
