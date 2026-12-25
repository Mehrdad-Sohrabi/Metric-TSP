import Reservations.UltraVerify
import Reservations.UltraInput19
namespace Reservations.Exterior.CertKernel.Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables19 : Tables data19 dataPacked19 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Ultra
