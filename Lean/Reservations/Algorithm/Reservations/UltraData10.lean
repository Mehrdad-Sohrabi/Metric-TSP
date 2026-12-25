import Reservations.UltraVerify
import Reservations.UltraInput10
namespace Reservations.Exterior.CertKernel.Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables10 : Tables data10 dataPacked10 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Ultra
