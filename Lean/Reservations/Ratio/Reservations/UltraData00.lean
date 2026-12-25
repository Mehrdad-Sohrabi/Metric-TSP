import Reservations.UltraVerify
import Reservations.UltraInput00
namespace Reservations.Exterior.CertKernel.Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables00 : Tables data00 dataPacked00 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Ultra
