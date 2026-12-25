import Reservations.UltraVerify
import Reservations.UltraInput09
namespace Reservations.Exterior.CertKernel.Ultra
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tables09 : Tables data09 dataPacked09 :=
  verify_sound (by decide +kernel)
end Reservations.Exterior.CertKernel.Ultra
