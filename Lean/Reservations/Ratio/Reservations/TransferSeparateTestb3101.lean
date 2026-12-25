import Reservations.TransferSeparateWitness
namespace Reservations.Selection.System.Transfer.Separate
open Parity
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
theorem test_b3101 : ∀ c f h k w t : F, test .b3101 (recipe .b3101) c f h k w t = true := by
  decide +kernel

end Reservations.Selection.System.Transfer.Separate
