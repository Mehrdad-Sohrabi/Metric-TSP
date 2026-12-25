import Reservations.MixedJobs.BatchM16V000
import Reservations.MixedJobs.BatchM16V048

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole16 : AllRows data16 :=
  ⟨dataPacked16,tables16,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM16V000
  spanM16V008)
  (join 16 8 8
  spanM16V016
  spanM16V024))
  (join 32 16 24
  (join 32 8 8
  spanM16V032
  spanM16V040)
  (join 48 8 16
  spanM16V048
  (join 56 8 8
  spanM16V056
  spanM16V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM16V072
  spanM16V080)
  (join 88 8 8
  spanM16V088
  spanM16V096))
  (join 104 16 21
  (join 104 8 8
  spanM16V104
  spanM16V112)
  (join 120 8 13
  spanM16V120
  (join 128 8 5
  spanM16V128
  spanM16V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
