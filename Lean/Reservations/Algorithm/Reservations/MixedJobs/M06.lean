import Reservations.MixedJobs.BatchM06V000
import Reservations.MixedJobs.BatchM06V080

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole06 : AllRows data06 :=
  ⟨dataPacked06,tables06,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM06V000
  spanM06V008)
  (join 16 8 8
  spanM06V016
  spanM06V024))
  (join 32 16 24
  (join 32 8 8
  spanM06V032
  spanM06V040)
  (join 48 8 16
  spanM06V048
  (join 56 8 8
  spanM06V056
  spanM06V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM06V072
  spanM06V080)
  (join 88 8 8
  spanM06V088
  spanM06V096))
  (join 104 16 21
  (join 104 8 8
  spanM06V104
  spanM06V112)
  (join 120 8 13
  spanM06V120
  (join 128 8 5
  spanM06V128
  spanM06V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
