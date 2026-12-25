import Reservations.MixedJobs.BatchM14V000
import Reservations.MixedJobs.BatchM14V032

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole14 : AllRows data14 :=
  ⟨dataPacked14,tables14,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM14V000
  spanM14V008)
  (join 16 8 8
  spanM14V016
  spanM14V024))
  (join 32 16 24
  (join 32 8 8
  spanM14V032
  spanM14V040)
  (join 48 8 16
  spanM14V048
  (join 56 8 8
  spanM14V056
  spanM14V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM14V072
  spanM14V080)
  (join 88 8 8
  spanM14V088
  spanM14V096))
  (join 104 16 21
  (join 104 8 8
  spanM14V104
  spanM14V112)
  (join 120 8 13
  spanM14V120
  (join 128 8 5
  spanM14V128
  spanM14V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
