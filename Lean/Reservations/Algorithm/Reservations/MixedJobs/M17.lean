import Reservations.MixedJobs.BatchM17V000
import Reservations.MixedJobs.BatchM17V048

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole17 : AllRows data17 :=
  ⟨dataPacked17,tables17,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM17V000
  spanM17V008)
  (join 16 8 8
  spanM17V016
  spanM17V024))
  (join 32 16 24
  (join 32 8 8
  spanM17V032
  spanM17V040)
  (join 48 8 16
  spanM17V048
  (join 56 8 8
  spanM17V056
  spanM17V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM17V072
  spanM17V080)
  (join 88 8 8
  spanM17V088
  spanM17V096))
  (join 104 16 21
  (join 104 8 8
  spanM17V104
  spanM17V112)
  (join 120 8 13
  spanM17V120
  (join 128 8 5
  spanM17V128
  spanM17V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
