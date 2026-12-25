import Reservations.MixedJobs.BatchM18V000
import Reservations.MixedJobs.BatchM18V032

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole18 : AllRows data18 :=
  ⟨dataPacked18,tables18,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM18V000
  spanM18V008)
  (join 16 8 8
  spanM18V016
  spanM18V024))
  (join 32 16 24
  (join 32 8 8
  spanM18V032
  spanM18V040)
  (join 48 8 16
  spanM18V048
  (join 56 8 8
  spanM18V056
  spanM18V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM18V072
  spanM18V080)
  (join 88 8 8
  spanM18V088
  spanM18V096))
  (join 104 16 21
  (join 104 8 8
  spanM18V104
  spanM18V112)
  (join 120 8 13
  spanM18V120
  (join 128 8 5
  spanM18V128
  spanM18V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
