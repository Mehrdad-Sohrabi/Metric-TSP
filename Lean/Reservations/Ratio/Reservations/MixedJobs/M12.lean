import Reservations.MixedJobs.BatchM12V000
import Reservations.MixedJobs.BatchM12V048

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole12 : AllRows data12 :=
  ⟨dataPacked12,tables12,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM12V000
  spanM12V008)
  (join 16 8 8
  spanM12V016
  spanM12V024))
  (join 32 16 24
  (join 32 8 8
  spanM12V032
  spanM12V040)
  (join 48 8 16
  spanM12V048
  (join 56 8 8
  spanM12V056
  spanM12V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM12V072
  spanM12V080)
  (join 88 8 8
  spanM12V088
  spanM12V096))
  (join 104 16 21
  (join 104 8 8
  spanM12V104
  spanM12V112)
  (join 120 8 13
  spanM12V120
  (join 128 8 5
  spanM12V128
  spanM12V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
