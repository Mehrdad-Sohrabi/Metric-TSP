import Reservations.MixedJobs.BatchM19V000
import Reservations.MixedJobs.BatchM19V016

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole19 : AllRows data19 :=
  ⟨dataPacked19,tables19,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM19V000
  spanM19V008)
  (join 16 8 8
  spanM19V016
  spanM19V024))
  (join 32 16 24
  (join 32 8 8
  spanM19V032
  spanM19V040)
  (join 48 8 16
  spanM19V048
  (join 56 8 8
  spanM19V056
  spanM19V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM19V072
  spanM19V080)
  (join 88 8 8
  spanM19V088
  spanM19V096))
  (join 104 16 21
  (join 104 8 8
  spanM19V104
  spanM19V112)
  (join 120 8 13
  spanM19V120
  (join 128 8 5
  spanM19V128
  spanM19V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
