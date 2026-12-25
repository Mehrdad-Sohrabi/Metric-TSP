import Reservations.MixedJobs.BatchM21V000
import Reservations.MixedJobs.BatchM21V056

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole21 : AllRows data21 :=
  ⟨dataPacked21,tables21,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM21V000
  spanM21V008)
  (join 16 8 8
  spanM21V016
  spanM21V024))
  (join 32 16 24
  (join 32 8 8
  spanM21V032
  spanM21V040)
  (join 48 8 16
  spanM21V048
  (join 56 8 8
  spanM21V056
  spanM21V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM21V072
  spanM21V080)
  (join 88 8 8
  spanM21V088
  spanM21V096))
  (join 104 16 21
  (join 104 8 8
  spanM21V104
  spanM21V112)
  (join 120 8 13
  spanM21V120
  (join 128 8 5
  spanM21V128
  spanM21V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
