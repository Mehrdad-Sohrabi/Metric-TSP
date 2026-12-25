import Reservations.MixedJobs.BatchM00V000
import Reservations.MixedJobs.BatchM00V008

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole00 : AllRows data00 :=
  ⟨dataPacked00,tables00,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM00V000
  spanM00V008)
  (join 16 8 8
  spanM00V016
  spanM00V024))
  (join 32 16 24
  (join 32 8 8
  spanM00V032
  spanM00V040)
  (join 48 8 16
  spanM00V048
  (join 56 8 8
  spanM00V056
  spanM00V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM00V072
  spanM00V080)
  (join 88 8 8
  spanM00V088
  spanM00V096))
  (join 104 16 21
  (join 104 8 8
  spanM00V104
  spanM00V112)
  (join 120 8 13
  spanM00V120
  (join 128 8 5
  spanM00V128
  spanM00V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
