import Reservations.MixedJobs.BatchM11V000
import Reservations.MixedJobs.BatchM11V056

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole11 : AllRows data11 :=
  ⟨dataPacked11,tables11,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM11V000
  spanM11V008)
  (join 16 8 8
  spanM11V016
  spanM11V024))
  (join 32 16 24
  (join 32 8 8
  spanM11V032
  spanM11V040)
  (join 48 8 16
  spanM11V048
  (join 56 8 8
  spanM11V056
  spanM11V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM11V072
  spanM11V080)
  (join 88 8 8
  spanM11V088
  spanM11V096))
  (join 104 16 21
  (join 104 8 8
  spanM11V104
  spanM11V112)
  (join 120 8 13
  spanM11V120
  (join 128 8 5
  spanM11V128
  spanM11V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
