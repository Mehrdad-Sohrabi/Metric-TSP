import Reservations.MixedJobs.BatchM05V000
import Reservations.MixedJobs.BatchM05V088

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole05 : AllRows data05 :=
  ⟨dataPacked05,tables05,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM05V000
  spanM05V008)
  (join 16 8 8
  spanM05V016
  spanM05V024))
  (join 32 16 24
  (join 32 8 8
  spanM05V032
  spanM05V040)
  (join 48 8 16
  spanM05V048
  (join 56 8 8
  spanM05V056
  spanM05V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM05V072
  spanM05V080)
  (join 88 8 8
  spanM05V088
  spanM05V096))
  (join 104 16 21
  (join 104 8 8
  spanM05V104
  spanM05V112)
  (join 120 8 13
  spanM05V120
  (join 128 8 5
  spanM05V128
  spanM05V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
