import Reservations.MixedJobs.BatchM20V000
import Reservations.MixedJobs.BatchM20V064

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole20 : AllRows data20 :=
  ⟨dataPacked20,tables20,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM20V000
  spanM20V008)
  (join 16 8 8
  spanM20V016
  spanM20V024))
  (join 32 16 24
  (join 32 8 8
  spanM20V032
  spanM20V040)
  (join 48 8 16
  spanM20V048
  (join 56 8 8
  spanM20V056
  spanM20V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM20V072
  spanM20V080)
  (join 88 8 8
  spanM20V088
  spanM20V096))
  (join 104 16 21
  (join 104 8 8
  spanM20V104
  spanM20V112)
  (join 120 8 13
  spanM20V120
  (join 128 8 5
  spanM20V128
  spanM20V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
