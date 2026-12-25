import Reservations.MixedJobs.BatchM09V000
import Reservations.MixedJobs.BatchM09V048

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole09 : AllRows data09 :=
  ⟨dataPacked09,tables09,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM09V000
  spanM09V008)
  (join 16 8 8
  spanM09V016
  spanM09V024))
  (join 32 16 24
  (join 32 8 8
  spanM09V032
  spanM09V040)
  (join 48 8 16
  spanM09V048
  (join 56 8 8
  spanM09V056
  spanM09V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM09V072
  spanM09V080)
  (join 88 8 8
  spanM09V088
  spanM09V096))
  (join 104 16 21
  (join 104 8 8
  spanM09V104
  spanM09V112)
  (join 120 8 13
  spanM09V120
  (join 128 8 5
  spanM09V128
  spanM09V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
