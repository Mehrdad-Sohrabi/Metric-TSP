import Reservations.MixedJobs.BatchM07V000
import Reservations.MixedJobs.BatchM07V072

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole07 : AllRows data07 :=
  ⟨dataPacked07,tables07,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM07V000
  spanM07V008)
  (join 16 8 8
  spanM07V016
  spanM07V024))
  (join 32 16 24
  (join 32 8 8
  spanM07V032
  spanM07V040)
  (join 48 8 16
  spanM07V048
  (join 56 8 8
  spanM07V056
  spanM07V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM07V072
  spanM07V080)
  (join 88 8 8
  spanM07V088
  spanM07V096))
  (join 104 16 21
  (join 104 8 8
  spanM07V104
  spanM07V112)
  (join 120 8 13
  spanM07V120
  (join 128 8 5
  spanM07V128
  spanM07V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
