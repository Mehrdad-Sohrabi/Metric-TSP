import Reservations.MixedJobs.BatchM15V000
import Reservations.MixedJobs.BatchM15V016

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole15 : AllRows data15 :=
  ⟨dataPacked15,tables15,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM15V000
  spanM15V008)
  (join 16 8 8
  spanM15V016
  spanM15V024))
  (join 32 16 24
  (join 32 8 8
  spanM15V032
  spanM15V040)
  (join 48 8 16
  spanM15V048
  (join 56 8 8
  spanM15V056
  spanM15V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM15V072
  spanM15V080)
  (join 88 8 8
  spanM15V088
  spanM15V096))
  (join 104 16 21
  (join 104 8 8
  spanM15V104
  spanM15V112)
  (join 120 8 13
  spanM15V120
  (join 128 8 5
  spanM15V128
  spanM15V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
