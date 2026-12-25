import Reservations.MixedJobs.BatchM10V000
import Reservations.MixedJobs.BatchM10V056

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole10 : AllRows data10 :=
  ⟨dataPacked10,tables10,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM10V000
  spanM10V008)
  (join 16 8 8
  spanM10V016
  spanM10V024))
  (join 32 16 24
  (join 32 8 8
  spanM10V032
  spanM10V040)
  (join 48 8 16
  spanM10V048
  (join 56 8 8
  spanM10V056
  spanM10V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM10V072
  spanM10V080)
  (join 88 8 8
  spanM10V088
  spanM10V096))
  (join 104 16 21
  (join 104 8 8
  spanM10V104
  spanM10V112)
  (join 120 8 13
  spanM10V120
  (join 128 8 5
  spanM10V128
  spanM10V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
