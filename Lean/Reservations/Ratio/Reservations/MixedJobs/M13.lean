import Reservations.MixedJobs.BatchM13V000
import Reservations.MixedJobs.BatchM13V048

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole13 : AllRows data13 :=
  ⟨dataPacked13,tables13,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM13V000
  spanM13V008)
  (join 16 8 8
  spanM13V016
  spanM13V024))
  (join 32 16 24
  (join 32 8 8
  spanM13V032
  spanM13V040)
  (join 48 8 16
  spanM13V048
  (join 56 8 8
  spanM13V056
  spanM13V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM13V072
  spanM13V080)
  (join 88 8 8
  spanM13V088
  spanM13V096))
  (join 104 16 21
  (join 104 8 8
  spanM13V104
  spanM13V112)
  (join 120 8 13
  spanM13V120
  (join 128 8 5
  spanM13V128
  spanM13V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
