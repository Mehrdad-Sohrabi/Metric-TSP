import Reservations.MixedJobs.BatchM03V000

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole03 : AllRows data03 :=
  ⟨dataPacked03,tables03,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM03V000
  spanM03V008)
  (join 16 8 8
  spanM03V016
  spanM03V024))
  (join 32 16 24
  (join 32 8 8
  spanM03V032
  spanM03V040)
  (join 48 8 16
  spanM03V048
  (join 56 8 8
  spanM03V056
  spanM03V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM03V072
  spanM03V080)
  (join 88 8 8
  spanM03V088
  spanM03V096))
  (join 104 16 21
  (join 104 8 8
  spanM03V104
  spanM03V112)
  (join 120 8 13
  spanM03V120
  (join 128 8 5
  spanM03V128
  spanM03V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
