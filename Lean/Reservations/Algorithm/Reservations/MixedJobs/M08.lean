import Reservations.MixedJobs.BatchM08V000
import Reservations.MixedJobs.BatchM08V056

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole08 : AllRows data08 :=
  ⟨dataPacked08,tables08,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM08V000
  spanM08V008)
  (join 16 8 8
  spanM08V016
  spanM08V024))
  (join 32 16 24
  (join 32 8 8
  spanM08V032
  spanM08V040)
  (join 48 8 16
  spanM08V048
  (join 56 8 8
  spanM08V056
  spanM08V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM08V072
  spanM08V080)
  (join 88 8 8
  spanM08V088
  spanM08V096))
  (join 104 16 21
  (join 104 8 8
  spanM08V104
  spanM08V112)
  (join 120 8 13
  spanM08V120
  (join 128 8 5
  spanM08V128
  spanM08V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
