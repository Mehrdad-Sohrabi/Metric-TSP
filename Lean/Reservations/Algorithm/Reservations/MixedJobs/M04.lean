import Reservations.MixedJobs.BatchM04V000

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole04 : AllRows data04 :=
  ⟨dataPacked04,tables04,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM04V000
  spanM04V008)
  (join 16 8 8
  spanM04V016
  spanM04V024))
  (join 32 16 24
  (join 32 8 8
  spanM04V032
  spanM04V040)
  (join 48 8 16
  spanM04V048
  (join 56 8 8
  spanM04V056
  spanM04V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM04V072
  spanM04V080)
  (join 88 8 8
  spanM04V088
  spanM04V096))
  (join 104 16 21
  (join 104 8 8
  spanM04V104
  spanM04V112)
  (join 120 8 13
  spanM04V120
  (join 128 8 5
  spanM04V128
  spanM04V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
