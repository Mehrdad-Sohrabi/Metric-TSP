import Reservations.MixedJobs.BatchM02V000

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole02 : AllRows data02 :=
  ⟨dataPacked02,tables02,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM02V000
  spanM02V008)
  (join 16 8 8
  spanM02V016
  spanM02V024))
  (join 32 16 24
  (join 32 8 8
  spanM02V032
  spanM02V040)
  (join 48 8 16
  spanM02V048
  (join 56 8 8
  spanM02V056
  spanM02V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM02V072
  spanM02V080)
  (join 88 8 8
  spanM02V088
  spanM02V096))
  (join 104 16 21
  (join 104 8 8
  spanM02V104
  spanM02V112)
  (join 120 8 13
  spanM02V120
  (join 128 8 5
  spanM02V128
  spanM02V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
