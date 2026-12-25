import Reservations.MixedJobs.BatchM01V000

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem whole01 : AllRows data01 :=
  ⟨dataPacked01,tables01,(join 0 72 69
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanM01V000
  spanM01V008)
  (join 16 8 8
  spanM01V016
  spanM01V024))
  (join 32 16 24
  (join 32 8 8
  spanM01V032
  spanM01V040)
  (join 48 8 16
  spanM01V048
  (join 56 8 8
  spanM01V056
  spanM01V064))))
  (join 72 32 37
  (join 72 16 16
  (join 72 8 8
  spanM01V072
  spanM01V080)
  (join 88 8 8
  spanM01V088
  spanM01V096))
  (join 104 16 21
  (join 104 8 8
  spanM01V104
  spanM01V112)
  (join 120 8 13
  spanM01V120
  (join 128 8 5
  spanM01V128
  spanM01V136)))))⟩

end Reservations.Exterior.CertKernel.Mixed
