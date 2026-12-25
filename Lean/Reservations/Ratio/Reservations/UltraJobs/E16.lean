import Reservations.UltraJobs.BatchE16V000
import Reservations.UltraJobs.BatchE16V176

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole16 : AllRows data16 :=
  ⟨dataPacked16, tables16, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE16V000
  spanE16V008)
  (join 16 8 8
  spanE16V016
  spanE16V024))
  (join 32 16 24
  (join 32 8 8
  spanE16V032
  spanE16V040)
  (join 48 8 16
  spanE16V048
  (join 56 8 8
  spanE16V056
  spanE16V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE16V072
  spanE16V080)
  (join 88 8 16
  spanE16V088
  (join 96 8 8
  spanE16V096
  spanE16V104)))
  (join 112 16 24
  (join 112 8 8
  spanE16V112
  spanE16V120)
  (join 128 8 16
  spanE16V128
  (join 136 8 8
  spanE16V136
  spanE16V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE16V152
  spanE16V160)
  (join 168 8 8
  spanE16V168
  spanE16V176))
  (join 184 16 24
  (join 184 8 8
  spanE16V184
  spanE16V192)
  (join 200 8 16
  spanE16V200
  (join 208 8 8
  spanE16V208
  spanE16V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE16V224
  spanE16V232)
  (join 240 8 16
  spanE16V240
  (join 248 8 8
  spanE16V248
  spanE16V256)))
  (join 264 16 21
  (join 264 8 8
  spanE16V264
  spanE16V272)
  (join 280 8 13
  spanE16V280
  (join 288 8 5
  spanE16V288
  spanE16V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
