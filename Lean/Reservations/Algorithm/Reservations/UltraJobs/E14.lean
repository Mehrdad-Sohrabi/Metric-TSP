import Reservations.UltraJobs.BatchE14V000
import Reservations.UltraJobs.BatchE14V160
import Reservations.UltraJobs.BatchE14V280

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole14 : AllRows data14 :=
  ⟨dataPacked14, tables14, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE14V000
  spanE14V008)
  (join 16 8 8
  spanE14V016
  spanE14V024))
  (join 32 16 24
  (join 32 8 8
  spanE14V032
  spanE14V040)
  (join 48 8 16
  spanE14V048
  (join 56 8 8
  spanE14V056
  spanE14V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE14V072
  spanE14V080)
  (join 88 8 16
  spanE14V088
  (join 96 8 8
  spanE14V096
  spanE14V104)))
  (join 112 16 24
  (join 112 8 8
  spanE14V112
  spanE14V120)
  (join 128 8 16
  spanE14V128
  (join 136 8 8
  spanE14V136
  spanE14V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE14V152
  spanE14V160)
  (join 168 8 8
  spanE14V168
  spanE14V176))
  (join 184 16 24
  (join 184 8 8
  spanE14V184
  spanE14V192)
  (join 200 8 16
  spanE14V200
  (join 208 8 8
  spanE14V208
  spanE14V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE14V224
  spanE14V232)
  (join 240 8 16
  spanE14V240
  (join 248 8 8
  spanE14V248
  spanE14V256)))
  (join 264 16 21
  (join 264 8 8
  spanE14V264
  spanE14V272)
  (join 280 8 13
  spanE14V280
  (join 288 8 5
  spanE14V288
  spanE14V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
