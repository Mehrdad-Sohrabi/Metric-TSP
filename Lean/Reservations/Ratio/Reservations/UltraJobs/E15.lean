import Reservations.UltraJobs.BatchE15V000
import Reservations.UltraJobs.BatchE15V176
import Reservations.UltraJobs.BatchE15V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole15 : AllRows data15 :=
  ⟨dataPacked15, tables15, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE15V000
  spanE15V008)
  (join 16 8 8
  spanE15V016
  spanE15V024))
  (join 32 16 24
  (join 32 8 8
  spanE15V032
  spanE15V040)
  (join 48 8 16
  spanE15V048
  (join 56 8 8
  spanE15V056
  spanE15V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE15V072
  spanE15V080)
  (join 88 8 16
  spanE15V088
  (join 96 8 8
  spanE15V096
  spanE15V104)))
  (join 112 16 24
  (join 112 8 8
  spanE15V112
  spanE15V120)
  (join 128 8 16
  spanE15V128
  (join 136 8 8
  spanE15V136
  spanE15V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE15V152
  spanE15V160)
  (join 168 8 8
  spanE15V168
  spanE15V176))
  (join 184 16 24
  (join 184 8 8
  spanE15V184
  spanE15V192)
  (join 200 8 16
  spanE15V200
  (join 208 8 8
  spanE15V208
  spanE15V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE15V224
  spanE15V232)
  (join 240 8 16
  spanE15V240
  (join 248 8 8
  spanE15V248
  spanE15V256)))
  (join 264 16 21
  (join 264 8 8
  spanE15V264
  spanE15V272)
  (join 280 8 13
  spanE15V280
  (join 288 8 5
  spanE15V288
  spanE15V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
