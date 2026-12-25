import Reservations.UltraJobs.BatchE17V000
import Reservations.UltraJobs.BatchE17V184

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole17 : AllRows data17 :=
  ⟨dataPacked17, tables17, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE17V000
  spanE17V008)
  (join 16 8 8
  spanE17V016
  spanE17V024))
  (join 32 16 24
  (join 32 8 8
  spanE17V032
  spanE17V040)
  (join 48 8 16
  spanE17V048
  (join 56 8 8
  spanE17V056
  spanE17V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE17V072
  spanE17V080)
  (join 88 8 16
  spanE17V088
  (join 96 8 8
  spanE17V096
  spanE17V104)))
  (join 112 16 24
  (join 112 8 8
  spanE17V112
  spanE17V120)
  (join 128 8 16
  spanE17V128
  (join 136 8 8
  spanE17V136
  spanE17V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE17V152
  spanE17V160)
  (join 168 8 8
  spanE17V168
  spanE17V176))
  (join 184 16 24
  (join 184 8 8
  spanE17V184
  spanE17V192)
  (join 200 8 16
  spanE17V200
  (join 208 8 8
  spanE17V208
  spanE17V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE17V224
  spanE17V232)
  (join 240 8 16
  spanE17V240
  (join 248 8 8
  spanE17V248
  spanE17V256)))
  (join 264 16 21
  (join 264 8 8
  spanE17V264
  spanE17V272)
  (join 280 8 13
  spanE17V280
  (join 288 8 5
  spanE17V288
  spanE17V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
