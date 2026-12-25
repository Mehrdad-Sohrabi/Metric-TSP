import Reservations.UltraJobs.BatchE18V000
import Reservations.UltraJobs.BatchE18V200

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole18 : AllRows data18 :=
  ⟨dataPacked18, tables18, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE18V000
  spanE18V008)
  (join 16 8 8
  spanE18V016
  spanE18V024))
  (join 32 16 24
  (join 32 8 8
  spanE18V032
  spanE18V040)
  (join 48 8 16
  spanE18V048
  (join 56 8 8
  spanE18V056
  spanE18V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE18V072
  spanE18V080)
  (join 88 8 16
  spanE18V088
  (join 96 8 8
  spanE18V096
  spanE18V104)))
  (join 112 16 24
  (join 112 8 8
  spanE18V112
  spanE18V120)
  (join 128 8 16
  spanE18V128
  (join 136 8 8
  spanE18V136
  spanE18V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE18V152
  spanE18V160)
  (join 168 8 8
  spanE18V168
  spanE18V176))
  (join 184 16 24
  (join 184 8 8
  spanE18V184
  spanE18V192)
  (join 200 8 16
  spanE18V200
  (join 208 8 8
  spanE18V208
  spanE18V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE18V224
  spanE18V232)
  (join 240 8 16
  spanE18V240
  (join 248 8 8
  spanE18V248
  spanE18V256)))
  (join 264 16 21
  (join 264 8 8
  spanE18V264
  spanE18V272)
  (join 280 8 13
  spanE18V280
  (join 288 8 5
  spanE18V288
  spanE18V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
