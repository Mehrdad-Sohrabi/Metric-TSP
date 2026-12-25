import Reservations.UltraJobs.BatchE01V008
import Reservations.UltraJobs.BatchE01V128
import Reservations.UltraJobs.BatchE01V256
import Reservations.UltraJobs.E01V000

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole01 : AllRows data01 :=
  ⟨dataPacked01, tables01, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE01V000
  spanE01V008)
  (join 16 8 8
  spanE01V016
  spanE01V024))
  (join 32 16 24
  (join 32 8 8
  spanE01V032
  spanE01V040)
  (join 48 8 16
  spanE01V048
  (join 56 8 8
  spanE01V056
  spanE01V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE01V072
  spanE01V080)
  (join 88 8 16
  spanE01V088
  (join 96 8 8
  spanE01V096
  spanE01V104)))
  (join 112 16 24
  (join 112 8 8
  spanE01V112
  spanE01V120)
  (join 128 8 16
  spanE01V128
  (join 136 8 8
  spanE01V136
  spanE01V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE01V152
  spanE01V160)
  (join 168 8 8
  spanE01V168
  spanE01V176))
  (join 184 16 24
  (join 184 8 8
  spanE01V184
  spanE01V192)
  (join 200 8 16
  spanE01V200
  (join 208 8 8
  spanE01V208
  spanE01V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE01V224
  spanE01V232)
  (join 240 8 16
  spanE01V240
  (join 248 8 8
  spanE01V248
  spanE01V256)))
  (join 264 16 21
  (join 264 8 8
  spanE01V264
  spanE01V272)
  (join 280 8 13
  spanE01V280
  (join 288 8 5
  spanE01V288
  spanE01V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
