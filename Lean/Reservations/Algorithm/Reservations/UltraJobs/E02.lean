import Reservations.UltraJobs.BatchE02V008
import Reservations.UltraJobs.BatchE02V128
import Reservations.UltraJobs.BatchE02V272
import Reservations.UltraJobs.E02V000

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole02 : AllRows data02 :=
  ⟨dataPacked02, tables02, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE02V000
  spanE02V008)
  (join 16 8 8
  spanE02V016
  spanE02V024))
  (join 32 16 24
  (join 32 8 8
  spanE02V032
  spanE02V040)
  (join 48 8 16
  spanE02V048
  (join 56 8 8
  spanE02V056
  spanE02V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE02V072
  spanE02V080)
  (join 88 8 16
  spanE02V088
  (join 96 8 8
  spanE02V096
  spanE02V104)))
  (join 112 16 24
  (join 112 8 8
  spanE02V112
  spanE02V120)
  (join 128 8 16
  spanE02V128
  (join 136 8 8
  spanE02V136
  spanE02V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE02V152
  spanE02V160)
  (join 168 8 8
  spanE02V168
  spanE02V176))
  (join 184 16 24
  (join 184 8 8
  spanE02V184
  spanE02V192)
  (join 200 8 16
  spanE02V200
  (join 208 8 8
  spanE02V208
  spanE02V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE02V224
  spanE02V232)
  (join 240 8 16
  spanE02V240
  (join 248 8 8
  spanE02V248
  spanE02V256)))
  (join 264 16 21
  (join 264 8 8
  spanE02V264
  spanE02V272)
  (join 280 8 13
  spanE02V280
  (join 288 8 5
  spanE02V288
  spanE02V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
