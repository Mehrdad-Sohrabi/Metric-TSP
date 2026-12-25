import Reservations.UltraJobs.BatchE00Scalar
import Reservations.UltraJobs.BatchE00V120
import Reservations.UltraJobs.BatchE00V240
import Reservations.UltraJobs.E00V112

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole00 : AllRows data00 :=
  ⟨dataPacked00, tables00, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE00V000
  spanE00V008)
  (join 16 8 8
  spanE00V016
  spanE00V024))
  (join 32 16 24
  (join 32 8 8
  spanE00V032
  spanE00V040)
  (join 48 8 16
  spanE00V048
  (join 56 8 8
  spanE00V056
  spanE00V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE00V072
  spanE00V080)
  (join 88 8 16
  spanE00V088
  (join 96 8 8
  spanE00V096
  spanE00V104)))
  (join 112 16 24
  (join 112 8 8
  spanE00V112
  spanE00V120)
  (join 128 8 16
  spanE00V128
  (join 136 8 8
  spanE00V136
  spanE00V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE00V152
  spanE00V160)
  (join 168 8 8
  spanE00V168
  spanE00V176))
  (join 184 16 24
  (join 184 8 8
  spanE00V184
  spanE00V192)
  (join 200 8 16
  spanE00V200
  (join 208 8 8
  spanE00V208
  spanE00V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE00V224
  spanE00V232)
  (join 240 8 16
  spanE00V240
  (join 248 8 8
  spanE00V248
  spanE00V256)))
  (join 264 16 21
  (join 264 8 8
  spanE00V264
  spanE00V272)
  (join 280 8 13
  spanE00V280
  (join 288 8 5
  spanE00V288
  spanE00V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
