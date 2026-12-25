import Reservations.UltraJobs.BatchE10V120
import Reservations.UltraJobs.E10V000
import Reservations.UltraJobs.E10V008
import Reservations.UltraJobs.E10V016
import Reservations.UltraJobs.E10V024
import Reservations.UltraJobs.E10V032
import Reservations.UltraJobs.E10V040
import Reservations.UltraJobs.E10V048
import Reservations.UltraJobs.E10V056
import Reservations.UltraJobs.E10V064
import Reservations.UltraJobs.E10V072
import Reservations.UltraJobs.E10V080
import Reservations.UltraJobs.E10V088
import Reservations.UltraJobs.E10V096
import Reservations.UltraJobs.E10V104
import Reservations.UltraJobs.E10V112

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole10 : AllRows data10 :=
  ⟨dataPacked10, tables10, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE10V000
  spanE10V008)
  (join 16 8 8
  spanE10V016
  spanE10V024))
  (join 32 16 24
  (join 32 8 8
  spanE10V032
  spanE10V040)
  (join 48 8 16
  spanE10V048
  (join 56 8 8
  spanE10V056
  spanE10V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE10V072
  spanE10V080)
  (join 88 8 16
  spanE10V088
  (join 96 8 8
  spanE10V096
  spanE10V104)))
  (join 112 16 24
  (join 112 8 8
  spanE10V112
  spanE10V120)
  (join 128 8 16
  spanE10V128
  (join 136 8 8
  spanE10V136
  spanE10V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE10V152
  spanE10V160)
  (join 168 8 8
  spanE10V168
  spanE10V176))
  (join 184 16 24
  (join 184 8 8
  spanE10V184
  spanE10V192)
  (join 200 8 16
  spanE10V200
  (join 208 8 8
  spanE10V208
  spanE10V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE10V224
  spanE10V232)
  (join 240 8 16
  spanE10V240
  (join 248 8 8
  spanE10V248
  spanE10V256)))
  (join 264 16 21
  (join 264 8 8
  spanE10V264
  spanE10V272)
  (join 280 8 13
  spanE10V280
  (join 288 8 5
  spanE10V288
  spanE10V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
