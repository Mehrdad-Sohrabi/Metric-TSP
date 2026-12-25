import Reservations.UltraJobs.BatchE19V096
import Reservations.UltraJobs.BatchE19V248
import Reservations.UltraJobs.E19V000
import Reservations.UltraJobs.E19V008
import Reservations.UltraJobs.E19V016
import Reservations.UltraJobs.E19V024
import Reservations.UltraJobs.E19V032
import Reservations.UltraJobs.E19V040
import Reservations.UltraJobs.E19V048
import Reservations.UltraJobs.E19V056
import Reservations.UltraJobs.E19V064
import Reservations.UltraJobs.E19V072
import Reservations.UltraJobs.E19V080
import Reservations.UltraJobs.E19V088
import Reservations.UltraJobs.E19V104
import Reservations.UltraJobs.E19V120

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole19 : AllRows data19 :=
  ⟨dataPacked19, tables19, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE19V000
  spanE19V008)
  (join 16 8 8
  spanE19V016
  spanE19V024))
  (join 32 16 24
  (join 32 8 8
  spanE19V032
  spanE19V040)
  (join 48 8 16
  spanE19V048
  (join 56 8 8
  spanE19V056
  spanE19V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE19V072
  spanE19V080)
  (join 88 8 16
  spanE19V088
  (join 96 8 8
  spanE19V096
  spanE19V104)))
  (join 112 16 24
  (join 112 8 8
  spanE19V112
  spanE19V120)
  (join 128 8 16
  spanE19V128
  (join 136 8 8
  spanE19V136
  spanE19V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE19V152
  spanE19V160)
  (join 168 8 8
  spanE19V168
  spanE19V176))
  (join 184 16 24
  (join 184 8 8
  spanE19V184
  spanE19V192)
  (join 200 8 16
  spanE19V200
  (join 208 8 8
  spanE19V208
  spanE19V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE19V224
  spanE19V232)
  (join 240 8 16
  spanE19V240
  (join 248 8 8
  spanE19V248
  spanE19V256)))
  (join 264 16 21
  (join 264 8 8
  spanE19V264
  spanE19V272)
  (join 280 8 13
  spanE19V280
  (join 288 8 5
  spanE19V288
  spanE19V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
