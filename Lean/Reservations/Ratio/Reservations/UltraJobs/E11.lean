import Reservations.UltraJobs.BatchE11V096
import Reservations.UltraJobs.BatchE11V192
import Reservations.UltraJobs.BatchE11V264
import Reservations.UltraJobs.E11V000
import Reservations.UltraJobs.E11V008
import Reservations.UltraJobs.E11V016
import Reservations.UltraJobs.E11V024
import Reservations.UltraJobs.E11V032
import Reservations.UltraJobs.E11V040
import Reservations.UltraJobs.E11V048
import Reservations.UltraJobs.E11V056
import Reservations.UltraJobs.E11V064
import Reservations.UltraJobs.E11V072
import Reservations.UltraJobs.E11V080
import Reservations.UltraJobs.E11V088
import Reservations.UltraJobs.E11V104

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole11 : AllRows data11 :=
  ⟨dataPacked11, tables11, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE11V000
  spanE11V008)
  (join 16 8 8
  spanE11V016
  spanE11V024))
  (join 32 16 24
  (join 32 8 8
  spanE11V032
  spanE11V040)
  (join 48 8 16
  spanE11V048
  (join 56 8 8
  spanE11V056
  spanE11V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE11V072
  spanE11V080)
  (join 88 8 16
  spanE11V088
  (join 96 8 8
  spanE11V096
  spanE11V104)))
  (join 112 16 24
  (join 112 8 8
  spanE11V112
  spanE11V120)
  (join 128 8 16
  spanE11V128
  (join 136 8 8
  spanE11V136
  spanE11V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE11V152
  spanE11V160)
  (join 168 8 8
  spanE11V168
  spanE11V176))
  (join 184 16 24
  (join 184 8 8
  spanE11V184
  spanE11V192)
  (join 200 8 16
  spanE11V200
  (join 208 8 8
  spanE11V208
  spanE11V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE11V224
  spanE11V232)
  (join 240 8 16
  spanE11V240
  (join 248 8 8
  spanE11V248
  spanE11V256)))
  (join 264 16 21
  (join 264 8 8
  spanE11V264
  spanE11V272)
  (join 280 8 13
  spanE11V280
  (join 288 8 5
  spanE11V288
  spanE11V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
