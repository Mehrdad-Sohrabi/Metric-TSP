import Reservations.UltraJobs.BatchE20V120
import Reservations.UltraJobs.BatchE20V248
import Reservations.UltraJobs.E20V000
import Reservations.UltraJobs.E20V008
import Reservations.UltraJobs.E20V016
import Reservations.UltraJobs.E20V024
import Reservations.UltraJobs.E20V032
import Reservations.UltraJobs.E20V040
import Reservations.UltraJobs.E20V048
import Reservations.UltraJobs.E20V056
import Reservations.UltraJobs.E20V064
import Reservations.UltraJobs.E20V072
import Reservations.UltraJobs.E20V080
import Reservations.UltraJobs.E20V088
import Reservations.UltraJobs.E20V096
import Reservations.UltraJobs.E20V104
import Reservations.UltraJobs.E20V112

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole20 : AllRows data20 :=
  ⟨dataPacked20, tables20, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE20V000
  spanE20V008)
  (join 16 8 8
  spanE20V016
  spanE20V024))
  (join 32 16 24
  (join 32 8 8
  spanE20V032
  spanE20V040)
  (join 48 8 16
  spanE20V048
  (join 56 8 8
  spanE20V056
  spanE20V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE20V072
  spanE20V080)
  (join 88 8 16
  spanE20V088
  (join 96 8 8
  spanE20V096
  spanE20V104)))
  (join 112 16 24
  (join 112 8 8
  spanE20V112
  spanE20V120)
  (join 128 8 16
  spanE20V128
  (join 136 8 8
  spanE20V136
  spanE20V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE20V152
  spanE20V160)
  (join 168 8 8
  spanE20V168
  spanE20V176))
  (join 184 16 24
  (join 184 8 8
  spanE20V184
  spanE20V192)
  (join 200 8 16
  spanE20V200
  (join 208 8 8
  spanE20V208
  spanE20V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE20V224
  spanE20V232)
  (join 240 8 16
  spanE20V240
  (join 248 8 8
  spanE20V248
  spanE20V256)))
  (join 264 16 21
  (join 264 8 8
  spanE20V264
  spanE20V272)
  (join 280 8 13
  spanE20V280
  (join 288 8 5
  spanE20V288
  spanE20V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
