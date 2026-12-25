import Reservations.UltraJobs.E06V000
import Reservations.UltraJobs.E06V008
import Reservations.UltraJobs.E06V016
import Reservations.UltraJobs.E06V024
import Reservations.UltraJobs.E06V032
import Reservations.UltraJobs.E06V040
import Reservations.UltraJobs.E06V048
import Reservations.UltraJobs.E06V056
import Reservations.UltraJobs.E06V064
import Reservations.UltraJobs.E06V072
import Reservations.UltraJobs.E06V080
import Reservations.UltraJobs.E06V088
import Reservations.UltraJobs.E06V096
import Reservations.UltraJobs.E06V104
import Reservations.UltraJobs.E06V112
import Reservations.UltraJobs.E06V120
import Reservations.UltraJobs.E06V128
import Reservations.UltraJobs.E06V136
import Reservations.UltraJobs.E06V144
import Reservations.UltraJobs.E06V152
import Reservations.UltraJobs.E06V160
import Reservations.UltraJobs.E06V168
import Reservations.UltraJobs.E06V176
import Reservations.UltraJobs.E06V184
import Reservations.UltraJobs.E06V192
import Reservations.UltraJobs.E06V200
import Reservations.UltraJobs.E06V208
import Reservations.UltraJobs.E06V216
import Reservations.UltraJobs.E06V224
import Reservations.UltraJobs.E06V232
import Reservations.UltraJobs.E06V240
import Reservations.UltraJobs.E06V248
import Reservations.UltraJobs.E06V256
import Reservations.UltraJobs.E06V264
import Reservations.UltraJobs.E06V272
import Reservations.UltraJobs.E06V280
import Reservations.UltraJobs.E06V288
import Reservations.UltraJobs.E06V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole06 : AllRows data06 :=
  ⟨dataPacked06, tables06, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE06V000
  spanE06V008)
  (join 16 8 8
  spanE06V016
  spanE06V024))
  (join 32 16 24
  (join 32 8 8
  spanE06V032
  spanE06V040)
  (join 48 8 16
  spanE06V048
  (join 56 8 8
  spanE06V056
  spanE06V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE06V072
  spanE06V080)
  (join 88 8 16
  spanE06V088
  (join 96 8 8
  spanE06V096
  spanE06V104)))
  (join 112 16 24
  (join 112 8 8
  spanE06V112
  spanE06V120)
  (join 128 8 16
  spanE06V128
  (join 136 8 8
  spanE06V136
  spanE06V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE06V152
  spanE06V160)
  (join 168 8 8
  spanE06V168
  spanE06V176))
  (join 184 16 24
  (join 184 8 8
  spanE06V184
  spanE06V192)
  (join 200 8 16
  spanE06V200
  (join 208 8 8
  spanE06V208
  spanE06V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE06V224
  spanE06V232)
  (join 240 8 16
  spanE06V240
  (join 248 8 8
  spanE06V248
  spanE06V256)))
  (join 264 16 21
  (join 264 8 8
  spanE06V264
  spanE06V272)
  (join 280 8 13
  spanE06V280
  (join 288 8 5
  spanE06V288
  spanE06V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
