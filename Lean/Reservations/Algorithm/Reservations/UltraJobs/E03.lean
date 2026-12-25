import Reservations.UltraJobs.E03V000
import Reservations.UltraJobs.E03V008
import Reservations.UltraJobs.E03V016
import Reservations.UltraJobs.E03V024
import Reservations.UltraJobs.E03V032
import Reservations.UltraJobs.E03V040
import Reservations.UltraJobs.E03V048
import Reservations.UltraJobs.E03V056
import Reservations.UltraJobs.E03V064
import Reservations.UltraJobs.E03V072
import Reservations.UltraJobs.E03V080
import Reservations.UltraJobs.E03V088
import Reservations.UltraJobs.E03V096
import Reservations.UltraJobs.E03V104
import Reservations.UltraJobs.E03V112
import Reservations.UltraJobs.E03V120
import Reservations.UltraJobs.E03V128
import Reservations.UltraJobs.E03V136
import Reservations.UltraJobs.E03V144
import Reservations.UltraJobs.E03V152
import Reservations.UltraJobs.E03V160
import Reservations.UltraJobs.E03V168
import Reservations.UltraJobs.E03V176
import Reservations.UltraJobs.E03V184
import Reservations.UltraJobs.E03V192
import Reservations.UltraJobs.E03V200
import Reservations.UltraJobs.E03V208
import Reservations.UltraJobs.E03V216
import Reservations.UltraJobs.E03V224
import Reservations.UltraJobs.E03V232
import Reservations.UltraJobs.E03V240
import Reservations.UltraJobs.E03V248
import Reservations.UltraJobs.E03V256
import Reservations.UltraJobs.E03V264
import Reservations.UltraJobs.E03V272
import Reservations.UltraJobs.E03V280
import Reservations.UltraJobs.E03V288
import Reservations.UltraJobs.E03V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole03 : AllRows data03 :=
  ⟨dataPacked03, tables03, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE03V000
  spanE03V008)
  (join 16 8 8
  spanE03V016
  spanE03V024))
  (join 32 16 24
  (join 32 8 8
  spanE03V032
  spanE03V040)
  (join 48 8 16
  spanE03V048
  (join 56 8 8
  spanE03V056
  spanE03V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE03V072
  spanE03V080)
  (join 88 8 16
  spanE03V088
  (join 96 8 8
  spanE03V096
  spanE03V104)))
  (join 112 16 24
  (join 112 8 8
  spanE03V112
  spanE03V120)
  (join 128 8 16
  spanE03V128
  (join 136 8 8
  spanE03V136
  spanE03V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE03V152
  spanE03V160)
  (join 168 8 8
  spanE03V168
  spanE03V176))
  (join 184 16 24
  (join 184 8 8
  spanE03V184
  spanE03V192)
  (join 200 8 16
  spanE03V200
  (join 208 8 8
  spanE03V208
  spanE03V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE03V224
  spanE03V232)
  (join 240 8 16
  spanE03V240
  (join 248 8 8
  spanE03V248
  spanE03V256)))
  (join 264 16 21
  (join 264 8 8
  spanE03V264
  spanE03V272)
  (join 280 8 13
  spanE03V280
  (join 288 8 5
  spanE03V288
  spanE03V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
