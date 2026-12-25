import Reservations.UltraJobs.BatchE09V192
import Reservations.UltraJobs.E09V000
import Reservations.UltraJobs.E09V008
import Reservations.UltraJobs.E09V016
import Reservations.UltraJobs.E09V024
import Reservations.UltraJobs.E09V032
import Reservations.UltraJobs.E09V040
import Reservations.UltraJobs.E09V048
import Reservations.UltraJobs.E09V056
import Reservations.UltraJobs.E09V064
import Reservations.UltraJobs.E09V072
import Reservations.UltraJobs.E09V080
import Reservations.UltraJobs.E09V088
import Reservations.UltraJobs.E09V096
import Reservations.UltraJobs.E09V104
import Reservations.UltraJobs.E09V112
import Reservations.UltraJobs.E09V120
import Reservations.UltraJobs.E09V128
import Reservations.UltraJobs.E09V136
import Reservations.UltraJobs.E09V144
import Reservations.UltraJobs.E09V152
import Reservations.UltraJobs.E09V160
import Reservations.UltraJobs.E09V168
import Reservations.UltraJobs.E09V176
import Reservations.UltraJobs.E09V184

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole09 : AllRows data09 :=
  ⟨dataPacked09, tables09, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE09V000
  spanE09V008)
  (join 16 8 8
  spanE09V016
  spanE09V024))
  (join 32 16 24
  (join 32 8 8
  spanE09V032
  spanE09V040)
  (join 48 8 16
  spanE09V048
  (join 56 8 8
  spanE09V056
  spanE09V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE09V072
  spanE09V080)
  (join 88 8 16
  spanE09V088
  (join 96 8 8
  spanE09V096
  spanE09V104)))
  (join 112 16 24
  (join 112 8 8
  spanE09V112
  spanE09V120)
  (join 128 8 16
  spanE09V128
  (join 136 8 8
  spanE09V136
  spanE09V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE09V152
  spanE09V160)
  (join 168 8 8
  spanE09V168
  spanE09V176))
  (join 184 16 24
  (join 184 8 8
  spanE09V184
  spanE09V192)
  (join 200 8 16
  spanE09V200
  (join 208 8 8
  spanE09V208
  spanE09V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE09V224
  spanE09V232)
  (join 240 8 16
  spanE09V240
  (join 248 8 8
  spanE09V248
  spanE09V256)))
  (join 264 16 21
  (join 264 8 8
  spanE09V264
  spanE09V272)
  (join 280 8 13
  spanE09V280
  (join 288 8 5
  spanE09V288
  spanE09V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
