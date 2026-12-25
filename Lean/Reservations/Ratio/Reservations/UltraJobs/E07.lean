import Reservations.UltraJobs.BatchE07V112
import Reservations.UltraJobs.BatchE07V232
import Reservations.UltraJobs.E07V000
import Reservations.UltraJobs.E07V008
import Reservations.UltraJobs.E07V016
import Reservations.UltraJobs.E07V024
import Reservations.UltraJobs.E07V032
import Reservations.UltraJobs.E07V040
import Reservations.UltraJobs.E07V048
import Reservations.UltraJobs.E07V056
import Reservations.UltraJobs.E07V064
import Reservations.UltraJobs.E07V072
import Reservations.UltraJobs.E07V080
import Reservations.UltraJobs.E07V088
import Reservations.UltraJobs.E07V096
import Reservations.UltraJobs.E07V104
import Reservations.UltraJobs.E07V240
import Reservations.UltraJobs.E07V248
import Reservations.UltraJobs.E07V256
import Reservations.UltraJobs.E07V264
import Reservations.UltraJobs.E07V272
import Reservations.UltraJobs.E07V280
import Reservations.UltraJobs.E07V288
import Reservations.UltraJobs.E07V296

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole07 : AllRows data07 :=
  ⟨dataPacked07, tables07, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE07V000
  spanE07V008)
  (join 16 8 8
  spanE07V016
  spanE07V024))
  (join 32 16 24
  (join 32 8 8
  spanE07V032
  spanE07V040)
  (join 48 8 16
  spanE07V048
  (join 56 8 8
  spanE07V056
  spanE07V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE07V072
  spanE07V080)
  (join 88 8 16
  spanE07V088
  (join 96 8 8
  spanE07V096
  spanE07V104)))
  (join 112 16 24
  (join 112 8 8
  spanE07V112
  spanE07V120)
  (join 128 8 16
  spanE07V128
  (join 136 8 8
  spanE07V136
  spanE07V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE07V152
  spanE07V160)
  (join 168 8 8
  spanE07V168
  spanE07V176))
  (join 184 16 24
  (join 184 8 8
  spanE07V184
  spanE07V192)
  (join 200 8 16
  spanE07V200
  (join 208 8 8
  spanE07V208
  spanE07V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE07V224
  spanE07V232)
  (join 240 8 16
  spanE07V240
  (join 248 8 8
  spanE07V248
  spanE07V256)))
  (join 264 16 21
  (join 264 8 8
  spanE07V264
  spanE07V272)
  (join 280 8 13
  spanE07V280
  (join 288 8 5
  spanE07V288
  spanE07V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
