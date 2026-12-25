import Reservations.UltraJobs.BatchE12V112
import Reservations.UltraJobs.E12V000
import Reservations.UltraJobs.E12V008
import Reservations.UltraJobs.E12V016
import Reservations.UltraJobs.E12V024
import Reservations.UltraJobs.E12V032
import Reservations.UltraJobs.E12V040
import Reservations.UltraJobs.E12V048
import Reservations.UltraJobs.E12V056
import Reservations.UltraJobs.E12V064
import Reservations.UltraJobs.E12V072
import Reservations.UltraJobs.E12V080
import Reservations.UltraJobs.E12V088
import Reservations.UltraJobs.E12V096
import Reservations.UltraJobs.E12V104

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole12 : AllRows data12 :=
  ⟨dataPacked12, tables12, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE12V000
  spanE12V008)
  (join 16 8 8
  spanE12V016
  spanE12V024))
  (join 32 16 24
  (join 32 8 8
  spanE12V032
  spanE12V040)
  (join 48 8 16
  spanE12V048
  (join 56 8 8
  spanE12V056
  spanE12V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE12V072
  spanE12V080)
  (join 88 8 16
  spanE12V088
  (join 96 8 8
  spanE12V096
  spanE12V104)))
  (join 112 16 24
  (join 112 8 8
  spanE12V112
  spanE12V120)
  (join 128 8 16
  spanE12V128
  (join 136 8 8
  spanE12V136
  spanE12V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE12V152
  spanE12V160)
  (join 168 8 8
  spanE12V168
  spanE12V176))
  (join 184 16 24
  (join 184 8 8
  spanE12V184
  spanE12V192)
  (join 200 8 16
  spanE12V200
  (join 208 8 8
  spanE12V208
  spanE12V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE12V224
  spanE12V232)
  (join 240 8 16
  spanE12V240
  (join 248 8 8
  spanE12V248
  spanE12V256)))
  (join 264 16 21
  (join 264 8 8
  spanE12V264
  spanE12V272)
  (join 280 8 13
  spanE12V280
  (join 288 8 5
  spanE12V288
  spanE12V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
