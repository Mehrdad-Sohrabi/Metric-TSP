import Reservations.UltraJobs.BatchE13V000
import Reservations.UltraJobs.BatchE13V144
import Reservations.UltraJobs.BatchE13V264

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem whole13 : AllRows data13 :=
  ⟨dataPacked13, tables13, (join 0 152 149
  (join 0 72 80
  (join 0 32 40
  (join 0 16 16
  (join 0 8 8
  spanE13V000
  spanE13V008)
  (join 16 8 8
  spanE13V016
  spanE13V024))
  (join 32 16 24
  (join 32 8 8
  spanE13V032
  spanE13V040)
  (join 48 8 16
  spanE13V048
  (join 56 8 8
  spanE13V056
  spanE13V064))))
  (join 72 40 40
  (join 72 16 24
  (join 72 8 8
  spanE13V072
  spanE13V080)
  (join 88 8 16
  spanE13V088
  (join 96 8 8
  spanE13V096
  spanE13V104)))
  (join 112 16 24
  (join 112 8 8
  spanE13V112
  spanE13V120)
  (join 128 8 16
  spanE13V128
  (join 136 8 8
  spanE13V136
  spanE13V144)))))
  (join 152 72 77
  (join 152 32 40
  (join 152 16 16
  (join 152 8 8
  spanE13V152
  spanE13V160)
  (join 168 8 8
  spanE13V168
  spanE13V176))
  (join 184 16 24
  (join 184 8 8
  spanE13V184
  spanE13V192)
  (join 200 8 16
  spanE13V200
  (join 208 8 8
  spanE13V208
  spanE13V216))))
  (join 224 40 37
  (join 224 16 24
  (join 224 8 8
  spanE13V224
  spanE13V232)
  (join 240 8 16
  spanE13V240
  (join 248 8 8
  spanE13V248
  spanE13V256)))
  (join 264 16 21
  (join 264 8 8
  spanE13V264
  spanE13V272)
  (join 280 8 13
  spanE13V280
  (join 288 8 5
  spanE13V288
  spanE13V296))))))⟩

end Reservations.Exterior.CertKernel.Ultra
