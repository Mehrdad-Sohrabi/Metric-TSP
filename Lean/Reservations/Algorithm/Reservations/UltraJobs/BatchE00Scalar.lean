import Reservations.Numeric.PackedE00V000
import Reservations.Numeric.PackedE00V008
import Reservations.Numeric.PackedE00V016
import Reservations.Numeric.PackedE00V024
import Reservations.Numeric.PackedE00V032
import Reservations.Numeric.PackedE00V040
import Reservations.Numeric.PackedE00V048
import Reservations.Numeric.PackedE00V056
import Reservations.Numeric.PackedE00V064
import Reservations.Numeric.PackedE00V072
import Reservations.Numeric.PackedE00V080
import Reservations.Numeric.PackedE00V088
import Reservations.Numeric.PackedE00V096
import Reservations.Numeric.PackedE00V104

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem coveredE00Prefix : RetainedSegment data00 dataPacked00 false 0 112 :=
  (RetainedSegment.join 0 56 56
    (RetainedSegment.join 0 24 32
    (RetainedSegment.join 0 8 16
    coveredE00V000
    (RetainedSegment.join 8 8 8
    coveredE00V008
    coveredE00V016))
    (RetainedSegment.join 24 16 16
    (RetainedSegment.join 24 8 8
    coveredE00V024
    coveredE00V032)
    (RetainedSegment.join 40 8 8
    coveredE00V040
    coveredE00V048)))
    (RetainedSegment.join 56 24 32
    (RetainedSegment.join 56 8 16
    coveredE00V056
    (RetainedSegment.join 64 8 8
    coveredE00V064
    coveredE00V072))
    (RetainedSegment.join 80 16 16
    (RetainedSegment.join 80 8 8
    coveredE00V080
    coveredE00V088)
    (RetainedSegment.join 96 8 8
    coveredE00V096
    coveredE00V104))))

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.coveredE00Prefix
