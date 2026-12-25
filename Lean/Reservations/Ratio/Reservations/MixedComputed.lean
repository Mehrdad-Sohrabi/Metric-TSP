import Reservations.MixedGrid
import Reservations.MixedJobs.M00
import Reservations.MixedJobs.M01
import Reservations.MixedJobs.M02
import Reservations.MixedJobs.M03
import Reservations.MixedJobs.M04
import Reservations.MixedJobs.M05
import Reservations.MixedJobs.M06
import Reservations.MixedJobs.M07
import Reservations.MixedJobs.M08
import Reservations.MixedJobs.M09
import Reservations.MixedJobs.M10
import Reservations.MixedJobs.M11
import Reservations.MixedJobs.M12
import Reservations.MixedJobs.M13
import Reservations.MixedJobs.M14
import Reservations.MixedJobs.M15
import Reservations.MixedJobs.M16
import Reservations.MixedJobs.M17
import Reservations.MixedJobs.M18
import Reservations.MixedJobs.M19
import Reservations.MixedJobs.M20
import Reservations.MixedJobs.M21

namespace Reservations.Exterior.CertKernel.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem mixed_endpoints_checked : MixedChart.Endpoints := combine
  whole00
  whole01
  whole02
  whole03
  whole04
  whole05
  whole06
  whole07
  whole08
  whole09
  whole10
  whole11
  whole12
  whole13
  whole14
  whole15
  whole16
  whole17
  whole18
  whole19
  whole20
  whole21

end Reservations.Exterior.CertKernel.Mixed

#print axioms Reservations.Exterior.CertKernel.Mixed.mixed_endpoints_checked
