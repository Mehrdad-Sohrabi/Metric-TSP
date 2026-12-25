import Reservations.UltraJobs.E00
import Reservations.UltraJobs.E01
import Reservations.UltraJobs.E02
import Reservations.UltraJobs.E03
import Reservations.UltraJobs.E04
import Reservations.UltraJobs.E05
import Reservations.UltraJobs.E06
import Reservations.UltraJobs.E07
import Reservations.UltraJobs.E08
import Reservations.UltraJobs.E09
import Reservations.UltraJobs.E10
import Reservations.UltraJobs.E11
import Reservations.UltraJobs.E12
import Reservations.UltraJobs.E13
import Reservations.UltraJobs.E14
import Reservations.UltraJobs.E15
import Reservations.UltraJobs.E16
import Reservations.UltraJobs.E17
import Reservations.UltraJobs.E18
import Reservations.UltraJobs.E19
import Reservations.UltraJobs.E20

namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem all_checked (floors : FrozenFloors) : PanelChart.Endpoints := combine floors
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

#print axioms all_checked

end Reservations.Exterior.CertKernel.Ultra
