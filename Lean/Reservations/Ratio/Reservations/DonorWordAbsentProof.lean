import Reservations.DonorWordAbsentB0
import Reservations.DonorWordAbsentB1
import Reservations.DonorWordAbsentB2
import Reservations.DonorWordAbsentB3
import Reservations.DonorWordAbsentB4
import Reservations.DonorWordAbsentB5
import Reservations.DonorWordAbsentB6
import Reservations.DonorWordAbsentB7
import Reservations.DonorWordAbsentInner
namespace Reservations.DonorTickets.Absent
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem borders : Borders false sides sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false (Score.join false border0 border10) border20) border30) border40) border50) border60) border70) border80) border90) border100) border110) border120) border130) border140) border150) border160) border170) border180) border190) border200) border210)
#print axioms borders
#print axioms inside
end Reservations.DonorTickets.Absent
