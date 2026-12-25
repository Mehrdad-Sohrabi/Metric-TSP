import Reservations.DonorWordPresentB0
import Reservations.DonorWordPresentB1
import Reservations.DonorWordPresentB2
import Reservations.DonorWordPresentB3
import Reservations.DonorWordPresentB4
import Reservations.DonorWordPresentB5
import Reservations.DonorWordPresentB6
import Reservations.DonorWordPresentInner
namespace Reservations.DonorTickets.Present
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem borders : Borders true sides sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true (Score.join true border0 border10) border20) border30) border40) border50) border60) border70) border80) border90) border100) border110) border120) border130) border140) border150) border160) border170) border180) border190)
#print axioms borders
#print axioms inside
end Reservations.DonorTickets.Present
