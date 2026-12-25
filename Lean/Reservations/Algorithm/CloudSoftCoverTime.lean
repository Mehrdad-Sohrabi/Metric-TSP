import CloudSoftCover
import CloudExteriorSelectEdit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Data encoding for the polygon program -/
namespace Reservations.Paper.Polygon
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 950000
set_option maxRecDepth 7400

abbrev stateCode := encPair encUnary encUnary
abbrev choiceCode := encList stateCode
abbrev arcCode := encPair stateCode (encPair stateCode encRat)
abbrev scoresCode := encList arcCode
abbrev keyCode := encPair stateCode stateCode
abbrev rowCode := encPair keyCode choiceCode
abbrev tableCode := encList rowCode
abbrev engineCode := encPair encUnary (encPair choiceCode scoresCode)

end Reservations.Paper.Polygon
