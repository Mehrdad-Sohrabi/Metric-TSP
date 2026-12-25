import CloudJointSoftRace
import CloudSoftObjective
import CloudKeepPivot
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The deterministic soft response on a single block

A block with two vertices retains the supplied tree. Larger blocks
use the interval optimizer once for the ordinary branch or once per
listed bypass for the edited branch. -/
namespace Reservations.Paper.Basis.ScanPrice.Desk
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP
open Paths.Graphic Paths.Search Exposure Residual
set_option maxHeartbeats 2150000
set_option maxRecDepth 9700

def submit (z : Tender) (K : Cells) (T : List Row) (E : Rows) (u : Cell)
    (w : Basis.Bypass.Choice) : Candidate :=
  let mask := [w.1.1.1,w.1.1.2,w.1.2.1,w.1.2.2]
  row z K T E u w (Ribbon.optimize z K T E [u] mask)

def edited (z : Tender) (K : Cells) (T : List Row) (E : Rows) (u : Cell) :=
  (take ((Basis.Bypass.options z.1 K T u).map (submit z K T E u))).1

def ordinary (z : Tender) (K : Cells) (T : List Row) (E : Rows) :=
  if 3 ≤ K.length then normal z K T (Ribbon.optimize z K T E [] []) else bare z T

def serve (z : Tender) (K : Cells) (T : List Row) (E : Rows) (pivots : Cells) :=
  if pivots.isEmpty then ordinary z K T E else edited z K T E (pivots.getD 0 [])

def answer (e : Sections.Entry) (es : Rows) (b : Sections.Block) : Retail.Quote :=
  serve e.1.1 b.1 b.2.1 es (Sections.pivots e es b)

variable {E E' : Rows}

theorem submit_congr (eq : ∀ X, Cable.odd X E = Cable.odd X E')
    (z : Tender) (K : Cells) (T : List Row) (u : Cell) :
    submit z K T E u = submit z K T E' u := by
  funext w
  simp only [submit,row,charge,oddFee,Ribbon.optimize_congr eq,eq]

theorem serve_congr (eq : ∀ X, Cable.odd X E = Cable.odd X E')
    (z : Tender) (K : Cells) (T : List Row) (pivots : Cells) :
    serve z K T E pivots = serve z K T E' pivots := by
  simp only [serve,ordinary,edited,submit_congr eq,Ribbon.optimize_congr eq]

end Reservations.Paper.Basis.ScanPrice.Desk
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.serve_congr
