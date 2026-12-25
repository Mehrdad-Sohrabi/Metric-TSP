import CloudJointSheetsRun
import CloudFlexStaticOrderTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Reindex the sheets once before applying the site filter -/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 980000
set_option maxRecDepth 10800

abbrev Program := (Vectors × Rows) × List Source

def arrange (a : Program) (K : List ℕ) : Layout := (a.1,K,sorted a.2)

abbrev programCode := encPair firstCode sourcesCode

section
attribute [local irreducible] encList encPair encRat encBits encNat encUnary
theorem arrange_poly :
    ComputableInPolyTime (fun x : Program × List ℕ => arrange x.1 x.2)
      (encPair programCode nodeCode) layoutCode := by
  have x := fst programCode nodeCode
  exact x.fst'.prod ((snd programCode nodeCode).prod (sorted_poly.comp x.snd'))
end

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {a : Program} {K : List ℕ} {S : Finset (Fin L.m)}

structure Good (W : Realized L T) (a : Program) : Prop where
  count : a.1.1.1 = n+1
  cost : edgeVec (n+1) a.1.1.2.1 = c
  mass : edgeVec (n+1) a.1.1.2.2 = x
  tree : Copies T.val a.1.2
  table : Table W a.2

theorem Good.recorded (ok : Good W a) (sel : ∀ i : Fin L.m, i.val ∈ K ↔ i ∈ S) :
    Recorded W (code L) S (arrange a K) :=
  ⟨ok.count,ok.cost,ok.mass,ok.tree,sel,ok.table.sorted⟩

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.Good.recorded
#print axioms Reservations.Paper.Cable.OldRows.arrange_poly
