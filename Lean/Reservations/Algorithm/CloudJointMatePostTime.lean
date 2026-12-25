import CloudJointMateOrdinary
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polytime filtering, parity replay, and reserve instructions for ordinary rows. -/

namespace Reservations.Paper.Cable.Mate.Post
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime ChoicesAt
set_option maxHeartbeats 1900000
set_option maxRecDepth 11600

abbrev salesCode := encList Mate.orderCode
abbrev paymentCode := encPair (encPair Market.quotesCode linksCode) salesCode
abbrev keptCode := encPair Mate.runCode linksCode

section
attribute [local irreducible] encPair encList encNat encUnary encBool encRat encBits
  Mate.all unmask Receipt.lowPrice Receipt.pairs ChoicesAt.equal replay

theorem unused_poly : ComputableInPolyTime
    (fun p : Forest × Order => unused p.1 p.2)
    (encPair forestCode Mate.orderCode) encBool := by
  have sites := (ComputableInPolyTime.map (id' (encIn:=contactCode)).snd'.fst').comp
    (fst forestCode Mate.orderCode)
  exact bool_not.comp (contains sites (snd forestCode Mate.orderCode).fst'.fst'.fst'.fst')

theorem purchases_poly : ComputableInPolyTime
    (fun p : OldRows.Program × Forest => purchases p.1 p.2) runCode salesCode :=
  filterWith unused_poly (snd OldRows.programCode forestCode) all_poly

theorem pair_poly : ComputableInPolyTime pair Mate.orderCode pairRowCode := by
  have o := id' (encIn:=Mate.orderCode)
  exact (unmask_poly.comp o.snd'.fst').prod
    (o.fst'.snd'.snd'.fst'.prod o.snd'.snd'.snd'.snd'.fst')

attribute [local irreducible] purchases pair

theorem ordinary_poly : ComputableInPolyTime
    (fun p : OldRows.Program × Forest => ordinary p.1 p.2) runCode pairRowsCode :=
  (listReverse pairRowCode).comp ((ComputableInPolyTime.map pair_poly).comp purchases_poly)

theorem retained_poly : ComputableInPolyTime
    (fun p : (OldRows.Program × Forest) × Rows => retained p.1.1 p.1.2 p.2)
    keptCode linksCode :=
  replay_poly.comp ((snd runCode linksCode).prod (ordinary_poly.comp (fst runCode linksCode)))

theorem receipt_poly : ComputableInPolyTime
    (fun p : ((Market.Quotes × Rows) × List Order) × ℕ =>
      receipt p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair paymentCode encNat) srcCode := by
  have q := fst paymentCode encNat
  have i := snd paymentCode encNat
  have o := listGetD_binary (encA:=Mate.orderCode) default q.snd' i
  have p := pair_poly.comp o
  have held := listGetD_binary (encA:=indexCode) (0,0) q.fst'.snd' i
  have same := Receipt.compare_poly.comp (held.prod p.snd'.fst')
  have r := ite' same p.snd'.snd' p.snd'.fst'
  have sale := o.snd'.snd'.snd'
  have win := Receipt.cheap_poly.comp (q.fst'.fst'.prod (r.prod sale.snd'.snd'.fst'))
  exact win.prod (p.fst'.prod (Receipt.pairs_poly.comp (p.fst'.prod (unmask_poly.comp sale.fst'))))

attribute [local irreducible] receipt

theorem receipts_poly : ComputableInPolyTime
    (fun p : (Market.Quotes × Rows) × List Order => receipts p.1.1 p.1.2 p.2)
    paymentCode srcsCode :=
  mapWith receipt_poly id' (binary_range.comp ((length_list Mate.orderCode).comp
    (id' (encIn:=paymentCode)).snd'))
end
end Reservations.Paper.Cable.Mate.Post
#print axioms Reservations.Paper.Cable.Mate.Post.ordinary_poly
#print axioms Reservations.Paper.Cable.Mate.Post.receipts_poly
