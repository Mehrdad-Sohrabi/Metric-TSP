module

public import Deterministic.Costs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.TM2.Reverse.Transfer

/-!
## From individual binary fractions to an integer distance table

This module discharges the bit-complexity obligation for input normalization.
The encodings are injective into bit strings. The compiled TM2 machine has
a finite alphabet on each stack.
-/

@[expose] public section

namespace Reservations
open MetricTSP Turing Turing.MultiTapeTM

abbrev matrixEncoding : MatrixInput ↪ List Bool := encPair encNat (encList encRat)
abbrev natEncoding : List ℕ ↪ List Bool := encList encNat
abbrev vectorEncoding : List ℚ ↪ List Bool := encList encRat
abbrev edgesEncoding : Edges ↪ List Bool := encList (encPair encNat encNat)
abbrev suppliedEncoding := encPair matrixEncoding vectorEncoding

def Machine {α β : Type} (i : α ↪ List Bool) (o : β ↪ List Bool) (f : α → β) : Prop :=
  ∃ cert : TM2ComputableInPolyTime i o f, ∀ s, Finite (cert.tm.Γ s)

theorem compile {α β : Type} {i : α ↪ List Bool} {o : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTime f i o) : Machine i o f :=
  hf.exists_tm2ComputableInPolyTime

theorem multiplier_poly : ComputableInPolyTime multiplier vectorEncoding encNat :=
  ComputableInPolyTime.binary_prod.comp (ComputableInPolyTime.map ComputableInPolyTime.rat_den)

theorem clearEntry_poly :
    ComputableInPolyTime (fun p : ℕ × ℚ => clearEntry p.1 p.2)
      (encPair encNat encRat) encNat := by
  have hD := ComputableInPolyTime.fst encNat encRat
  have hq := ComputableInPolyTime.snd encNat encRat
  have hnum := ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.rat_num.comp hq)
  have hdiv := ComputableInPolyTime.binary_div' hD (ComputableInPolyTime.rat_den.comp hq)
  exact ComputableInPolyTime.binary_mul.comp (hnum.prod hdiv)

theorem normalize_poly : ComputableInPolyTime normalize matrixEncoding natEncoding := by
  have hn := ComputableInPolyTime.fst encNat vectorEncoding
  have hqs := ComputableInPolyTime.snd encNat vectorEncoding
  have hm := ComputableInPolyTime.mapWith clearEntry_poly (multiplier_poly.comp hqs) hqs
  exact (ComputableInPolyTime.cons encNat).comp (hn.prod hm)

theorem normalize_machine : Machine matrixEncoding natEncoding normalize :=
  compile normalize_poly

end Reservations
