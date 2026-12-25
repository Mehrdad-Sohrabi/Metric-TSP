import CloudSupportRoutine
import Deterministic.NormalizeTime

/-! # Finite-alphabet TM2 compiler for the standalone support routine -/
namespace Reservations.Paper.Spread
open Turing Turing.MultiTapeTM

theorem prepared_machine : Machine suppliedEncoding suppliedEncoding prepared :=
  compile prepared_poly

theorem run_machine {next : Packed → List ℕ}
    (time : ComputableInPolyTime next suppliedEncoding natEncoding) :
    Machine suppliedEncoding natEncoding (run next) :=
  compile (run_poly time)

end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.prepared_machine
#print axioms Reservations.Paper.Spread.run_machine
