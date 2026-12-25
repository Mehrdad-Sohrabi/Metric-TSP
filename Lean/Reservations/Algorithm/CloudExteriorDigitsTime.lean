import CloudExteriorDigits
import CloudSideTimePrice

/-! Polynomial bit complexity for the weighted histogram. The weights
and the base are binary. The rank to be queried and each edge exponent
are polynomially bounded, as expressed by their unary certificates. -/
namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime
open MetricTSP (edgePairs)
set_option maxHeartbeats 700000
attribute [local irreducible] encUnary encNat encRat encIntBin encPair encList

variable {counter : Counter} {α : Type} {src : α ↪ List Bool} {n : α → ℕ}
    {w r : α → Pair → ℕ} {j : α → ℕ}
    (time : ComputableInPolyTime counter (encPair encUnary (encList encNat)) encIntBin)
    (hn : ComputableInPolyTime n src encUnary)
    (hw : ComputableInPolyTime (fun p : α × Pair => w p.1 p.2)
      (encPair src (encPair encUnary encUnary)) encNat)
    (hr : ComputableInPolyTime (fun p : α × Pair => r p.1 p.2)
      (encPair src (encPair encUnary encUnary)) encUnary)
    (hj : ComputableInPolyTime j src encUnary)
include time hn hw

theorem total_time :
    ComputableInPolyTime (fun a => total counter (n a) (w a)) src encNat :=
  intBin_toNat.comp (time.comp (hn.prod (mapWithInput (f:=w)
    (Paper.SmallCut.pairs_poly.comp hn) hw)))

include hr hj in
theorem histogram_time :
    ComputableInPolyTime (fun a => histogram counter (n a) (w a) (r a) (j a)) src encNat := by
  have b := binary_add' (total_time (w:=w) time hn hw) (const 1)
  have input := fst src (encPair encUnary encUnary)
  have packed := binary_mul' hw (binary_pow' (b.comp input) hr)
  have terms := total_time (w:=fun a e => w a e * (total counter (n a) (w a)+1) ^ r a e)
    time hn packed
  exact binary_mod' (binary_div' terms (binary_pow' b hj)) b

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.histogram_time
