import Reservations.ProposalNextCandidates
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Exact integer test for the high-cell intervals

All four endpoints are scaled by one common denominator. The test
keeps the signed term before taking the positive part, so it works
also when the heavy mass exceeds the reduced total.
-/
namespace Reservations.Laminar.HeadSite.HighGrid
set_option maxRecDepth 7000
set_option maxHeartbeats 700000
def scale : ℤ := 5242880000

def mark (a : ℤ) : ℤ := max 2097152000 a

def cell (k K a b l r : ℤ) : ℤ :=
  let u := mark a
  let v := mark b
  let C := min (K*k*b) (K*b+(scale+r)*(K-1))
  let z := max 0 (3732930560*K*k-2*C)
  let w := fun t => (3732930560-t)*(K*(4*scale+l)-2*C)+u*z
  max 0 (min (w u) (w v))

def rebate (l : ℤ) : ℤ :=
  if l ≤ scale then min (7115*scale) (7930*scale-1400*l) else 6530*(2*scale-l)

def accepts (k : ℕ) (a b l r : ℤ) : Bool :=
  let K : ℤ := max 1 k
  let W := cell k K a b l r
  let A := (rebate l-10000*a)*4*K*scale
  if 5*l ≥ 8*scale then
    decide (653*4*K*scale*scale ≤ 2500*a*(4*K*scale)+3900*W)
  else
    decide (A*(3732930560-mark a) ≤ 20000*scale*W ∧ A ≤ 90000*W ∧
      A*(4*scale+r) ≤ 234000*(2*scale-r)*W)

def test (k : ℕ) : ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, a,b,l,r => accepts k a b l r
  | d+1, a,b,l,r =>
    accepts k a b l r ||
      if r-l ≤ b-a then
        test k d a ((a+b)/2) l r && test k d ((a+b)/2) b l r
      else test k d a b l ((l+r)/2) && test k d a b ((l+r)/2) r

def grid (k : ℕ) : Bool :=
  test k 22 0 3730309120 2097152000 5242880000 &&
  test k 22 0 3730309120 5242880000 8388608000 &&
  test k 22 0 3730309120 8388608000 10485760000

end Reservations.Laminar.HeadSite.HighGrid
