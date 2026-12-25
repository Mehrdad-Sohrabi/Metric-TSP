import Reservations.PanelLaw

/-!
# §13, direct mask counts for an isolated type-one owner

Use lower slot a, its mark D, singleton s and its mark as the four base bits.
On a successful edge the last two vanish. If the upper mark depends on
these four bits, only its first two coefficients matter. The unique
exception to the 640 estimate is that both coefficients are one.
-/
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Signed.Table
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

abbrev Base := Fin 4 → F
abbrev Coins := Fin 3 → Bool

def protectedKey (a p : ℕ) : Bool :=
  paidPair a p && (decide (2 < a) || decide (2 < p))

/-- The upper slot p and lower slot a must have the same bit. The full
regime at the adjacent type-zero owner excludes p = H = 0. -/
def indicator (p H : F) (z : Base) (s : Coins) : ℕ :=
  if decide (z 2 = 0) && decide (z 3 = 0) && s 2 && decide (p = z 0)
    && !(decide (p = 0) && decide (H = 0))
    && !protectedKey (digit (z 0) (z 1) (s 1)) (digit p H (s 0))
  then 1 else 0

def dependentGrid (u v : F) (w : Option (Fin 4) → F) (s : Coins) :=
  indicator (w none) (u*w (some 0)+v*w (some 1)) (w ∘ some) s

def freeGrid (w : Option (Option (Fin 4)) → F) (s : Coins) :=
  indicator (w none) (w (some none)) (fun i => w (some (some i))) s

def sameGrid (w : Base) (s : Fin 1 → Bool) : ℕ :=
  if decide (w 0 = 0) && decide (w 1 = 0) && decide (w 2 = 0)
      && decide (w 3 ≠ 0) && s 0 then 1 else 0

theorem dependent_sum : ∀ u v : F, ¬(u = 1 ∧ v = 1) →
    64 * (∑ w, ∑ s, dependentGrid u v w s) ≤ 640 := by
  decide +kernel

theorem free_sum : 32 * (∑ w, ∑ s, freeGrid w s) ≤ 640 := by
  decide +kernel

theorem same_sum : 512 * (∑ w, ∑ s, sameGrid w s) ≤ 640 := by
  decide +kernel

theorem exception_sum : 64 * (∑ w, ∑ s, dependentGrid 1 1 w s) = 768 := by
  decide +kernel

#print axioms dependent_sum
#print axioms free_sum
#print axioms same_sum
#print axioms exception_sum
end Reservations.Selection.System.Transfer.Isolated
