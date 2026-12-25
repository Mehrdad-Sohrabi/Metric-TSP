import Reservations.PanelConditional

/-!
# From the conditional slot means to the verified layout certificate

The quantities named in the pricing inequalities are expressed through
the conditional means under the uniform mask and actual slot coins.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1100000

def extract (L : Layout) (i : ℕ) (b : Bool) :=
  totals (number L) i b (entries L i b)

def averages (L : Layout) :=
  means (number L) (extract L 0 false) (extract L 0 true)
    (extract L 1 false) (extract L 1 true) (extract L 2 false) (extract L 2 true)

theorem price_certificate (L : Layout) :
    PriceBounds (combined (number L) (averages L)) := by
  have he : combined (number L) (averages L) = L.prices := by cases L <;> rfl
  rw [he]
  exact layout_prices _

def slotValue (p : PanelTotals) (r : Bool) := if r then p.right else p.left

theorem scaled_extract (L : Layout) (u : Data) (r : Bool) :
    scaledTotal L u r =
    (slotValue (extract L (state u) (rightBit u)) r : ℝ) /
    (16 * (unit : ℝ) * (assignmentCount (number L) : ℝ)) := by
  cases r <;> rfl

def activeOwn (f : Data → Bool → ℝ) :=
  (f (1,0,false) false + f (1,0,false) true + f (1,0,true) false + f (1,0,true) true +
   f (0,0,false) false + f (0,0,false) true + f (0,0,true) false + f (0,0,true) true)/4

structure Matches (m : Means) (f : Data → Bool → ℝ) : Prop where
  leftA : (m.leftA : ℝ) = f (0,1,false) false
  rightA : (m.rightA : ℝ) = f (1,1,false) false
  own : (m.own : ℝ) = activeOwn f
  diff₀ : (m.diff₀ : ℝ) = f (0,0,false) false - f (0,0,true) false
  diff₁ : (m.diff₁ : ℝ) = f (0,0,true) true - f (0,0,false) true

theorem match_averages (L : Layout) : Matches (averages L) (scaledTotal L) := by
  constructor <;> simp only [averages,means,activeOwn,scaled_extract,slotValue,
      state,rightBit,zero_ne_one,ite_false,ite_true,decide_false,decide_true,Bool.false_eq_true,
      Rat.cast_div,Rat.cast_intCast,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,
      Rat.cast_add,Rat.cast_sub,Int.cast_sub,Int.cast_add] <;> ring

namespace System.Profile

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

def conditional (p : D.Profile j) (u : Data) (r : Bool) :=
  8*D.mean (fun x s => padding2 (atData u (entryFee p.code r) (p.read x s))) /
    (16*(unit:ℝ))

theorem certified_means (p : D.Profile j) (reg : D.Regular) (hh : D.Distinct) :
    ∃ m : Means, Matches m p.conditional ∧ PriceBounds (combined (number p.code) m) := by
  have he : p.conditional = scaledTotal p.code :=
    funext fun u => funext fun r => p.conditional_price reg hh r u
  rw [he]
  exact ⟨_,match_averages _,price_certificate _⟩

end System.Profile
end Reservations.Selection
#print axioms Reservations.Selection.System.Profile.certified_means
