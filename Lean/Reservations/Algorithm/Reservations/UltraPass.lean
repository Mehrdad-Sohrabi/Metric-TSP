import Reservations.UltraControl

/-!
# The unrolled packed evaluator covers all 45 Bernstein coefficients

The Boolean conjunction in the fast kernel is compared by definitional
equality. The indices count ones in binary groups of sizes 2, 4 and 2.
-/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset CopoSquare
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 20000

def passOne (B : IntBox) (e : PackEM) (I T A : ℕ) : Bool :=
  let w := B.terms I T A
  rnd w.pos w.neg (correction B e I T A) w.divisor B.margin

def passAll (B : IntBox) (e : PackEM) : Bool :=
  passOne B e 0 0 0 && passOne B e 0 0 1 && passOne B e 0 0 2 &&
  passOne B e 0 1 0 && passOne B e 0 1 1 && passOne B e 0 1 2 &&
  passOne B e 0 2 0 && passOne B e 0 2 1 && passOne B e 0 2 2 &&
  passOne B e 0 3 0 && passOne B e 0 3 1 && passOne B e 0 3 2 &&
  passOne B e 0 4 0 && passOne B e 0 4 1 && passOne B e 0 4 2 &&
  passOne B e 1 0 0 && passOne B e 1 0 1 && passOne B e 1 0 2 &&
  passOne B e 1 1 0 && passOne B e 1 1 1 && passOne B e 1 1 2 &&
  passOne B e 1 2 0 && passOne B e 1 2 1 && passOne B e 1 2 2 &&
  passOne B e 1 3 0 && passOne B e 1 3 1 && passOne B e 1 3 2 &&
  passOne B e 1 4 0 && passOne B e 1 4 1 && passOne B e 1 4 2 &&
  passOne B e 2 0 0 && passOne B e 2 0 1 && passOne B e 2 0 2 &&
  passOne B e 2 1 0 && passOne B e 2 1 1 && passOne B e 2 1 2 &&
  passOne B e 2 2 0 && passOne B e 2 2 1 && passOne B e 2 2 2 &&
  passOne B e 2 3 0 && passOne B e 2 3 1 && passOne B e 2 3 2 &&
  passOne B e 2 4 0 && passOne B e 2 4 1 && passOne B e 2 4 2

theorem pass_eq (V A lo hi dl dh : ℕ) (low : Bool) (H0 H1 e1 e2 pmin : ℕ)
    (e : EM) (t : PackEM) :
    passAll (IntBox.ofInputs V A lo hi dl dh low H0 H1 e1 e2 pmin e) t =
      trial V A lo hi dl dh low H0 H1 e1 e2 pmin t := by
  rfl

attribute [local irreducible] passOne

theorem pass_at (B : IntBox) (e : PackEM) (h : passAll B e = true)
    {I T A : ℕ} (hI : I ≤ 2) (hT : T ≤ 4) (hA : A ≤ 2) :
    passOne B e I T A = true := by
  simp only [passAll, Bool.and_eq_true] at h
  interval_cases I <;> interval_cases T <;> interval_cases A
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2
end Reservations.Exterior.CertKernel.Ultra
