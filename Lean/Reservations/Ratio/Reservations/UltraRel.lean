import Reservations.UltraGrid
/-! ## Correspondence between a packed integer and an ordinary matrix -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset CopoSquare

def Covers (x : ℕ) (m : M) : Prop :=
  ∃ q : ℕ, x = tab (getN m) + q*top ∧ ∀ i j : ℕ, i < 8 → j < 8 → getN m i j ≤ q

structure Represents (e : PackEM) (m : EM) : Prop where
  e000 : Covers e.e000 m.e000
  e001 : Covers e.e001 m.e001
  e010 : Covers e.e010 m.e010
  e011 : Covers e.e011 m.e011
  e100 : Covers e.e100 m.e100
  e101 : Covers e.e101 m.e101
  e110 : Covers e.e110 m.e110
  e111 : Covers e.e111 m.e111

def RawSound : Prop :=
  ∀ {n : ℕ} {m : M} {pos negS dv e2 : ℕ}, Covers n m →
    rnd pos negS n dv e2 = true →
    Copos (fun i j : Fin 8 => (pos:ℝ) - (negS + (getN m i j : ℝ)) - e2 * (dv : ℝ))
end Reservations.Exterior.CertKernel.Ultra
