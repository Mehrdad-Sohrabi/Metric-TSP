import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Integer scaling of a branch and one of its mark layers

All currency amounts in the final comparison are in millionths.
The rank price is in thousandths per unit of height, integrated
over an interval of length at most 292 thousandths. -/
namespace Reservations.Bands.Region.Schedule.DensityTest

def budget (a k d L U V : ℤ) :=
  619610*a + 239972*k - 259072 - 116013*d + 166130*U + 57300*V -
    130960*L + (if L = 1 then 15130 else 0)

def demand (a k m j b s : ℤ) :=
  1185*(a+2*k-j) + 1250*m - 856*b - 1140*s

structure Profile (a k p d z L y U V : ℤ) : Prop where
  ha : 0 ≤ a
  hk : 1 ≤ k
  hp : 2 ≤ p
  hd : 0 ≤ d
  hd' : d+1 ≤ k
  hz : 1 ≤ z
  hl : 1 ≤ L
  hy : 0 ≤ y
  ht : 3 ≤ a+2*k
  main : L ≤ a+y+(if k=1 then 1 else 0)
  paid : y ≤ U
  live : y+z-L ≤ U
  seen : y ≤ V
  few : 2*L+2*y-2*k ≤ V
  total : 2*a+4*(k-1)-p ≤ V

theorem budget_nn {a k p d z L y U V : ℤ} (h : Profile a k p d z L y U V) :
    0 ≤ budget a k d L U V := by
  cases h
  unfold budget
  split <;> omega

end Reservations.Bands.Region.Schedule.DensityTest
