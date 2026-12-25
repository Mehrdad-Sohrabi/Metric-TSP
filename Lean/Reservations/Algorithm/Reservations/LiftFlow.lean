import Reservations.LinkOffer
import Reservations.Twins

/-!
# Booking a directed flow on the actual columns of a purchase

Each supported position picks one eligible column. Coincident columns
are allowed. A linear form on the resulting multiplicities can be
evaluated before choosing the columns if it agrees on every option.
-/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1700000
variable {n : ℕ} {I P C : Type} (F : Offer n I P C)

def admits (k : Scope (Dir I) P) (h t : Cities n) :=
  ∃ j, F.scope j = k ∧ F.edge j = (h,t)

def accepts (k : Scope (Dir I) P) (f : Flow n) :=
  ∀ h t, f h t ≠ 0 → F.admits k h t

def book (k : Scope (Dir I) P) (f : Flow n) (j : C) :=
  ∑ h, ∑ t, if a : F.admits k h t then (if a.choose = j then f h t else 0) else 0

variable {F} {k : Scope (Dir I) P} {f : Flow n}

theorem book_nn (F : Offer n I P C) (k : Scope (Dir I) P)
    (hf : ∀ h t, 0 ≤ f h t) : 0 ≤ F.book k f := by
  intro j
  change (0:ℝ) ≤ _
  refine sum_nonneg fun h _ => sum_nonneg fun t _ => ?_
  split_ifs <;> first | exact le_rfl | exact hf _ _

variable [Fintype C]

theorem book_price (ok : F.accepts k f) (g : C → ℝ) (w : Flow n)
    (agrees : ∀ j, F.scope j = k → g j = w (F.edge j).1 (F.edge j).2) :
    g ⬝ᵥ F.book k f = ∑ h, ∑ t, w h t * f h t := by
  unfold dotProduct book
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases a : F.admits k h t
  · have hh := agrees a.choose a.choose_spec.1
    rw [a.choose_spec.2] at hh
    simp [a, mul_ite,← hh]
  · have he : f h t = 0 := Classical.byContradiction fun ne => a (ok h t ne)
    simp [a,he]

theorem book_primary [DecidableEq I] (ok : F.accepts k f) (d : Dir I) :
    (fun j => if F.target j = some d then (1:ℝ) else 0) ⬝ᵥ F.book k f =
      if k.direction = some d then volume f else 0 := by
  rw [book_price ok _ (fun _ _ => if k.direction = some d then 1 else 0) (by
    intro j hj
    rw [F.target_eq]
    simp only [hj])]
  by_cases h : k.direction = some d <;> simp [h,volume]

end Reservations.Purchase.Offer
