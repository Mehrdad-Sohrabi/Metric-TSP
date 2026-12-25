import Reservations.Booked

/-!
# Surviving pools, primary completion, and the resulting cover vector

The surviving portions use the original mass only once per direction.
The supply of extra labels need only include distinct endpoints and
may omit all columns whose head would be the new twin.
-/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {I P C : Type} [Fintype I] {F : Offer n I P C}
  {x c : Edge n → ℝ} {s : I → ℝ} {least : I → Edge n} {z : ℝ}

structure PrimaryFlow (F : Offer n I P C) (x c : Edge n → ℝ) (s : I → ℝ) where
  a : Dir I → Flow n
  u : Dir I → Cities n
  v : Dir I → Cities n
  nn : ∀ d h t, 0 ≤ a d h t
  vol : ∀ d, volume (a d) ≤ 1
  split : ∀ h t, ∑ d, a d h t ≤ cleared x F.root h t
  prim : ∀ d, F.accepts (.primary d) (a d)
  pick : ∀ d, F.admits (.primary d) (u d) (v d)
  price : ∀ d, p*twinCost c F.root s(u d,v d) ≤ (Column.J:ℝ)*s d.1
  extras : ∀ h t : Cities n, h ≠ Fin.last n → h ≠ t → F.admits .extra h t

namespace PrimaryFlow
variable (A : PrimaryFlow F x c s)

def factor (z : ℝ) := (1-Retention.eta z/2)⁻¹

theorem scale (hz : z ∈ Set.Ioo (0:ℝ) 1) : 1 ≤ factor z := by
  unfold factor
  rw [Retention.threshold]
  exact (one_le_inv₀ (by linarith [hz.2])).mpr (by linarith [hz.1])

def left (z : ℝ) := residual x F.root (factor z) A.a
def done (d : Dir I) := finish (A.a d) (A.u d) (A.v d)
def start (z : ℝ) := F.booked (A.left z) A.done

theorem main (d : Dir I) : F.accepts (.primary d) (A.done d) :=
  finish_supported _ (A.prim d) (A.pick d)

theorem remnant (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    F.accepts .extra (A.left z) := by
  intro h t ne
  have hi := residual_le x F.root (factor z) A.nn h t
  have lo := residual_nonneg hx F.root (scale hz) A.split h t
  have pos := (lt_of_le_of_ne lo (Ne.symm ne)).trans_le hi
  apply A.extras
  · rintro rfl
    simp [directed] at pos
  · rintro rfl
    simp [directed,splitPoint_diag] at pos

theorem nonnegative (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ A.start z :=
  F.booked_nn (residual_nonneg hx F.root (scale hz) A.split)
    fun d h t => (A.nn d h t).trans (finish_ge _ (A.vol d) _ _ h t)

def deficit := ∑ d, s d.1*(1-volume (A.a d))

variable [DecidableEq I] [Fintype C]

omit [DecidableEq I] in
theorem total (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (good : ∀ j, (F.buy j).Good c least) :
    Diagram.costs F c ⬝ᵥ A.start z ≤
    2*(Column.p:ℝ)*factor z + (Column.J:ℝ)*A.deficit := by
  have hp : p = (Column.p:ℝ) := by norm_num [p,Column.p]
  rw [start,booked_cost (A.remnant hx hz) A.main good]
  have h := completed_bound hc hx F.root (scale hz) (show 0 ≤ p by norm_num [p])
    unit A.a A.vol A.u A.v (fun d => (Column.J:ℝ)*s d.1) A.price
  simp only [← hp,deficit,mul_sum,← mul_assoc] 
  exact h

variable [PartialOrder P] {V : P → Type} (H : Cells (Cities n) V)
  [∀ q, DecidableEq (V q)] (S : ∀ q, Finset (Test (V q)))

theorem covers (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (d : Dir I) : (incidence S (F.arcs H) F.target *ᵥ A.start z) (.inr d) = 1 := by
  rw [start,booked_direction (A.remnant hx hz) A.main,done,finish_unit]

theorem comparison (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (q : P) (X : ↥(S q)) :
    incoming x F.root (factor z) (H.expand X.val.inside) (H.expand X.val.outside) ≤
    (incidence S (F.arcs H) F.target *ᵥ A.start z) (.inl ⟨q,X⟩) +
      lost A.a (F.owned q) (H.expand X.val.inside) (H.expand X.val.outside) := by
  rw [start,booked_test (A.remnant hx hz) A.main]
  exact contribution_after x F.root (factor z) A.a A.vol A.u A.v _ _ _

end PrimaryFlow
end Reservations.Purchase.Offer
