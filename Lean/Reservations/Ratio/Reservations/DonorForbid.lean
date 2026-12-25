import Reservations.DonorComplete
import Reservations.PaperChangedRow

/-!
# §13, two uses of the same pair

If the two endpoints are both present then the common upper slot,
the two lower slots and their three upper translates occur in the
projection. Lower contractions that also supply the sum of the two
lower slots would display all seven points of a forbidden plane.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.DonorGeometry
open Finset Parity Classical FixedShares
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2800000
set_option maxRecDepth 12500
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {d : J → Bool} {n : ℕ} {v b s a u w : A}

structure Fork (D : System I J A) (d : J → Bool) (n : ℕ) (v b s : A) : Prop where
  hi : D.test n v = 1
  left : D.LowSlot n b
  right : D.LowSlot n s
  different : b+s ≠ 0
  pivot : D.PresentAt d n v
  first : D.PresentAt d n (b+v)
  second : D.PresentAt d n (s+v)
  center : D.PresentAt d n (b+s+v)

namespace Fork
variable [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ) (hh : D.Distinct)
    (h : Fork D d n v b s)
include h hg
theorem forbid (T : Finset A) (occ : ∀ z ∈ T, D.LowSlot n z)
    (nb : b ∉ Submodule.span F (T : Set A)) (ns : s ∉ Submodule.span F (T : Set A))
    (nr : b+s ∉ Submodule.span F (T : Set A))
    (seen : D.ModAt d n (Submodule.span F (T : Set A)) (b+s)) : False :=
  D.no_seven hg h.hi h.left.off h.right.off T
    (fun z m => ⟨(occ z m).nz,(occ z m).present d,(occ z m).off⟩) nb ns nr
    (D.actual_mod (h.left.present d)) (D.actual_mod (h.right.present d))
    (D.actual_mod h.pivot) seen (D.actual_mod h.first) (D.actual_mod h.second)
    (D.actual_mod h.center)

theorem absent (seen : D.PresentAt d n (b+s)) : False := by
  apply h.forbid hg ∅ (by simp)
  · simpa using h.left.nz
  · simpa using h.right.nz
  · simpa using h.different
  exact D.actual_mod seen

include hh
theorem no_other (hu : D.LowSlot n u) (hw : D.LowSlot n w)
    (ub : u ≠ b) (us : u ≠ s) (sum : b+s = w+u) : False := by
  let T : Finset A := {u,u}
  have one : ∀ z ∈ T, D.LowSlot n z := by
    intro z hz
    have e : z = u := by simpa [T] using hz
    exact e.symm ▸ hu
  have skip {z : A} (nz : z ≠ 0) (ne : z ≠ u) :
      z ∉ Submodule.span F (T : Set A) := by
    simp only [T,Finset.coe_insert,Finset.coe_singleton]
    exact skip_pair nz ne ne (by rw [double_zero]; exact nz)
  apply h.forbid hg T one (skip h.left.nz ub.symm) (skip h.right.nz us.symm)
    (skip h.different (hu.no_sum hh h.left h.right).symm)
  apply D.plus_mod (y:=u)
  · rw [sum,add_assoc,double_zero,add_zero]
    exact hw.present d
  exact Submodule.subset_span (by simp [T])

theorem no_third (ha : D.LowSlot n a) (hu : D.LowSlot n u) (hw : D.LowSlot n w)
    (sum : b+s = w+u+a) : False := by
  let T : Finset A := {a,u}
  have one : ∀ z ∈ T, D.LowSlot n z := by
    intro z hz
    simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ha
    exact hu
  have skip {x y : A} (hx : D.LowSlot n x) (hy : D.LowSlot n y) (e : x+y = w+u+a) :
      x ∉ Submodule.span F (T : Set A) := by
    simp only [T,Finset.coe_insert,Finset.coe_singleton]
    apply skip_pair hx.nz _ _ (hx.no_sum hh ha hu)
    · intro hxa
      rw [hxa,add_comm a] at e
      exact hy.no_sum hh hw hu (add_right_cancel e)
    intro hxu
    rw [hxu,add_comm u,add_right_comm w] at e
    exact hy.no_sum hh hw ha (add_right_cancel e)
  have skip_sum : b+s ∉ Submodule.span F (T : Set A) := by
    simp only [T,Finset.coe_insert,Finset.coe_singleton]
    apply skip_pair h.different (ha.no_sum hh h.left h.right).symm
      (hu.no_sum hh h.left h.right).symm
    intro same
    rw [same,add_comm a,add_assoc w] at sum
    exact hw.nz (add_right_cancel (sum.symm.trans (zero_add _).symm))
  apply h.forbid hg T one (skip h.left h.right sum)
    (skip h.right h.left ((add_comm _ _).trans sum)) skip_sum
  apply D.plus_mod (y:=u+a)
  · rw [sum,add_assoc w u a,add_assoc,double_zero,add_zero]
    exact hw.present d
  exact Submodule.add_mem _ (Submodule.subset_span (by simp [T]))
    (Submodule.subset_span (by simp [T]))

end Fork
end Reservations.Selection.System.Transfer.DonorGeometry
#print axioms Reservations.Selection.System.Transfer.DonorGeometry.Fork.no_third
