import Reservations.PaperRealization
import Reservations.PaperOrientedGeometry

/-!
# Simultaneous realization of the supplementary list, §13

Reverse the deletion at the upper owner when necessary. The new
survivors include the supplementary target. Each old row either
stays fixed or would supply the last row of a forbidden plane.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open Cover.CycleTree (Represents)
open scoped Classical
set_option maxHeartbeats 1850000
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}

namespace SupplementRow
variable {j : J} (S : D.SupplementRow j)

def switched (d : J → Bool) := Function.update d S.q.k (!S.q.c)

theorem realized (d : J → Bool) :
    D.PresentAt (S.switched d) (D.ht S.q.i) S.target := by
  let d' := S.switched d
  have mark := D.mark_present d' S.q.below (D.repr_top S.q.c S.q.b S.q.earlier
    (S.q.pair.trans (add_comm _ _))).1
  have curr := D.present_lower d' S.q.earlier.le mark
  have old : D.Below (D.ht S.q.i + 1) (D.mark S.q.k) :=
    fun t ht => S.old t (by omega)
  have slot := (D.top S.q.i S.q.b).1
  have eq : S.q.c = !(d' S.q.k) := by simp [d',switched]
  have image : D.project d' (D.ht S.q.i) (D.value S.q.k S.q.c) = D.mark S.q.k := by
    rw [eq,D.project_mark d' S.q.earlier,D.project_fix d' old]
  rw [S.q.pair,map_add,D.project_fix d' slot,image,←S.target_eq] at curr
  exact curr

theorem test_mark : S.test + D.mark S.q.i = D.mark S.q.k := by
  rw [test,add_assoc,double_zero,add_zero]

variable [Fintype I]

theorem kept {l : I → V × V} (hg : Represents l D.raw univ) (hh : D.Distinct)
    (d : J → Bool) {x : A} (hx : D.LowSlot (D.ht S.q.i) x)
    (mem : D.PresentAt d (D.ht S.q.i) (D.value S.q.i (!S.q.b) + x)) :
    D.PresentAt (S.switched d) (D.ht S.q.i) (D.value S.q.i (!S.q.b) + x) := by
  by_cases same : S.test = x
  · rw [←same]
    exact S.realized d
  have boot : ∀ t, t ≠ S.q.k → d t = S.switched d t := fun t h => by simp [switched,h]
  have old : D.Below (D.ht S.q.i + 1) (D.mark S.q.k) := fun t ht => S.old t (by omega)
  have xt : D.Below (D.ht S.q.i + 1) (D.value S.q.i (!S.q.b) + x) := by
    obtain ⟨i,e,lt,rfl⟩ := hx
    exact (D.repr_top (!S.q.b) e lt rfl).1
  rcases D.switch_effect boot S.q.earlier old xt mem with hit|change
  · exact hit
  exfalso
  have hb : D.LowSlot (D.ht S.q.i) S.test := D.mark_sum_low S.old S.slot
  refine D.changed_impossible hg hh (d:=S.switched d) S.q.b hb hx same
    ⟨_,_,_,_,S.am,S.lower⟩ ?_ ?_ ?_ ?_ ?_
  · rw [S.test_mark]
    exact hh.sep S.q.k
  · rw [S.test_mark]
    exact hh.nz _
  · rw [S.test_mark]
    exact D.mark_present _ S.q.earlier old
  · rw [S.test_mark,add_comm,←S.target_eq]
    exact S.realized d
  have eq : D.value S.q.i (!S.q.b) + x + D.mark S.q.k = S.test + D.value S.q.i S.q.b + x := by
    rw [test,←D.partner S.q.i S.q.b]
    calc
      _ = D.value S.q.i (!S.q.b) + x + D.mark S.q.k +
          (D.value S.q.i S.q.b + D.value S.q.i S.q.b) := by rw [double_zero,add_zero]
      _ = _ := by abel
  rwa [eq] at change

theorem simultaneous {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) (g : D.Regular) (d : J → Bool) :
    ∀ x ∈ D.opposite (D.ActiveRows d) S.q.i S.q.b,
      D.PresentAt (S.switched d) (D.ht S.q.i) (D.value S.q.i (!S.q.b) + x) := by
  intro x hx
  rcases hx.2 with base|⟨j',T,eq⟩
  · apply S.kept hg hh d hx.1
    obtain ⟨k,e,lt,rfl⟩ := hx.1
    exact D.base_at (D.repr_top _ _ lt rfl) base
  obtain ⟨k,e,lt,rfl⟩ := hx.1
  obtain ⟨hi,_,ht⟩ := T.hit hh lt eq
  rw [ht,S.unique hh g T hi.symm]
  exact S.realized d

end SupplementRow

variable (D) [Fintype I]

theorem active_layer {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) (g : D.Regular) (gen : D.EarlierGenerators)
    (d : J → Bool) (j : J) (b : Bool) : ∃ W : Type, Nonempty (D.Layer (D.ActiveRows d) j b W) := by
  by_cases added : ∃ (i : J) (S : D.SupplementRow i), j = S.q.i ∧ b = S.q.b
  · obtain ⟨i,S,rfl,rfl⟩ := added
    exact D.realize hg hh gen _ _ (S.switched d) (S.simultaneous hg hh g d)
  apply D.realize hg hh gen _ _ d
  intro x hx
  obtain ⟨k,e,lt,rfl⟩ := hx.1
  rcases hx.2 with base|⟨i,S,eq⟩
  · exact D.base_at (D.repr_top _ _ lt rfl) base
  obtain ⟨hi,hb,_⟩ := S.hit hh lt eq
  exact (added ⟨i,S,hi,hb⟩).elim

variable [Fintype A]

theorem active_paths {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) (g : D.Regular) (gen : D.EarlierGenerators)
    (d : J → Bool) (j : J) (b : Bool) :
    ∃ P : D.Outward (D.ActiveRows d) j b, P.KeepsMarks := by
  obtain ⟨W,⟨L⟩⟩ := D.active_layer hg hh g gen d j b
  exact L.outward hh

end Reservations.Selection.System
