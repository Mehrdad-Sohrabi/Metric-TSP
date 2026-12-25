import Reservations.PanelMeasure
import Reservations.RowProperties

/-!
# Local bit independence for the donor panels

The two-dimensional span of a slot and its mark contains exactly
the two slots, the mark and zero. Distinct owners have disjoint
nonzero spans. Later pivots can be appended one by one.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits
open scoped Classical
set_option maxHeartbeats 750000

variable {R I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def adjoin (a : A) (r : R → A) : Option R → A := fun i => i.elim a r

theorem adjoin_fresh [Fintype R] {r : R → A} {a : A} {k : ℕ}
    (h : D.Fresh r) (top : D.Top k a) (lt : k < D.n) (low : ∀ i, D.Below k (r i)) :
    D.Fresh (adjoin a r) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change (∑ i,x i • adjoin a r i) = 0 at hx
    rw [Fintype.sum_option] at hx
    change x none • a + (∑ i,x (some i) • r i) = 0 at hx
    have h0 := congrArg (D.test k) hx
    simp [map_sum,map_smul,top.2,fun i => low i _ le_rfl] at h0
    rw [h0,zero_smul,zero_add] at hx
    have hh : (fun i => x (some i)) = 0 := h.inj (hx.trans (map_zero _).symm)
    funext i
    cases i with
    | none => exact h0
    | some i => exact congrFun hh i
  · rintro (_|i)
    · exact fun l hl => top.1 _ (lt.trans_le hl)
    · exact h.bounded i

def plane (i : J) (b : Bool) (u v : F) := u • D.value i b + v • D.mark i

theorem plane_values (i : J) (b : Bool) (u v : F) :
    D.plane i b u v = 0 ∨ D.plane i b u v = D.mark i ∨
      ∃ c, D.plane i b u v = D.value i c := by
  rcases binary u with rfl|rfl <;> rcases binary v with rfl|rfl
  · exact .inl (by simp [plane])
  · exact .inr (.inl (by simp [plane]))
  · exact .inr (.inr ⟨b,by simp [plane]⟩)
  · exact .inr (.inr ⟨!b,by
      simp only [plane,one_smul,← D.partner i b,← add_assoc,double_zero,zero_add]⟩)

theorem plane_zero (h : D.Distinct) (i : J) (b : Bool) (u v : F)
    (hz : D.plane i b u v = 0) : u = 0 ∧ v = 0 := by
  have hu := congrArg (D.test (D.ht i)) hz
  simp [plane,map_smul,(D.top i b).2,D.mark_lower i _ le_rfl] at hu
  subst u
  refine ⟨rfl,?_⟩
  rcases binary v with rfl|rfl
  · rfl
  · simp [plane,h.nz] at hz

theorem planes_disjoint (h : D.Distinct) {i j : J} (ne : i ≠ j) (b c : Bool)
    {u v w z : F} (eq : D.plane i b u v = D.plane j c w z) : D.plane i b u v = 0 := by
  rcases D.plane_values i b u v with a|a|⟨b',a⟩
  · exact a
  · rcases D.plane_values j c w z with d|d|⟨c',d⟩
    · exact eq.trans d
    · exact False.elim (ne (h.inj (a.symm.trans (eq.trans d))))
    · exact False.elim (h.sep i j c' (a.symm.trans (eq.trans d)))
  · rcases D.plane_values j c w z with d|d|⟨c',d⟩
    · exact eq.trans d
    · exact False.elim (h.sep j i b' (d.symm.trans (eq.symm.trans a)))
    · exact False.elim (ne (D.slot_unique h (a.symm.trans (eq.trans d))).1)

/-- Four independent lower bits for a pair of slots at distinct indices. -/
def pairRows (i j : J) (b c : Bool) : Fin 4 → A :=
  ![D.value i b,D.mark i,D.value j c,D.mark j]

theorem pair_fresh (h : D.Distinct) {i j : J} (ne : i ≠ j) (b c : Bool) :
    D.Fresh (D.pairRows i j b c) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hh : D.plane i b (x 0) (x 1) + D.plane j c (x 2) (x 3) = 0 := by
      simpa [combination,pairRows,plane,Fin.sum_univ_succ,add_assoc] using hx
    have eq := add_right_cancel (hh.trans (double_zero _).symm)
    have zero := D.planes_disjoint h ne b c eq
    obtain ⟨h0,h1⟩ := D.plane_zero h i b _ _ zero
    obtain ⟨h2,h3⟩ := D.plane_zero h j c _ _ (eq.symm.trans zero)
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro k
    fin_cases k
    · exact D.value_below _ _
    · exact D.mark_below _
    · exact D.value_below _ _
    · exact D.mark_below _

theorem pair_lower {i j : J} (b c : Bool) {k : ℕ} (hi : D.ht i < k) (hj : D.ht j < k)
    (t : Fin 4) : D.Below k (D.pairRows i j b c t) := by
  intro m hm
  fin_cases t
  · exact (D.top i b).1 _ (hi.trans_le hm)
  · exact D.mark_lower i _ (hi.le.trans hm)
  · exact (D.top j c).1 _ (hj.trans_le hm)
  · exact D.mark_lower j _ (hj.le.trans hm)

def singleRows (k i j : J) (d b c : Bool) :=
  adjoin (D.value k d) (D.pairRows i j b c)

theorem single_fresh (h : D.Distinct) {k i j : J} (ne : i ≠ j)
    (hi : D.ht i < D.ht k) (hj : D.ht j < D.ht k) (d b c : Bool) :
    D.Fresh (D.singleRows k i j d b c) :=
  D.adjoin_fresh (D.pair_fresh h ne b c) (D.top k d) (D.bound k)
    (D.pair_lower b c hi hj)

def doubleRows (l k i j : J) (e d b c : Bool) :=
  adjoin (D.value l e) (D.singleRows k i j d b c)

theorem double_fresh (h : D.Distinct) {l k i j : J} (ne : i ≠ j)
    (hi : D.ht i < D.ht k) (hj : D.ht j < D.ht k) (hk : D.ht k < D.ht l)
    (e d b c : Bool) : D.Fresh (D.doubleRows l k i j e d b c) := by
  apply D.adjoin_fresh (D.single_fresh h ne hi hj d b c) (D.top l e) (D.bound l)
  rintro (_|i')
  · exact fun m hm => (D.top k d).1 _ (hk.trans_le hm)
  · exact D.pair_lower b c (hi.trans hk) (hj.trans hk) i'

end Reservations.Selection.System
#print axioms Reservations.Selection.System.double_fresh
