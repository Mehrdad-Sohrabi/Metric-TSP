import Reservations.PaperSpecialZ

/-!
# The supplementary slot test in §13

With equal tops a slot sum rules out a double representation on
either side. With unequal tops both XOR obstructions have already
been ruled out. Thus in the complementary case the literal sum of
the two marks supplies the special test for the unique pair.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1600000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

theorem equal_single (hh : D.Distinct) (g : D.Regular) {i k : J}
    (slot : ∃ t e, D.mark i + D.mark k = D.value t e)
    (same : D.height (D.mark i) = D.height (D.mark k))
    (rep : D.Represented (D.mark k)) : ¬ D.Double i := by
  obtain ⟨t,e,ht⟩ := slot
  obtain ⟨m,a,u,v,am,first⟩ := rep
  rintro ⟨n,b,c,w,d,f,bn,cn,left,right⟩
  have eq1 := D.unique_top (D.repr_top u v am first) (D.height_top g (hh.nz k))
  have eq2 := D.unique_top (D.repr_top w d bn left) (D.height_top g (hh.nz i))
  have mn := D.inj (eq1.trans (eq2.trans same).symm)
  subst n
  by_cases h : u = w
  · rw [first,left,h,add_add_add_comm,double_zero,zero_add] at ht
    exact D.two_slots_neP hh b a t d v e ht
  rw [first,right,bool_neP h,add_add_add_comm,double_zero,zero_add] at ht
  exact D.two_slots_neP hh c a t f v e ht

theorem slot_nolower (hh : D.Distinct) (g : D.Regular) {i k : J}
    (slot : ∃ t e, D.mark i + D.mark k = D.value t e)
    (rep : D.Represented (D.mark k)) : D.NoLowerPair i k := by
  by_cases diff : D.height (D.mark i) ≠ D.height (D.mark k)
  · exact D.separated_forced hh g slot diff
  intro p
  exact (D.equal_single hh g slot (not_not.mp diff) rep
    ⟨_,_,_,_,_,_,p.lt,p.lt',p.left,p.right⟩).elim

theorem no_comp_iff {j : J} (q : D.SinglePair j) :
    D.NoComplement q.k q.i ↔ ¬D.Complementary q := by
  constructor
  · rintro ok ⟨m,a,u,v,am,rep,eq⟩
    exact eq.elim (ok am rep).1 (ok am rep).2
  intro ok m a u v am rep
  exact ⟨fun e => ok ⟨m,a,u,v,am,rep,Or.inl e⟩,fun e => ok ⟨m,a,u,v,am,rep,Or.inr e⟩⟩

theorem slot_special_eq (hh : D.Distinct) {i k : J}
    (slot : ∃ t e, D.mark i + D.mark k = D.value t e)
    (nc : ¬ D.NoComplement i k) (p : D.SinglePair i) :
    D.mark p.k + D.mark p.i = D.mark i + D.mark k := by
  obtain ⟨t,e,ht⟩ := slot
  by_contra bad
  apply nc
  intro m a u v am rep
  obtain ⟨h,_,l,_⟩ := D.one_unique hh p.single am p.earlier rep (p.pair.trans (add_comm _ _))
  constructor
  · intro f
    have eq : D.mark i + (D.mark m + D.mark a) = D.value m (!u) + D.value a (!v) := by
      rw [rep,add_add_add_comm,← D.partner m u,← D.partner a v,← add_assoc (D.value m u),
        double_zero,zero_add,← add_assoc (D.value a v),double_zero,zero_add]
    rw [f,ht] at eq
    exact D.two_slots_neP hh m a t (!u) (!v) e eq.symm
  rwa [h,l]

theorem noncomp_or_single (hh : D.Distinct) (g : D.Regular) {i k : J}
    (slot : ∃ t e, D.mark i + D.mark k = D.value t e)
    (rep : D.Represented (D.mark k)) (nc : ¬ D.NoComplement i k) : ¬D.Double i := by
  apply D.equal_single hh g slot _ rep
  exact of_not_not fun diff => nc (D.separated_pair hh g slot diff)

namespace SelectiveScan
variable {D} [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

def Supplement (i k : J) (b : Bool) : Prop :=
  ¬ D.NoComplement i k → ∀ ω, D.mark i + D.mark k ∈ (M.tests ω).opp i b

theorem slot_Z (hh : D.Distinct) (g : D.Regular) (S : M.Shapes) {i k : J}
    (ik : i ≠ k) (rep : D.Represented (D.mark i)) (rep' : D.Represented (D.mark k))
    (slot : ∃ t e, D.mark i + D.mark k = D.value t e) {b : Bool}
    (supp : M.Supplement i k b) : D.SharpBoundZ M.w M.tests i b (D.mark k) := by
  by_cases nc : D.NoComplement i k
  · exact M.sharp_rep_Z hh g S b ik rep nc (D.slot_nolower hh g slot rep')
  obtain ⟨p,sh⟩ := S.singles i b (D.noncomp_or_single hh g slot rep' nc) rep
  refine D.sharp_each_Z M.w M.tests M.nonnegative M.unit i b (D.mark k) fun ω => ?_
  exact D.special_Z hh g (M.descent ω) p b ik (sh ω)
    (by rw [D.slot_special_eq hh slot nc p]; exact supp nc ω)

end SelectiveScan
end Reservations.Selection.System
