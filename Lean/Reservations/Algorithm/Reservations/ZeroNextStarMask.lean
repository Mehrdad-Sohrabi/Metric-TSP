import Reservations.ZeroTodayStarPrice

/-!
# A shared test on the two sides of an H* vertex

When the lower side is double, its other companion g differs from f.
Take a mask detecting the f mark while killing the c and g marks.
Adjusting at pivot c kills the upper mark without changing those three
tests. This gives an overlap on five homogeneous equations.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}

theorem compatible_shared (reg : D.Regular) {B : Arm D j M p} {X : Arm D j M (!p)}
    (h : compatible B X) (same : X.u = B.t) : 1/64 ≤ sharedProb B X := by
  obtain ⟨v,hj,⟨m,bu,bt,active⟩,⟨_,_,ct,_⟩⟩ := h
  let ix : Fin 5 → J := ![j,M,B.u,B.t,X.t]
  have van : ∀ i ∈ (univ : Finset (Fin 5)), v (D.mark (ix i)) = 0 := by
    intro i _
    fin_cases i <;> first | exact hj | exact m | exact bu | exact bt | exact ct
  have eq (x : Mask A) :
      miss (D.mark j) x * ind (ticketMask B x ∧ ticketMask X x) =
      (∏ i, miss (D.mark (ix i)) x) * ind (x (remRow D j M p) ≠ 0) := by
    by_cases z : x (D.mark M) = 0
    · have e : x (remRow D j M (!p)) = x (remRow D j M p) := by
        rw [←rem_flip,map_add,z,add_zero]
      simp only [ticketMask,e,same,Fin.prod_univ_succ,ix,Matrix.cons_val_zero,Matrix.cons_val_succ,
        Fin.prod_univ_zero,mul_one,miss,←ind_and]
      exact ind_iff (by tauto)
    simp [ticketMask,z,Fin.prod_univ_succ,ix,miss,ind]
  unfold sharedProb maskProb
  rw [funext eq]
  apply le_trans _ (mask_lower reg univ (fun i => D.mark (ix i))
    (fun _ _ => D.mark_below _) v van (D.below_add (D.mark_below j) (D.value_below M p)) active)
  norm_num

namespace Star
variable (S : Star D j M p) (hh : D.Distinct)
include S hh
theorem auxiliary (X : Arm D j M (!p)) (wx : S.W.t ≠ X.t) :
    D.mark S.C.t ∉ Submodule.span F ({D.mark S.B.t,D.mark X.t} : Set A) := by
  intro mem
  rcases binary_pair mem with eq|eq|eq|eq
  · exact hh.nz _ eq
  · exact S.ne (hh.inj eq.symm)
  · exact wx (hh.inj eq)
  have pair : D.mark S.B.t = D.value S.C.t (!S.C.b) + D.value X.t X.b :=
    double_mark hh S.W X wx
  rw [pair,add_assoc,D.mark_partner] at eq
  rcases sum_top wx eq with top|top
  · exact (lt_irrefl _) (D.lower_top top (D.mark_lower S.C.t))
  have eq' := cancel_left eq
  rw [add_comm,D.mark_partner] at eq'
  exact wx (D.slot_unique hh eq').1

theorem companion_mask (X : Arm D j M (!p)) (wx : S.W.t ≠ X.t) :
    possibleAcross S.B X := by
  obtain ⟨v,hit,off⟩ := Submodule.exists_le_ker_of_notMem (S.auxiliary hh X wx)
  have c : v (D.mark S.B.t) = 0 :=
    LinearMap.mem_ker.mp (off (Submodule.subset_span (by simp)))
  have g : v (D.mark X.t) = 0 :=
    LinearMap.mem_ker.mp (off (Submodule.subset_span (by simp)))
  have gt : D.ht X.t < D.ht S.B.t := X.lt.trans_eq (congrArg D.ht (S.lower_index X))
  have ht : D.Top (D.ht S.B.t) (D.mark S.B.u) := D.repr_top _ _ S.lt (S.mark hh)
  let x := v + v (D.mark S.B.u) • D.test (D.ht S.B.t)
  have keep {k : J} (h : D.ht k ≤ D.ht S.B.t) : x (D.mark k) = v (D.mark k) := by
    simp [x,LinearMap.add_apply,LinearMap.smul_apply,D.mark_lower _ _ h]
  have u : x (D.mark S.B.u) = 0 := by
    simp only [x,LinearMap.add_apply,LinearMap.smul_apply,ht.2,smul_eq_mul,mul_one,double_zero]
  refine ⟨x,?_,u,(keep le_rfl).trans c,by rw [S.lower_index];exact (keep le_rfl).trans c,
    (keep gt.le).trans g⟩
  rw [S.opposite hh,map_add,map_add,u,keep le_rfl,c,keep S.lt.le,zero_add,zero_add]
  exact hit

end Star
end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.Star.companion_mask
