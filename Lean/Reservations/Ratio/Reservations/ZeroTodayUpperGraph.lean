import Reservations.ZeroTodayResidual
import Reservations.IsoTodayCircuit

/-!
# §13. The configuration at the higher residual pivot

On projecting away the top slot p the mark j becomes r. The mark M
is r+t. With a double r=u+c=u′+f the four rows u,u′,r,r+t begin
a forbidden seven-point configuration whenever t can be reduced
to c+f by contracting lower rows.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M u c f : J} {p a b d e : Bool}

theorem other_label (hh : D.Distinct) (B C : Arm D j M p) (diff : B.t ≠ C.t) :
    C.a = !B.a :=
  bool_neP (fun h => diff (congrArg RowPair.t (C.unique hh B h)).symm)

theorem double_mark (hh : D.Distinct) (B C : Arm D j M p) (diff : B.t ≠ C.t) :
    D.mark B.u = D.value B.t B.b + D.value C.t C.b := by
  have t := C.eq
  rw [C.same_top B,other_label hh B C diff] at t
  exact star_mark B.eq t

theorem rem_present (top : D.Top (D.ht M) (D.mark j))
    (B : Arm D j M p) :
    D.IsoPresentAt (fun _ => p) (D.ht B.u) (remRow D j M p) := by
  let d : J → Bool := fun _ => p
  have lt := arm_lt top B
  have high := lt.trans (D.lower_top top (D.mark_lower j))
  refine ⟨D.slot j (!p),?_⟩
  change D.iso_project d (D.ht B.u) (D.value j (!(d j))) = _
  rw [D.iso_project_mark d high]
  have t : D.iso_project d (D.ht B.u) (remRow D j M p) = remRow D j M p :=
    D.iso_project_fix d (arm_top B).1
  change D.iso_project d (D.ht B.u) (D.mark j + D.value M (d M)) = remRow D j M p at t
  rw [map_add,D.iso_project_kill d lt,add_zero] at t
  exact t

theorem upper_present (top : D.Top (D.ht M) (D.mark j)) (B : Arm D j M p)
    (low : D.Below (D.ht B.u) (remRow D j M (!p))) :
    D.IsoPresentAt (fun _ => p) (D.ht B.u) (D.mark M) := by
  apply D.iso_mark_present _ (arm_lt top B)
  rw [←rem_sum D j M p]
  exact D.below_add (arm_top B).1 (fun _ h => low _ ((Nat.le_succ _).trans h))

theorem ordered_lower (reg : D.Regular) (hh : D.Distinct)
    (low : D.height (remRow D j M (!p)) < D.height (remRow D j M p))
    (B : Arm D j M p) (W : Arm D j M (!p)) : D.ht W.u < D.ht B.u := by
  rw [arm_height reg hh W,arm_height reg hh B];exact low

theorem lower_below (reg : D.Regular) (hh : D.Distinct)
    (low : D.height (remRow D j M (!p)) < D.height (remRow D j M p))
    (B : Arm D j M p) : D.Below (D.ht B.u) (remRow D j M (!p)) := by
  rw [arm_height reg hh B]
  exact fun _ h => (rem_ge reg hh _ _ _).1 _ (low.trans_le h)

theorem pin_three [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) {n : ℕ} {a b c d u v P : A} {del : J → Bool}
    (ha : D.IsoLowSlot n a) (hb : D.IsoLowSlot n b) (hc : D.IsoLowSlot n c)
    (hd : D.IsoLowSlot n d) (hu : D.IsoLowSlot n u) (hv : D.IsoLowSlot n v)
    (ad : a ≠ d) (au : a ≠ u) (av : a ≠ v)
    (bd : b ≠ d) (bu : b ≠ u) (bv : b ≠ v)
    (cd : c ≠ d) (cu : c ≠ u) (cv : c ≠ v)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (dep : a + b + c = d + u + v) (hi : D.test n P = 1)
    (pr : D.IsoPresentAt del n P) (pa : D.IsoPresentAt del n (a+P))
    (pb : D.IsoPresentAt del n (a+P+(c+v))) (pab : D.IsoPresentAt del n (a+b+P)) :
    False := by
  let T : Finset A := {d,u,v}
  let U := Submodule.span F (T : Set A)
  have occ (z) (hz : z ∈ T) : z ≠ 0 ∧ D.IsoPresentAt del n z ∧ D.test n z = 0 := by
    have low : D.IsoLowSlot n z := by
      simp only [T,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact hd
      · exact hu
      exact hv
    exact ⟨low.nz,low.present del,low.off⟩
  have safe : a ∉ U ∧ b ∉ U ∧ a+b ∉ U := by
    simp only [U,T,Finset.coe_insert,Finset.coe_singleton]
    exact Isolated.avoids_three hh ha hb hc hd hu hv ad au av bd bu bv cd cu cv ab ac bc dep
  have wd : d ∈ U := Submodule.subset_span (by simp [T])
  have wu : u ∈ U := Submodule.subset_span (by simp [T])
  have wv : v ∈ U := Submodule.subset_span (by simp [T])
  have zero : U.mkQ (d+u+v) = 0 :=
    (Submodule.Quotient.mk_eq_zero U).mpr (U.add_mem (U.add_mem wd wu) wv)
  rw [←dep,map_add] at zero
  have trans : U.mkQ c = U.mkQ (a+b) := add_left_cancel (zero.trans (double_zero _).symm)
  apply D.iso_no_seven hg hi ha.off hb.off T occ safe.1 safe.2.1 safe.2.2
  · exact D.iso_actual_mod (ha.present del)
  · exact D.iso_actual_mod (hb.present del)
  · exact D.iso_actual_mod pr
  · exact ⟨c,hc.present del,trans⟩
  · exact D.iso_actual_mod pa
  · refine ⟨_,pb,?_⟩
    change U.mkQ (a+P+(c+v)) = U.mkQ (b+P)
    have zv : U.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero U).mpr wv
    rw [map_add,map_add U.mkQ c v,trans,zv,add_zero,
      ←map_add]
    congr 1
    rw [add_comm a P,add_assoc,←add_assoc a a,double_zero,zero_add,add_comm]
  exact D.iso_actual_mod pab

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.pin_three
