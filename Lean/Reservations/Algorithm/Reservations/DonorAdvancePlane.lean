import Reservations.IsoTodayProjection
import Reservations.LayoutPlan
import Reservations.RowProperties

/-! # §13. A common upper singleton excludes two double rows

Write the lower slots as a and c and the upper singleton as s with mark h.
The second representations supply c+h and a+h. Project through s, deleting
the upper slot of the first owner, then quotient by c+h. The surviving
rows display the seven nonzero sums of a, c and s. The same obstruction
applies when h is the mark of a plus the partner of c. In that case
contract the partner of c as well.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
open Finset Parity Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2500000

variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j k i : J} {b : Bool} {p : D.SinglePair j} {q : D.SinglePair k}

private theorem undo {a b c : A} (e : a = b + c) : a + c = b := by
  rw [e,add_assoc,double_zero,add_zero]

private theorem earlier {j : J} (b : Bool) {n : ℕ} (h : D.ht j < n) :
    D.Below n (D.value j b) := fun l hl => (D.top _ _).1 l (h.trans_le hl)

theorem no_upper_plane [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (hh : D.Distinct) (same : p.k = q.k) (slot : D.mark j = D.mark k + D.value i b)
    (left : D.mark p.k + D.value p.i p.b = D.value q.i q.b + D.value i b)
    (apart : p.i ≠ q.i) (la : D.ht p.i < D.ht i) (lc : D.ht q.i < D.ht i)
    (ht : D.IsoLowSlot (D.ht i) (D.value q.i q.b + D.mark i))
    (other : D.IsoLowSlot (D.ht i) (D.value p.i p.b + D.mark i) ∨
      D.mark i = D.mark p.i + D.value q.i (!q.b)) : False := by
  let a := D.value p.i p.b
  let c := D.value q.i q.b
  let s := D.value i b
  let d := fun _ : J => p.c
  let t := c + D.mark i
  have ha : D.IsoLowSlot (D.ht i) a := ⟨_,_,la,rfl⟩
  have hc : D.IsoLowSlot (D.ht i) c := ⟨_,_,lc,rfl⟩
  change D.IsoLowSlot (D.ht i) t at ht
  have top : D.mark p.k = a + c + s := by
    have g := undo (show c + s = D.mark p.k + a from left.symm)
    rw [←g]
    ac_rfl
  have up : D.Top (D.ht i) (D.mark p.k) := by
    rw [top,add_comm]
    exact D.iso_top_add_belowP (D.top i b)
      (D.below_add (earlier _ la) (earlier _ lc))
  have hi := D.lower_top up (D.mark_lower _)
  have peer : D.IsoPresentAt d (D.ht i) (a + s) := by
    have lt : D.ht i < D.ht k := hi.trans ((congrArg D.ht same).trans_lt q.below)
    refine ⟨D.slot k (!(d k)),(D.iso_project_mark d lt).trans ?_⟩
    have kill : D.iso_project d (D.ht i) (D.value p.k p.c) = 0 := D.iso_project_kill d hi
    rw [←undo slot,p.pair,map_add,map_add,kill,add_zero,
      D.iso_project_fix d (earlier p.b (show D.ht p.i < D.ht i + 1 by omega)),
      D.iso_project_fix d (D.top i b).1]
  have at' : a ≠ t := by
    intro h
    have eq : a + c = D.mark i := by rw [h,show t = c + D.mark i from rfl,
      add_right_comm,double_zero,zero_add]
    rw [eq] at top
    change D.mark p.k = D.mark i + D.value i b at top
    rw [add_comm,D.mark_partner] at top
    exact hh.sep _ _ _ top
  have ct : c ≠ t := fun h => hh.nz i (add_left_cancel (h.symm.trans (add_zero c).symm))
  have ac : a + c ≠ 0 := fun h =>
    apart (D.slot_unique hh (add_right_cancel (h.trans (double_zero c).symm))).1
  have contracted : ∃ u, D.IsoLowSlot (D.ht i) u ∧ a ≠ u ∧ c ≠ u ∧ a+c ≠ t+u ∧
      (D.IsoLowSlot (D.ht i) (a+c+t) ∨ D.IsoLowSlot (D.ht i) (a+c+(t+u))) := by
    rcases other with tw'|rel
    · refine ⟨t,ht,at',ct,by rw [double_zero];exact ac,.inl ?_⟩
      rw [show t = c + D.mark i from rfl,add_assoc,←add_assoc c,double_zero,zero_add]
      exact tw'
    let u := D.value q.i (!q.b)
    have g : t+u = c+D.mark p.i := by
      rw [show t = c + D.mark i from rfl,rel,add_assoc,add_assoc,double_zero,add_zero]
    refine ⟨u,⟨_,_,lc,rfl⟩,fun z => apart (D.slot_unique hh z).1,?_,?_,.inr ?_⟩
    · intro z
      have bad := (D.slot_unique hh z).2
      revert bad
      cases q.b <;> decide
    · rw [g,add_comm a]
      exact fun z => hh.sep _ _ _ (add_left_cancel z).symm
    rw [g,add_assoc,←add_assoc c,double_zero,zero_add]
    change D.IsoLowSlot (D.ht i) (D.value p.i p.b + D.mark p.i)
    rw [D.mark_partner]
    exact ⟨_,_,la,rfl⟩
  obtain ⟨u,hu,au,cu,acu,form⟩ := contracted
  let T : Finset A := {t,u}
  have occ : ∀ z ∈ T, z ≠ 0 ∧ D.IsoPresentAt d (D.ht i) z ∧ D.test (D.ht i) z = 0 := by
    intro z hz
    rcases (show z = t ∨ z = u by simpa [T] using hz) with rfl|rfl
    · exact ⟨ht.nz,ht.present d,ht.off⟩
    exact ⟨hu.nz,hu.present d,hu.off⟩
  have avoid {z : A} (nz : z ≠ 0) (ne : z ≠ t) (nu : z ≠ u) (ns : z ≠ t+u) :
      z ∉ Submodule.span F (T : Set A) := by
    simp only [T,Finset.coe_insert,Finset.coe_singleton]
    exact iso_skip_pair nz ne nu ns
  have mem : t ∈ Submodule.span F (T : Set A) := Submodule.subset_span (by simp [T])
  have mem' : u ∈ Submodule.span F (T : Set A) := Submodule.subset_span (by simp [T])
  apply D.iso_no_seven hg (D.top i b).2 ha.off hc.off T occ
    (avoid ha.nz at' au (ha.no_sum hh ht hu)) (avoid hc.nz ct cu (hc.no_sum hh ht hu))
    (avoid ac (ht.no_sum hh ha hc).symm (hu.no_sum hh ha hc).symm acu)
    (D.iso_actual_mod (ha.present d)) (D.iso_actual_mod (hc.present d))
    (D.iso_actual_mod (D.iso_slot_present d le_rfl _))
  · rcases form with h|h
    · exact D.iso_plus_mod (h.present d) mem
    exact D.iso_plus_mod (h.present d) (Submodule.add_mem _ mem mem')
  · exact D.iso_actual_mod peer
  · refine D.iso_plus_mod ?_ mem
    rw [show t = c + D.mark i from rfl,add_comm c (D.value i b),add_assoc,←add_assoc c,
      double_zero,zero_add,D.mark_partner]
    exact D.iso_slot_present d le_rfl _
  · rw [←top]
    exact D.iso_actual_mod (D.iso_mark_present d hi up.1)

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble.no_upper_plane
