import Reservations.IsoTodayProjection

/-!
# §13. The additional incidence at E

Suppose the complementary pair has an extra representation u′ + f
on the first side. The singleton f cannot reach a represented neighbor.
Contract both c slots. Then f, u, p are independent, and the other
four sums are represented by u′, v, and the two endpoint marks.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype I] {l : I → V × V}
    {j k M u c i : J} {p a b d : Bool}

theorem E_no_extra (hg : Represents l D.raw univ) (hh : D.Distinct)
    (jt : D.Top (D.ht M) (D.mark j)) (kt : D.Top (D.ht M) (D.mark k))
    (lc : D.ht c < D.ht u) (li : D.ht i < D.ht u) (ic : i ≠ c)
    (side : D.mark j + D.value M p = D.value u a + D.value c b)
    (opp : D.mark j + D.value M (!p) = D.value u (!a) + D.value c (!b))
    (other : D.mark j + D.value M p = D.value u (!a) + D.value i d)
    (edge : D.mark k = D.mark j + D.value i d) : False := by
  let del : J → Bool := fun _ => false
  let C := D.value c b
  let C' := D.value c (!b)
  let U := D.value u a
  let U' := D.value u (!a)
  let P := D.value M p
  let F' := D.value i d
  let T : Finset A := {C,C'}
  let W := Submodule.span F (T : Set A)
  have um := D.lower_top (D.repr_top _ _ lc side) (D.translate M jt p)
  have hc : D.IsoLowSlot (D.ht M) C := ⟨_,_,lc.trans um,rfl⟩
  have hc' : D.IsoLowSlot (D.ht M) C' := ⟨_,_,lc.trans um,rfl⟩
  have hu : D.IsoLowSlot (D.ht M) U := ⟨_,_,um,rfl⟩
  have hu' : D.IsoLowSlot (D.ht M) U' := ⟨_,_,um,rfl⟩
  have hf : D.IsoLowSlot (D.ht M) F' := ⟨_,_,li.trans um,rfl⟩
  have occ (z) (hz : z ∈ T) : z ≠ 0 ∧ D.IsoPresentAt del (D.ht M) z ∧ D.test (D.ht M) z = 0 := by
    have h : D.IsoLowSlot (D.ht M) z := by
      simp only [T,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact hc
      exact hc'
    exact ⟨h.nz,h.present del,h.off⟩
  have skip {y : J} {e : Bool} (slot : D.IsoLowSlot (D.ht M) (D.value y e))
      (ne : y ≠ c) : D.value y e ∉ W := by
    simp only [W,T,Finset.coe_insert,Finset.coe_singleton]
    exact iso_skip_pair slot.nz (fun t => ne (D.slot_unique hh t).1)
      (fun t => ne (D.slot_unique hh t).1) (slot.no_sum hh hc hc')
  have uc : u ≠ c := fun eq => lc.ne (congrArg D.ht eq.symm)
  have wt : C ∈ W := Submodule.subset_span (by simp [T])
  have wt' : C' ∈ W := Submodule.subset_span (by simp [T])
  have eq : U' = F' + U + C := by
    have e : U + C = U' + F' := side.symm.trans other
    rw [add_assoc,e,add_left_comm,double_zero,add_zero]
  have nu' : U' ∉ W := skip hu' uc
  rw [eq] at nu'
  have nf : F' + U ∉ W := fun h => nu' (W.add_mem h wt)
  have mark : D.mark j = U + P + C := by
    rw [add_right_comm,show U + C = D.mark j + P from side.symm,add_assoc,double_zero,add_zero]
  have slot : D.value M (!p) = F' + P + C' := by
    have rel := congrArg₂ (· + ·) opp other
    rw [add_add_add_comm,double_zero,zero_add,add_add_add_comm (D.value u _),double_zero,zero_add] at rel
    have e : D.value M (!p) + P = C' + F' := rel
    rw [add_right_comm,add_comm F' C',←e,add_assoc,double_zero,add_zero]
  have next : D.mark k = F' + U + P + C := by rw [edge,mark]; unfold F'; ac_rfl
  apply D.iso_no_seven hg (D.top M p).2 hf.off hu.off T occ (skip hf ic) (skip hu uc) nf
  · exact D.iso_actual_mod (hf.present del)
  · exact D.iso_actual_mod (hu.present del)
  · exact D.iso_actual_mod (D.iso_slot_present del le_rfl p)
  · exact D.iso_plus_mod (eq ▸ hu'.present del) wt
  · exact D.iso_plus_mod (slot ▸ D.iso_slot_present del le_rfl (!p)) wt'
  · exact D.iso_plus_mod (mark ▸ D.iso_mark_present del (D.lower_top jt (D.mark_lower j)) jt.1) wt
  exact D.iso_plus_mod (next ▸ D.iso_mark_present del (D.lower_top kt (D.mark_lower k)) kt.1) wt

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.E_no_extra
