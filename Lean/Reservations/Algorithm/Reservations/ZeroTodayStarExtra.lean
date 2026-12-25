import Reservations.ZeroTodayStarArms

/-!
# §13. The additional lower slot at H*

For t=c′+f′=c+g the singleton g would give a Fano plane after
contracting u and f′. The four upper rows are p,v,j and j+g.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData.Star
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i M : J} {p b : Bool} (S : Star D j M p)
    [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct) (hg : Represents l D.raw univ)

include hg hh in
theorem extra (jt : D.Top (D.ht M) (D.mark j)) (kt : D.Top (D.ht M) (D.mark k))
    (tail : remRow D j M (!p) = D.value S.B.t S.B.b + D.value i b)
    (li : D.ht i < D.ht M) (edge : D.mark k = D.mark j + D.value i b) : False := by
  let c := D.value S.B.t S.B.b
  let c' := D.value S.B.t (!S.B.b)
  let u := D.value S.B.u S.B.a
  let f := D.value S.C.t (!S.C.b)
  let g := D.value i b
  let P := D.value M p
  let T : Finset A := {u,f}
  let U := Submodule.span F (T : Set A)
  let del : J → Bool := fun _ => false
  have up := arm_lt jt S.B
  have hc : D.IsoLowSlot (D.ht M) c := ⟨_,_,S.B.lt.trans up,rfl⟩
  have hc' : D.IsoLowSlot (D.ht M) c' := ⟨_,_,S.B.lt.trans up,rfl⟩
  have hu : D.IsoLowSlot (D.ht M) u := ⟨_,_,up,rfl⟩
  have hf : D.IsoLowSlot (D.ht M) f := ⟨_,_,S.lowC.trans up,rfl⟩
  have hg' : D.IsoLowSlot (D.ht M) g := ⟨_,_,li,rfl⟩
  have occ (x) (h : x ∈ T) : x ≠ 0 ∧ D.IsoPresentAt del (D.ht M) x ∧ D.test (D.ht M) x = 0 := by
    have slot : D.IsoLowSlot (D.ht M) x := by
      simp only [T,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact hu
      exact hf
    exact ⟨slot.nz,slot.present del,slot.off⟩
  have off (b : Bool) (slot : D.IsoLowSlot (D.ht M) (D.value S.B.t b)) :
      D.value S.B.t b ∉ U := by
    simp only [U,T,Finset.coe_insert,Finset.coe_singleton]
    exact iso_skip_pair slot.nz (fun e => ht_ne S.B.lt (D.slot_unique hh e).1)
      (fun e => S.ne (D.slot_unique hh e).1) (slot.no_sum hh hu hf)
  have sum : c+c' ∉ U := by
    simp only [U,T,Finset.coe_insert,Finset.coe_singleton]
    have eq : c+c' = D.mark S.B.t := D.partner .. 
    rw [eq]
    refine iso_skip_pair (hh.nz _) (hh.sep _ _ _) (hh.sep _ _ _) ?_
    intro e
    have top := D.repr_top _ _ S.lowC e
    exact (D.lower_top top (D.mark_lower _)).asymm S.B.lt
  have wu : u ∈ U := Submodule.subset_span (by simp [T])
  have wf : f ∈ U := Submodule.subset_span (by simp [T])
  have eq : g = c+c'+f := by
    have e : c+g = c'+f := tail.symm.trans S.tail
    rw [add_assoc,←e,←add_assoc,double_zero,zero_add]
  have own : D.mark j = c + P + u := by
    have e : D.mark j + P = u+c := S.B.eq
    rw [add_right_comm,add_comm c u,←e,add_assoc,double_zero,add_zero]
  have kn : D.mark k = c' + P + (u+f) := by
    change D.mark k = D.mark j + g at edge
    rw [edge,own,eq]
    have e : c+P+u+(c+c'+f) = c+c+(c'+P+(u+f)) := by ac_rfl
    rw [e,double_zero,zero_add]
  have opp : D.value M (!p) = c+c'+P+(u+f) := by
    have e : D.mark j + D.value M (!p) = c'+f := S.tail
    rw [←cancel_left e.symm,own]; ac_rfl
  apply D.iso_no_seven hg (D.top M p).2 hc.off hc'.off T occ (off _ hc) (off _ hc') sum
  · exact D.iso_actual_mod (hc.present del)
  · exact D.iso_actual_mod (hc'.present del)
  · exact D.iso_actual_mod (D.iso_slot_present del le_rfl _)
  · exact D.iso_plus_mod (eq ▸ hg'.present del) wf
  · exact D.iso_plus_mod (own ▸ D.iso_mark_present del (D.lower_top jt (D.mark_lower j)) jt.1) wu
  · exact D.iso_plus_mod (kn ▸ D.iso_mark_present del (D.lower_top kt (D.mark_lower k)) kt.1)
      (U.add_mem wu wf)
  exact D.iso_plus_mod (opp ▸ D.iso_slot_present del le_rfl (!p)) (U.add_mem wu wf)

include S reg hh hg
theorem singleton (h : Higher D j M p) (edge : siteEdge D k j (i,b))
    {y : J} {a q : Bool} (ne : y ≠ i)
    (side : remRow D j M q = D.value y a + D.value i b) :
    i = S.B.u ∨ i = S.B.t ∨ i = S.C.t := by
  obtain ⟨L,ord⟩ := pair_order ne side
  by_cases same : q = p
  · subst q
    by_cases e : L.a = S.B.a
    · rw [L.unique hh S.B e] at ord
      exact ord.elim (fun z => .inr (.inl z.2.1.symm)) (fun z => .inl z.1.symm)
    rw [L.unique hh S.C ((bool_neP e).trans (other_label hh S.B S.C S.ne).symm)] at ord
    exact ord.elim (fun z => .inr (.inr z.2.1.symm)) (fun z => .inl (z.1.symm.trans S.upper_index))
  obtain rfl := bool_neP same
  rcases ord with x|x
  swap
  · exact .inr (.inl (x.1.symm.trans (S.lower_index L)))
  by_cases e : L.a = S.W.a
  · rw [L.unique hh S.W e] at x
    exact .inr (.inr x.2.1.symm)
  have bit : L.a = S.B.b := by simpa only [W,Bool.not_not] using bool_neP e
  have tail := L.eq
  rw [S.lower_index,bit,x.2.1,x.2.2.2] at tail
  have lev : D.ht M = level D k := (D.unique_top h.top (D.height_top reg (hh.nz j))).trans edge.1
  have kt : D.Top (D.ht M) (D.mark k) := by rw [lev];exact D.height_top reg (hh.nz _)
  exact (S.extra hh hg h.top kt tail ((shared_below reg hh edge.2 edge.1).trans_eq lev.symm) edge.2).elim

end Reservations.Selection.System.Transfer.ZeroData.Star
#print axioms Reservations.Selection.System.Transfer.ZeroData.Star.singleton
