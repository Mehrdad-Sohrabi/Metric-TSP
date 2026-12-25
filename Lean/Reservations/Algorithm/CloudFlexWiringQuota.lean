import CloudFlexWiringRights
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Outgoing volume and quotas for the destinations selected by the scan

The request magnitudes and pair amounts are fixed. Only the destinations
of the supplemental and far transfers vary. Their eligibility and
capacity inequalities suffice to recover the original four-unit quotas.
-/
noncomputable section
namespace Reservations.Paper.Attach.Destinations
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule
open Assembly.ExtraAttachments Assembly.ExtraAttachments.Valid Discount
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D}
  {Z : SiteRequests L} {H : Z.Selection} {A : ExtraAttachments L}
  {W : Destinations A a} {ha : H.CompatibleFar a} {hA : A.Valid H}

def primary (E : (W.plan ha hA).Placed C) : H.plan.Placed C where
  pick j := E.pick (.inl (.inl j))
  injective := fun i j h => Sum.inl.inj (Sum.inl.inj (E.injective
    (a₁ := .inl (.inl i)) (a₂ := .inl (.inl j)) h))
  realized j := E.realized (.inl (.inl j))

theorem far_out (E : (W.plan ha hA).Placed C) (i : FarIndex a) :
    a i.val ≤ HeadSite.outgoingCredit C L (L.site i.val) (smallerEnd L i.val) := by
  let e : ↥(C.tree (L.site i.val)) := E.pick (.inl (.inr i))
  let A := C.adj (L.site i.val) e
  have he : s(A.U,A.V) = s(smallerEnd L i.val,W.far i) := E.realized (.inl (.inr i))
  obtain ⟨_,hf,_,hb⟩ := W.far_ok i
  obtain ⟨h1,hl⟩ := le_min_iff.mp hb
  have hb := HeadSite.outgoing_le C L (L.site i.val) (smallerEnd L i.val) ({()} : Finset Unit)
    (fun _ => e) (fun _ => W.far i) (fun _ => a i.val)
    (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ => (Sym2.eq_iff.mp he).imp_right And.symm)
    (fun _ _ => h1) (fun _ _ => hl) (fun _ _ => hf)
  simpa only [sum_singleton] using hb

theorem far_allowance (E : (W.plan ha hA).Placed C) :
    H.Additional C (farPortion L a) := by
  intro i U hu
  obtain ⟨_,ho,hp,_,hi,_⟩ := H.eligible (primary E) i hu
  by_cases h : U = smallerEnd L i ∧ 0 < a i
  · obtain ⟨rfl',hpos⟩ := h
    subst U
    have h0 := (ha.2 i hpos).1
    have ht : a i ≤ 1 := (farTarget_spec ha ⟨i,hpos⟩).2.2.2.1
    rw [farPortion,ite_eq_left rfl,h0,zero_add]
    exact ⟨hpos.le,far_out E ⟨i,hpos⟩,by linarith only [ht,hi]⟩
  have h0 : farPortion L a i U = 0 := by
    rw [farPortion]
    split
    next he => exact le_antisymm (not_lt.mp (fun ht => h ⟨he,ht⟩)) (ha.1 i).1
    rfl
  rw [h0,add_zero]
  exact ⟨le_rfl,hp,by linarith only [ho,hi]⟩

theorem extra_out (E : (W.plan ha hA).Placed C) (j : A.Index) :
    A.out j.val.1 j.val.2 ≤ HeadSite.outgoingCredit C L (L.site j.val.1) j.val.2 := by
  let e : ↥(C.tree (L.site j.val.1)) := E.pick (.inr j)
  let B := C.adj (L.site j.val.1) e
  have he : s(B.U,B.V) = s(j.val.2,W.extra j) := E.realized (.inr j)
  obtain ⟨hf,_,hc⟩ := W.extra_ok j
  have hl := hc.trans (min_le_right _ _)
  have hb := HeadSite.outgoing_le C L (L.site j.val.1) j.val.2 ({()} : Finset Unit)
    (fun _ => e) (fun _ => W.extra j) (fun _ => A.out j.val.1 j.val.2)
    (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ => (Sym2.eq_iff.mp he).imp_right And.symm)
    (fun _ _ => (hA.bounds _ _).2.2.1) (fun _ _ => hl) (fun _ _ => hf)
  simpa only [sum_singleton] using hb

theorem allowance (rx : RationalData x) (E : (W.plan ha hA).Placed C) :
    H.LowAdditional C (A.far a) A.inc (A.en rx) (A.pair rx) := by
  intro i U hu
  let E₁ := primary E
  obtain ⟨_,_,hout,hinn,hi,_,h3,_⟩ := H.eligible E₁ i hu
  obtain ⟨h0,h1,h2,_⟩ := hA.bounds i U
  have hf := far_nonnegative ha.1 i U
  have ho := h0.trans h1
  have hb := hA.pair_le rx i U
  refine ⟨h0,h1.trans (le_add_of_nonneg_left hf),add_nonneg hf ho,?_,hb.1,hb.2.trans
    (min_le_left ..),?_,?_⟩
  · rcases ho.eq_or_lt with h|h
    · rw [Assembly.ExtraAttachments.far,← h,add_zero]
      exact (far_allowance E i hu).2.1
    have hh := (hA.active _ _ (.inl h)).1
    rw [Assembly.ExtraAttachments.far,far_other ha.1 (lowOpen_off hh),zero_add,(hA.attach _ _ h).2.1,zero_add]
    exact extra_out E ⟨(i,U),h⟩
  · by_cases h : 0 < A.inc i U ∨ 0 < A.mate i U
    · have ht : lowOpen L i := h.elim (fun h => (hA.active _ _ (.inl (h.trans_le h1))).1)
        (fun h => (hA.active _ _ (.inr h)).1)
      rw [no_upper rx A ht]
      exact .inr (hA.incoming i U h)
    push Not at h
    rw [le_antisymm h.1 h0,add_zero,pair,le_antisymm h.2 (hA.bounds _ _).2.2.2.1,add_zero]
    exact pair_range rx H E₁ i hu
  · have bnd (V : Piece (n+1)) := (hA.pair_le rx i V).2.trans (min_le_left ..)
    rcases ho.eq_or_lt with h|h
    · have he : A.inc i U = 0 := le_antisymm (h1.trans_eq h.symm) h0
      rw [Assembly.ExtraAttachments.far,← h,add_zero,he,add_zero]
      by_cases hm : A.retained i
      · have hl : lowOpen L i := hm.elim (fun h => (hA.active _ _ (.inr h)).1)
          (fun h => (hA.active _ _ (.inr h)).1)
        rw [far_other ha.1 (lowOpen_off hl)]
        linarith only [H.outgoing_one (hA.compatible i hm).1 U,hi,bnd (L.U i),bnd (L.V i)]
      have m (V : Piece (n+1)) (hv : V ∈ (L.step i).ends) : A.mate i V = 0 := by
        refine le_antisymm (not_lt.mp fun h => hm ?_) (hA.bounds _ _).2.2.2.1
        rcases mem_insert.mp hv with h'|h'
        · rw [h'] at h; exact .inl h
        rw [mem_singleton.mp h'] at h; exact .inr h
      rw [pair,pair,m (L.U i) (mem_insert_self ..),m (L.V i) (mem_insert_of_mem (mem_singleton_self _)),
        add_zero,add_zero,pairPortion_split]
      have hp := (pairPortion_bounds L rx i (smallerEnd L i)).2
      by_cases hv : U = smallerEnd L i ∧ 0 < a i
      · rw [hv.1,farPortion,ite_eq_left rfl,(ha.2 i hv.2).1]
        rw [hv.1] at hi
        linarith only [hi,hp,(farTarget_spec ha ⟨i,hv.2⟩).2.2.2.1]
      have hz : farPortion L a i U = 0 := by
        rw [farPortion]
        split
        next h => exact le_antisymm (not_lt.mp (fun h' => hv ⟨h,h'⟩)) (ha.1 i).1
        exact rfl
      rw [hz]; linarith only [h3,hp]
    have hl := (hA.active _ _ (.inl h)).1
    have hz := (hA.attach _ _ h).2.1
    rw [Assembly.ExtraAttachments.far,far_other ha.1 (lowOpen_off hl),hz]
    have h' := (Z.incoming_bounds i U).2.trans
      (max_le (H.outgoing_nn i U) (H.assigned_le i hu))
    linarith only [h',hz,h1,h2,bnd (L.U i),bnd (L.V i)]

end Reservations.Paper.Attach.Destinations
#print axioms Reservations.Paper.Attach.Destinations.allowance
