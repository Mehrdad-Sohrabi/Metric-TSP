import Reservations.SiteExtraPlan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Physical volume, head eligibility and four-unit quotas for extra attachments
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 4900
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {Z : SiteRequests L} {H : Z.Selection} {A : ExtraAttachments L}

theorem SiteRequests.Selection.outgoing_one (H : Z.Selection) {i : Fin L.m}
    (hw : Z.witness i = 0) (U : Piece (n+1)) : H.outgoing i U ≤ 1 := by
  by_cases h : (H.fromEnd i U).Nonempty
  · obtain ⟨j,hj⟩ := h
    have only (k : Z.At i) (hk : k ∈ H.fromEnd i U) : k.val = some U := by
      exact (H.ordinary_unique i U hk).resolve_left fun he => by
        have hm := k.property
        rw [he] at hm
        exact (show 0 < Z.witness i from hm).ne hw.symm
    rw [outgoing,sum_eq_single_of_mem j hj (fun k hk hn => False.elim
      (hn (Subtype.ext ((only k hk).trans (only j hj).symm))))]
    exact (H.link_bound ⟨i,j⟩).1
  rw [outgoing,not_nonempty_iff_eq_empty.mp h,sum_empty]; exact zero_le_one

namespace ExtraAttachments.Valid
variable (hA : A.Valid H) (ha : H.CompatibleFar a) (rx : RationalData x)

theorem no_upper (A : ExtraAttachments L) {i : Fin L.m} (hi : lowOpen L i) (U : Piece (n+1)) :
    A.pair rx i U = A.mate i U := by
  rw [pair,pairPortion,ite_eq_right (fun h => lowOpen_off hi h.1.1),zero_add]

include hA in
theorem pair_le (i : Fin L.m) (U : Piece (n+1)) :
    0 ≤ A.pair rx i U ∧ A.pair rx i U ≤ min 1 ((L.site i).link (L.U i) (L.V i)) := by
  by_cases hi : lowOpen L i
  · rw [no_upper rx A hi]
    exact (hA.bounds i U).2.2.2
  rw [pair,(hA.off hi U).2.2,add_zero]
  refine ⟨(pairPortion_bounds L rx i U).1,le_min (pairPortion_bounds L rx i U).2 ?_⟩
  by_cases he : U = smallerEnd L i
  · rw [he]; exact pairPortion_link L rx i
  rw [pairPortion,ite_eq_right (fun h => he h.2)]
  exact (L.site i).link_nn hx _ _

theorem extra_outgoing (E : (hA.extended ha).Placed C) (j : A.Index) :
    A.out j.val.1 j.val.2 ≤ HeadSite.outgoingCredit C L (L.site j.val.1) j.val.2 := by
  let e : ↥(C.tree (L.site j.val.1)) := E.pick (.inr j)
  let B := C.adj (L.site j.val.1) e
  have he : s(B.U,B.V) = s(j.val.2,hA.dst j) := E.realized (.inr j)
  obtain ⟨hf,_,hl⟩ := hA.dst_spec j
  have hb := HeadSite.outgoing_le C L (L.site j.val.1) j.val.2 ({()} : Finset Unit)
    (fun _ => e) (fun _ => hA.dst j) (fun _ => A.out j.val.1 j.val.2)
    (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ => (Sym2.eq_iff.mp he).imp_right And.symm)
    (fun _ _ => (hA.bounds _ _).2.2.1) (fun _ _ => hl) (fun _ _ => hf)
  simpa only [sum_singleton] using hb

theorem additional (E : (hA.extended ha).Placed C) :
    H.LowAdditional C (A.far a) A.inc (A.en rx) (A.pair rx) := by
  intro i U hu
  let E₀ := hA.restrict ha E
  let E₁ := originalPlacement ha E₀
  obtain ⟨_,_,hout,hinn,hi,_,h3,_⟩ := H.eligible E₁ i hu
  obtain ⟨h0,h1,h2,_⟩ := hA.bounds i U
  have hf := far_nonnegative ha.1 i U
  have ho := h0.trans h1
  have hb := hA.pair_le rx i U
  refine ⟨h0,h1.trans (le_add_of_nonneg_left hf),add_nonneg hf ho,?_,hb.1,hb.2.trans
    (min_le_left ..),?_,?_⟩
  · rcases ho.eq_or_lt with h|h
    · rw [far,← h,add_zero]
      exact (far_additional ha E₀ i hu).2.1
    have hh := (hA.active _ _ (.inl h)).1
    rw [far,far_other ha.1 (lowOpen_off hh),zero_add,(hA.attach _ _ h).2.1,zero_add]
    exact hA.extra_outgoing ha E ⟨(i,U),h⟩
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
      rw [far,← h,add_zero,he,add_zero]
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
    rw [far,far_other ha.1 (lowOpen_off hl),hz]
    have h' := (Z.incoming_bounds i U).2.trans
      (max_le (H.outgoing_nn i U) (H.assigned_le i hu))
    linarith only [h',hz,h1,h2,bnd (L.U i),bnd (L.V i)]
end ExtraAttachments.Valid
end Reservations.Assembly
