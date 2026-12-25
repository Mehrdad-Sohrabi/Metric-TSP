import Reservations.SiteNeedyChoice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The low directions satisfy the extra-attachment hypotheses
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 420000
set_option maxRecDepth 1400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

theorem outgoing_end {Z : SiteRequests L} (H : Z.Selection)
    (ho : 0 < H.outgoing i U) : U ∈ (L.step i).ends := by
  by_contra h
  have he : H.fromEnd i U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    apply h
    rw [← (mem_filter.mp hj).2]
    exact (H.valid ⟨i,j⟩).2.1
  rw [outgoing,he,sum_empty] at ho
  exact lt_irrefl _ ho

theorem supplement_bound (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m)
    (U : Piece (n+1)) : 0 ≤ (supplement L rx).mate i U ∧
    (supplement L rx).mate i U ≤ min 1 ((L.site i).link (L.U i) (L.V i)) := by
  simp only [supplement]
  split
  · exact mateMass_bounds L i
  exact ⟨le_rfl,le_min zero_le_one ((L.site i).link_nn hx _ _)⟩

theorem supplement_active (h : 0 < (supplement L rx).out i U ∨ 0 < (supplement L rx).mate i U) :
    lowOpen L i ∧ U ∈ (L.step i).ends := by
  rcases h with h|h
  · have h₁ := (freeOutput_contact L i h).1
    exact ⟨h₁.1,h₁.2.2.1.1⟩
  exact ⟨(sparse L i h).1,(sparse L i h).2.2⟩

theorem supplement_range (H : (𝒵).Selection) (hq : LowDirections L rx q)
    (h : 0 < (supplement L rx).inc i U ∨ 0 < (supplement L rx).mate i U) :
    HeadSite.ordinaryRange (Grid.excess x U)
      ((𝒵).incoming i U + (supplement L rx).inc i U + (supplement L rx).mate i U) := by
  obtain ⟨hi,hu⟩ := supplement_active (rx := rx) (i := i) (U := U) h
  have h₁ := (supplement_bound L rx i U).2.trans (min_le_left ..)
  have he : Grid.excess x U = cutSum x U - 2 :=
    HeadPole.child_excess_eq (L.site i) (L.removal_parent i hu)
  change HeadSite.ordinaryRange _ ((𝒵).incoming i U + freeOutput L i U + _)
  rw [he]
  rcases (freeOutput_bounds L i U).1.eq_or_lt with h0|hpos
  · rw [← h0,add_zero]
    have hm := h.resolve_left (fun h => (show 0 < freeOutput L i U from h).ne h0)
    rcases (supplement_mate L i hm).2.2.2 with h|⟨h,hna⟩
    · have hq' := ((𝒵).incoming_bounds i U).2.trans (H.incoming_cap i hu)
      exact .inl ⟨h,by linarith only [h₁,hq']⟩
    rw [unassigned_in hq hi.1 hu hna,zero_add]
    have hh := (excess_le_large L hu).trans (mixed_bound L rx h)
    exact .inr ⟨hh.trans_eq (by norm_num [Sites.yPlus,Sites.y,Column.y]),h₁⟩
  have hn := (freeOutput_contact L i hpos).1.2.2.1
  rw [unassigned_in hq hi.1 hu hn.2.1]
  exact .inl ⟨hn.2.2,by linarith only [h₁,(freeOutput_bounds L i U).2]⟩

theorem supplement_valid (H : (𝒵).Selection) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) : (supplement L rx).Valid H where
  bounds i U := ⟨(freeOutput_bounds L i U).1,le_rfl,(freeOutput_bounds L i U).2,
    supplement_bound L rx i U⟩
  active _ _ := supplement_active
  attach i U h := by
    obtain ⟨h₁,h₂⟩ := freeOutput_contact L i h
    obtain ⟨v,hf,he,hm⟩ := h₂
    have hu := h₁.2.2.1
    refine ⟨⟨v,hf,he,?_⟩,unassigned_out H hq hw h₁.1 hu.1 hu.2.1,
      outside_witness_zero hw (ExtraAttachments.lowOpen_off h₁.1)⟩
    change freeOutput L i U ≤ _
    rw [freeOutput,ite_eq_left ⟨h₁,⟨v,hf,he,hm⟩⟩]
    exact hm
  incoming _ _ := supplement_range H hq
  compatible i h := by
    have hh : lowOpen L i ∧ keepMate L i := h.elim
      (fun h => ⟨(sparse L i h).1,(sparse L i h).2.1⟩)
      (fun h => ⟨(sparse L i h).1,(sparse L i h).2.1⟩)
    refine ⟨outside_witness_zero hw (ExtraAttachments.lowOpen_off hh.1),?_⟩
    obtain ⟨W,hW,hna,h₀⟩ := hh.2
    have hz := unassigned_out H hq hw hh.1 hW hna
    have pos {U} (h : 0 < H.outgoing i U + (supplement L rx).out i U) :
        (U = (L.step i).U ∨ U = (L.step i).V) ∧ U ≠ W := by
      have he : U ∈ (L.step i).ends := by
        rcases lt_or_ge 0 (H.outgoing i U) with ho|ho
        · exact outgoing_end H ho
        exact (supplement_active (rx := rx) (L := L) (i := i) (U := U)
          (.inl (by linarith only [ho,h]))).2
      refine ⟨(mem_insert.mp he).imp_right mem_singleton.mp,?_⟩
      rintro rfl
      change 0 < H.outgoing i U + freeOutput L i U at h
      linarith only [hz,h₀,h]
    intro U V hU hV
    obtain ⟨h₁,h₂⟩ := pos hU
    obtain ⟨h₃,h₄⟩ := pos hV
    have := (mem_insert.mp hW).imp_right mem_singleton.mp
    grind only
end Reservations.Assembly
