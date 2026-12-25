import Reservations.SiteExtraRequests
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# A single prescribed forest including the requests at needy low members
-/
noncomputable section
namespace Reservations.Assembly.ExtraAttachments
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1300000
set_option maxRecDepth 4900
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {Z : SiteRequests L} {H : Z.Selection} {A : ExtraAttachments L}

abbrev Index (A : ExtraAttachments L) :=
  {s : Fin L.m × Piece (n+1) // 0 < A.out s.1 s.2}

theorem lowOpen_off {i : Fin L.m} (hi : lowOpen L i) : ¬highSingle L i :=
  fun h => hi.1.not_ge (Incidence.paperPolicy.ordered'.trans h.1)

namespace Valid
variable (hA : A.Valid H) (ha : H.CompatibleFar a)

def dst (hA : A.Valid H) (i : A.Index) :=
  Classical.choose (hA.attach i.val.1 i.val.2 i.property).1

theorem dst_spec (i : A.Index) :
    hA.dst i ∈ (L.localPlan (L.site i.val.1)).final ∧
      (L.site i.val.1).graph.Adj i.val.2 (hA.dst i) ∧
      A.out i.val.1 i.val.2 ≤ (L.site i.val.1).link i.val.2 (hA.dst i) :=
  Classical.choose_spec (hA.attach i.val.1 i.val.2 i.property).1

include hA in
theorem old_apart (j : Z.Index ⊕ FarIndex a) (i : A.Index)
    (he : (farPlan ha).owner j = i.val.1) :
    (farPlan ha).source j ≠ i.val.2 ∧ ¬(farPlan ha).extra j := by
  have h := (hA.active _ _ (.inl i.property)).1
  rcases j with j|k
  · have ho := (hA.attach _ _ i.property).2
    change j.1 = i.val.1 at he
    constructor
    · intro hs
      have ht := H.prescribed_pos j
      change 0 < H.outgoing j.1 ((farPlan ha).source (.inl j)) at ht
      rw [he,hs,ho.1] at ht
      exact (lt_irrefl _ ht).elim
    have hw : Z.witness j.1 = 0 := he.symm ▸ ho.2
    rcases j with ⟨k,⟨_|U,h⟩⟩
    · exact fun _ => (show 0 < Z.witness k from h).ne hw.symm
    exact Option.some_ne_none _
  change k.val = i.val.1 at he
  rw [← he] at h
  exact (lowOpen_off h (((ha.1 k.val).2.1 k.property).1.1)).elim

def extended (hA : A.Valid H) (ha : H.CompatibleFar a) :
    ContactPlan L ((Z.Index ⊕ FarIndex a) ⊕ A.Index) where
  owner := Sum.elim (farPlan ha).owner (fun i => i.val.1)
  source := Sum.elim (farPlan ha).source (fun i => i.val.2)
  target := Sum.elim (farPlan ha).target hA.dst
  extra := Sum.elim (farPlan ha).extra (fun _ => False)
  removed := by
    rintro (j|i)
    · exact (farPlan ha).removed j
    exact (hA.active _ _ (.inl i.property)).2
  remaining := by
    rintro (j|i)
    · exact (farPlan ha).remaining j
    exact (L.localPlan _).after _ (L.in_plan i.val.1) (hA.dst_spec i).1
  adj := by
    rintro (j|i)
    · exact (farPlan ha).adj j
    exact (hA.dst_spec i).2.1
  regular := by
    rintro (j|i) (k|l) hj hk he hu
    · exact congrArg Sum.inl ((farPlan ha).regular j k hj hk he hu)
    · exact ((hA.old_apart ha j l he).1 hu).elim
    · exact ((hA.old_apart ha k i he.symm).1 hu.symm).elim
    exact congrArg Sum.inr (Subtype.ext (Prod.ext he hu))
  separate := by
    rintro (j|i) (k|l) hj he hu
    · exact congrArg Sum.inl ((farPlan ha).separate j k hj he hu)
    · exact ((hA.old_apart ha j l he).2 hj).elim
    · exact False.elim hj
    exact False.elim hj

def restrict (E : (hA.extended ha).Placed C) : (farPlan ha).Placed C where
  pick j := E.pick (.inl j)
  injective := fun i j h => Sum.inl.inj (E.injective (a₁ := .inl i) (a₂ := .inl j) h)
  realized j := E.realized (.inl j)

theorem only_high {i : Fin L.m} (hi : highSingle L i)
    (ho : (farPlan ha).onlyOne i) : (hA.extended ha).onlyOne i := by
  have hn (j : A.Index) (he : j.val.1 = i) : False :=
    lowOpen_off (hA.active _ _ (.inl j.property)).1 (he.symm ▸ hi)
  rintro (j|j) (k|k) hj hk
  · exact congrArg Sum.inl (ho j k hj hk)
  · exact (hn k hk).elim
  · exact (hn j hj).elim
  exact (hn j hj).elim

theorem only_low {i : Fin L.m} (hi : A.retained i) : (hA.extended ha).onlyOne i := by
  let P := hA.extended ha
  obtain ⟨hw,he⟩ := hA.compatible i hi
  have ht : lowOpen L i := hi.elim (fun h => (hA.active _ _ (.inr h)).1)
    (fun h => (hA.active _ _ (.inr h)).1)
  have test (j) (hj : P.owner j = i) :
      ¬P.extra j ∧ 0 < H.outgoing i (P.source j) + A.out i (P.source j) := by
    rcases j with (j|k)|s
    · change j.1 = i at hj
      refine ⟨?_,add_pos_of_pos_of_nonneg (by rw [← hj]; exact H.prescribed_pos j)
        ((hA.bounds _ _).1.trans (hA.bounds _ _).2.1)⟩
      have hw' : Z.witness j.1 = 0 := hj.symm ▸ hw
      rcases j with ⟨k,⟨_|U,h⟩⟩
      · exact fun _ => (show 0 < Z.witness k from h).ne hw'.symm
      exact Option.some_ne_none _
    · change k.val = i at hj
      rw [← hj] at ht
      exact (lowOpen_off ht (((ha.1 k.val).2.1 k.property).1.1)).elim
    change s.val.1 = i at hj
    exact ⟨fun h => h,add_pos_of_nonneg_of_pos (H.outgoing_nn _ _) (by rw [← hj]; exact s.property)⟩
  intro j k hj hk
  exact P.regular j k (test j hj).1 (test k hk).1 (hj.trans hk.symm)
    (he _ _ (test j hj).2 (test k hk).2)

end Valid
end Reservations.Assembly.ExtraAttachments
