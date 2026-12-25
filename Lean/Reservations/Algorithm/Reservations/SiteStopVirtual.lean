import Reservations.SiteStopGeometry
import Reservations.HeadSpec
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Wall membership along each virtual side away from the tail
-/
noncomputable section
namespace Reservations.Assembly.Stop
open Finset TSPGap Classical RecursiveTSP Grid Bands.Schedules Laminar Purchase Purchase.Offer
open Cover Twins
set_option maxHeartbeats 90000
set_option maxRecDepth 900
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {C : ChildTrees d} {T : Finset (Label n)}
  {hn : 0 < n} {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}

variable {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle)}

variable {q : ((Ret d hn keep htop hsingle)).Node} {X : Test (((Ret d hn keep htop hsingle)).Child q)} {U : Piece n}

theorem expanded {A : Finset (((Ret d hn keep htop hsingle)).Child q)} {a : ((Ret d hn keep htop hsingle)).Child q} {v : Fin n} (hv : v ∈ a.val.val) :
    v.castSucc ∈ ((Ret d hn keep htop hsingle)).cells.expand A ↔ a ∈ A := by
  have hv' : ((Ret d hn keep htop hsingle)).cells.locate q v.castSucc = some a :=
    (((Ret d hn keep htop hsingle)).found q _ a).mpr (Family.mem_lift.mpr ⟨v,hv,rfl⟩)
  rw [((Ret d hn keep htop hsingle)).cells.expand_iff]
  exact ⟨by rintro ⟨b,hb,h⟩; rwa [Option.some.inj (hv'.symm.trans h)],fun h => ⟨a,h,hv'⟩⟩

theorem virtual_step (ok : X.Valid (virtualAdj heads q))
    (hw : ∀ v ∈ ((Ret d hn keep htop hsingle)).cells.expand X.outside, v ∉ ((Ret d hn keep htop hsingle)).cells.expand X.inside → v ∈ Family.lift U)
    {a b : ((Ret d hn keep htop hsingle)).Child q} (he : virtualAdj heads q a b)
    (hb : Disjoint b.val.val U) (ha : a ∈ X.inside) : b ∈ X.inside := by
  obtain ⟨w,w₁⟩ := ((Ret d hn keep htop hsingle)).ne _ b.val.2
  by_contra h
  have ht := hw _ ((expanded w₁).mpr (ok.1.near _ ha _ he)) (mt (expanded w₁).mp h)
  obtain ⟨v,hv,h⟩ := Family.mem_lift.mp ht
  exact disjoint_left.mp hb w₁ ((Fin.castSucc_injective _ h) ▸ hv)

theorem side_value (hs : HeadSpec hn C (T := T) (keep := keep) (htop := htop) (hsingle := hsingle) heads) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (ok : X.Valid (virtualAdj heads q))
    (hw : ∀ v ∈ ((Ret d hn keep htop hsingle)).cells.expand X.outside, v ∉ ((Ret d hn keep htop hsingle)).cells.expand X.inside → v ∈ Family.lift U)
    (k : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (ho : (heads k).owner = q)
    (b : Bool) (hd : Disjoint ((heads k).side b) U) :
    let B := ((Ret d hn keep htop hsingle)).cells.expand X.inside \ Family.lift U
    (Family.lift ((heads k).side b) ⊆ B ↔ headChild hn heads k ho b ∈ X.inside) ∧
      (Family.lift ((heads k).side b) ⊆ B ∨ Disjoint (Family.lift ((heads k).side b)) B) := by
  subst q
  let p := (heads k).owner
  let r := headChild hn heads k rfl b
  have hr : r.val.val ⊆ (heads k).side b := headChild_inside hn heads k rfl b
  let B := ((Ret d hn keep htop hsingle)).cells.expand X.inside \ Family.lift U
  have reach (a e : ((Ret d hn keep htop hsingle)).Child p) (ha : a.val.val ⊆ (heads k).side b)
      (he : e.val.val ⊆ (heads k).side b) (hin : a ∈ X.inside) : e ∈ X.inside := by
    have move : ∀ v, Relation.ReflTransGen (fun i j => virtualAdj heads p i j ∧
        j.val.val ⊆ (heads k).side b) a v → v ∈ X.inside := by
      intro v h
      induction h with
      | refl => exact hin
      | tail _ h ih => exact virtual_step ok hw h.1 (Disjoint.mono_left h.2 hd) ih
    exact move _ (linked_gen hn hs hT hc k b a e ha he)
  have test (u) (hu : u ∈ Family.lift ((heads k).side b)) : u ∈ B ↔ r ∈ X.inside := by
    obtain ⟨v,hv,rfl⟩ := Family.mem_lift.mp hu
    obtain ⟨w,hw'⟩ := ((Ret d hn keep htop hsingle)).ne _ ((heads k).head (!b)).2
    have hw₀ := (heads k).inside (!b) hw'
    have hne : v ≠ w := by
      rintro rfl
      cases b
      · exact disjoint_left.mp (heads k).apart hv hw₀
      exact disjoint_left.mp (heads k).apart hw₀ hv
    obtain ⟨e,he⟩ := child_at hn p ((heads k).within _ hv) ((heads k).within _ hw₀) hne
    have sub := spec_union hn hs hT k b e.val e.2 ⟨v,mem_inter.mpr ⟨he,hv⟩⟩
    refine ⟨fun h => reach _ _ sub hr ((expanded he).mp (mem_sdiff.mp h).1),fun h =>
      mem_sdiff.mpr ⟨(expanded he).mpr (reach _ _ hr sub h),?_⟩⟩
    intro hh
    obtain ⟨u,hu,h⟩ := Family.mem_lift.mp hh
    exact disjoint_left.mp hd hv ((Fin.castSucc_injective _ h) ▸ hu)
  have iff₁ : Family.lift ((heads k).side b) ⊆ B ↔ r ∈ X.inside := by
    obtain ⟨w,hw'⟩ := ((Ret d hn keep htop hsingle)).ne _ r.val.2
    have h : w.castSucc ∈ Family.lift ((heads k).side b) := Family.mem_lift.mpr ⟨_,hr hw',rfl⟩
    exact ⟨fun f => (test _ h).mp (f h),fun h _ hu => (test _ hu).mpr h⟩
  refine ⟨iff₁,or_iff_not_imp_left.mpr (fun h => disjoint_left.mpr (fun u hu hb => ?_))⟩
  exact h (iff₁.mpr ((test u hu).mp hb))
end Reservations.Assembly.Stop
