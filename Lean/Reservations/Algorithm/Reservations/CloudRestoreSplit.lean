import Reservations.SiteStopRegional
import Reservations.CloudRestoreIntact
import Reservations.SiteAccessMute
import Reservations.HeadT1Mean
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! For each payable test the original principal component stays intact,
including both copies of the root if the component contains it. -/
noncomputable section
namespace Reservations.Assembly.Stop
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Pricing Grid Laminar Twins
set_option maxHeartbeats 3000000
variable {n : ℕ} {x : Vec n} {U B D : Finset (Fin n)}

theorem split_side (hx : x ∈ subtourLP n) {r : Fin n}
    {A : Finset (Fin (n+1))} (hl : Fin.last n ∉ A)
    (hs : Family.lift D ⊆ A ∨ Disjoint A (Family.lift D))
    (strict : pairSum (splitPoint x r) A (Family.lift U ∪ A)ᶜ < 1) :
    pull r D ⊆ A ∨ Disjoint A (pull r D) := by
  have hfeas := split_feasible hx r
  have hv : Fin.last n ∈ (Family.lift U ∪ A)ᶜ :=
    mem_compl.mpr fun h => (mem_union.mp h).elim (Family.last_not U) hl
  have h : r.castSucc ∉ A := by
    intro h
    have h₁ := right_mono hfeas A (singleton_subset_iff.mpr hv)
    have h₂ := right_mono hfeas {Fin.last n} (singleton_subset_iff.mpr h)
    rw [pairSum_comm _ A {Fin.last n}] at h₁
    have he : pairSum (splitPoint x r) {Fin.last n} {r.castSucc} = 1 := by
      rw [pairSum_comm,pairSum,sum_singleton,sum_singleton]
      exact (twin_link x x r).1
    exact strict.not_ge (he.ge.trans (h₂.trans h₁))
  rcases hs with hs|hs
  · have hn : r ∉ D := fun h' => h (hs (Family.mem_lift.mpr ⟨r,h',rfl⟩))
    exact .inl ((pull_is_lift hn).trans_le hs)
  refine .inr (disjoint_left.mpr fun k hk hd => ?_)
  rcases eq_castSucc_or_eq_last k with ⟨u,rfl⟩|rfl
  · have hu : u ∈ D := by simpa using hd
    exact disjoint_left.mp hs hk (Family.mem_lift.mpr ⟨u,hu,rfl⟩)
  exact hl hk

end Reservations.Assembly.Stop
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule Bands.Residual Twins Exposure
set_option maxHeartbeats 2500000
set_option maxRecDepth 6100
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  {L : D.Schedules hx} {C : ChildTrees D}

theorem principal_side (rev : ReverseCover L C) (i : Fin L.m) 
    {B : Finset (Fin (n+1))}
    (hConst : ∀ P ∈ (L.step i).C, Family.lift P ⊆ B ∨ Disjoint (Family.lift P) B)
    (hEdge : ∀ u v, s(u,v) ∈ C.tree (L.site i) →
      (L.site i).childAt u ∈ (L.step i).C → (L.site i).childAt v ∈ (L.step i).C →
      (Family.lift ((L.site i).childAt u) ⊆ B ↔ Family.lift ((L.site i).childAt v) ⊆ B)) :
    Family.lift ((L.step i).C.biUnion id) ⊆ B ∨
      Disjoint B (Family.lift ((L.step i).C.biUnion id)) := by
  let R := L.site i
  let s := L.step i
  let side := fun P => P ∈ s.C ∧ Family.lift P ⊆ B
  have hcut (u v) (h : s(u,v) ∈ C.tree R) (hs : R.childAt u ∈ s.rest)
      (ht : R.childAt v ∈ s.rest) : side (R.childAt u) ↔ side (R.childAt v) := by
    have he : (remaining R.graph s.rest).Adj (R.childAt u) (R.childAt v) :=
      ⟨R.mem_fullEdges.mp ((C.forest R).sub h),hs,ht⟩
    have hc : R.childAt u ∈ s.C ↔ R.childAt v ∈ s.C := by
      constructor
      · intro h
        rw [Bands.Region.Step.cluster_at (L.avail i).principal h]
        exact mem_cluster.mpr ⟨ht,he.reachable⟩
      intro h
      rw [Bands.Region.Step.cluster_at (L.avail i).principal h]
      exact mem_cluster.mpr ⟨hs,he.reachable.symm⟩
    exact ⟨fun h₁ => ⟨hc.mp h₁.1,(hEdge u v h h₁.1 (hc.mp h₁.1)).mp h₁.2⟩,
      fun h₁ => ⟨hc.mpr h₁.1,(hEdge u v h (hc.mpr h₁.1) h₁.1).mpr h₁.2⟩⟩
  by_cases h : ∃ P ∈ s.C, Family.lift P ⊆ B
  · obtain ⟨P,hP,hpb⟩ := h
    left
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Family.mem_lift.mp hu
    obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hv
    have ha := (rev.principal_uniform (L.in_plan i) side hcut hP hA).mp ⟨hP,hpb⟩
    exact ha.2 (Family.mem_lift.mpr ⟨v,hvA,rfl⟩)
  right
  refine disjoint_left.mpr fun u hub hu => ?_
  obtain ⟨v,hv,rfl⟩ := Family.mem_lift.mp hu
  obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hv
  have hh := (hConst A hA).resolve_left (fun hh => h ⟨A,hA,hh⟩)
  exact disjoint_left.mp hh (Family.mem_lift.mpr ⟨v,hvA,rfl⟩) hub

end Reservations.Assembly

namespace Reservations.Assembly.Stop
open Finset TSPGap Classical RecursiveTSP Grid Bands.Schedules Laminar Purchase Purchase.Offer
open Cover Twins
set_option maxHeartbeats 1700000
set_option maxRecDepth 900
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {C : ChildTrees d} {T : Finset (Label n)}
  {hn : 0 < n} {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}

variable {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle)}

theorem intact_region (hs : HeadSpec hn C (T := T) (keep := keep) (htop := htop) (hsingle := hsingle) heads) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (rev : ReverseCover L C) {U : Piece n} (i : Fin L.m) (hu : U ∈ (L.step i).ends) {root : Fin n}
    {q : ((Ret d hn keep htop hsingle)).Node} {X : Test (((Ret d hn keep htop hsingle)).Child q)} (ok : X.Valid (virtualAdj heads q))
    (j : Fin (Fintype.card C.Edge)) (b : Bool)
    (hown : q = (heads (Fin.castAdd (zeroEdges c T).card j)).owner)
    (hside : (heads (Fin.castAdd (zeroEdges c T).card j)).side b = U)
    (hw : ∀ v ∈ ((Ret d hn keep htop hsingle)).cells.expand X.outside, v ∉ ((Ret d hn keep htop hsingle)).cells.expand X.inside → v ∈ Family.lift U)
    (hLast : Fin.last n ∉ ((Ret d hn keep htop hsingle)).cells.expand X.inside \ Family.lift U)
    (strict : pairSum (splitPoint x root) (((Ret d hn keep htop hsingle)).cells.expand X.inside \ Family.lift U)
      (Family.lift U ∪ (((Ret d hn keep htop hsingle)).cells.expand X.inside \ Family.lift U))ᶜ < 1) :
    pull root ((L.step i).C.biUnion id) ⊆
        ((Ret d hn keep htop hsingle)).cells.expand X.inside \ Family.lift U ∨
      Disjoint (((Ret d hn keep htop hsingle)).cells.expand X.inside \ Family.lift U)
        (pull root ((L.step i).C.biUnion id)) := by
  let B := ((Ret d hn keep htop hsingle)).cells.expand X.inside \ Family.lift U
  let R := L.site i
  have hc₀ {P : Piece n} (hp : P ∈ (L.step i).C) : P ∈ R.children :=
    (L.avail i).sub ((L.step i).rest_sub ((L.avail i).C_sub hp))
  have hd {P : Piece n} (hp : P ∈ (L.step i).C) : Disjoint P U := by
    apply R.children_disjoint (hc₀ hp) (L.removal_parent i hu)
    exact fun he => disjoint_left.mp (L.step i).disjoint_ends (he ▸ hu) ((L.avail i).C_sub hp)
  let k := fun e : ↥(C.tree R) => Fin.castAdd (zeroEdges c T).card
    (Fintype.equivFin C.Edge ⟨R,e⟩)
  have ho (e : ↥(C.tree R)) : (heads (k e)).owner = q :=
    (paid_region hs R j (b := b) (by rw [hside]; exact L.removal_parent i hu) e).trans hown.symm
  refine split_side hx hLast (principal_side rev i ?_ ?_) strict
  · intro P hp
    obtain ⟨e,he⟩ := incident C R (hc₀ hp)
    obtain ⟨b',hb⟩ : ∃ b', (heads (k e)).side b' = P := by
      rcases he with h|h
      · exact ⟨false,(hs.paid R e).1.trans h⟩
      exact ⟨true,(hs.paid R e).2.1.trans h⟩
    have ha := (side_value hs hT hc ok hw (k e) (ho e) b' (by rw [hb]; exact hd hp)).2
    rw [hb] at ha
    exact ha
  intro u v he hu hv
  let e : ↥(C.tree R) := ⟨s(u,v),he⟩
  have ends : s((heads (k e)).side false,(heads (k e)).side true) =
      s(R.childAt u,R.childAt v) := by
    rw [(show (heads (k e)).side false = (C.adj R e).U from (hs.paid R e).1),
      (show (heads (k e)).side true = (C.adj R e).V from (hs.paid R e).2.1)]
    exact congrArg (Sym2.map R.childAt) (C.ends_mk R e)
  have sideD (b : Bool) : Disjoint ((heads (k e)).side b) U := by
    rcases Sym2.eq_iff.mp ends with ⟨hf,ht⟩|⟨hf,ht⟩
    · cases b
      · rw [hf]; exact hd hu
      rw [ht]; exact hd hv
    cases b
    · rw [hf]; exact hd hv
    rw [ht]; exact hd hu
  have edge := headChild_adj hn heads (k e) (ho e)
  have step (b : Bool) := Disjoint.mono_left (headChild_inside hn heads (k e) (ho e) b) (sideD b)
  have eq : Family.lift ((heads (k e)).side false) ⊆ B ↔
      Family.lift ((heads (k e)).side true) ⊆ B :=
    ((side_value hs hT hc ok hw (k e) (ho e) false (sideD false)).1).trans
      (Iff.trans ⟨virtual_step ok hw edge (step true),
        virtual_step ok hw (virtualAdj_symm edge) (step false)⟩
        (side_value hs hT hc ok hw (k e) (ho e) true (sideD true)).1.symm)
  rcases Sym2.eq_iff.mp ends with ⟨hf,ht⟩|⟨hf,ht⟩
  · rw [hf,ht] at eq; exact eq
  rw [hf,ht] at eq; exact eq.symm
end Reservations.Assembly.Stop
#print axioms Reservations.Assembly.Stop.intact_region
