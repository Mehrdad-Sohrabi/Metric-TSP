import CloudFlexWiringBundle
import CloudFlexDispatch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Site-wise request rates and the resulting admissible menus -/
noncomputable section
namespace Reservations.Paper.Attach
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open MetricTSP Assembly.Cheap SmallCut Flex Flex.Measure
set_option maxHeartbeats 2300000
set_option maxRecDepth 9200

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {i : Fin L.m} {Z : SiteRequests L} {A : ExtraAttachments L}
  {a : Fin L.m → ℝ} {S : Fin L.m → Measure.Entry}

structure SiteRates (Z : SiteRequests L) (a : Fin L.m → ℝ) (A : ExtraAttachments L)
    (S : Fin L.m → Measure.Entry) : Prop where
  site : ∀ i, Snapshot L i (S i).1.1
  active : ∀ i, ((S i).1.2.map (members (n+1))).toFinset = (L.localPlan (L.site i)).contributes
  left : ∀ i, 0 < (S i).2.1.1.1 ↔ 0 < Z.pool i (L.U i)
  right : ∀ i, 0 < (S i).2.1.2.1 ↔ 0 < Z.pool i (L.V i)
  leftExtra : ∀ i, 0 < (S i).2.1.1.2 ↔ 0 < A.out i (L.U i)
  rightExtra : ∀ i, 0 < (S i).2.1.2.2 ↔ 0 < A.out i (L.V i)
  witness : ∀ i, 0 < (S i).2.2.1 ↔ 0 < Z.witness i
  far : ∀ i, 0 < (S i).2.2.2.1 ↔ 0 < a i
  dormant : ∀ i, (S i).2.2.2.2 = true ↔ Cheap.support L i

def sourceSlot (S : Fin L.m → Measure.Entry) (i : Fin L.m) (U : Piece (n+1)) :
    Cell × EndRates :=
  if U = L.U i then ((S i).1.1.2.1.1.1,(S i).2.1.1) else ((S i).1.1.2.1.1.2,(S i).2.1.2)

def menu (S : Fin L.m → Measure.Entry) : Request Z a A → Ticket
  | .inl (.inl (.inl j)) =>
    match j.2.val with
    | some chosen => ((S j.1).1,(sourceSlot (L:=L) S j.1 chosen).2.1,0,(sourceSlot (L:=L) S j.1 chosen).1)
    | none => ((S j.1).1,(S j.1).2.2.1,1,[])
  | .inl (.inl (.inr j)) => ((S j.val).1,(S j.val).2.2.2.1,2,[])
  | .inl (.inr j) =>
    let t := sourceSlot (L:=L) S j.val.1 j.val.2
    ((S j.val.1).1,t.2.2,3,t.1)
  | .inr j => ((S j.val).1,0,4,[])

theorem uv_ne (L : D.Schedules hx) (i : Fin L.m) : L.V i ≠ L.U i :=
  (L.avail i).adj.ne.symm

theorem SiteRates.source (h : SiteRates Z a A S) {U : Piece (n+1)}
    (hu : U ∈ (L.step i).ends) :
    let p := sourceSlot (L:=L) S i U
    members (n+1) p.1 = U ∧ (0 < p.2.1 ↔ 0 < Z.pool i U) ∧ (0 < p.2.2 ↔ 0 < A.out i U) := by
  rcases mem_insert.mp hu with eq|eq
  · change U = L.U i at eq
    rw [eq]
    simp only [sourceSlot,ite_true]
    exact ⟨(h.site i).atStep.first,h.left i,h.leftExtra i⟩
  have hv : U = L.V i := mem_singleton.mp eq
  rw [hv]
  simp only [sourceSlot,ite_eq_right (uv_ne L i)]
  exact ⟨(h.site i).atStep.second,h.right i,h.rightExtra i⟩

theorem SiteRates.bundle (h : SiteRates Z a A S) {H : Z.Selection} (ha : A.Valid H) :
    Bundle Z a A (menu S) := by
  constructor
  · rintro ⟨i,⟨_|U,hp⟩⟩
    · exact ⟨⟨h.site i,h.witness i⟩,fun _ e => (by cases e),fun _ => rfl⟩
    have hs := h.source (i:=i) (U:=U) hp.1
    refine ⟨⟨h.site i,hs.2.1⟩,?_,fun e => (by cases e)⟩
    intro V he
    have eq : U = V := Option.some.inj he
    exact ⟨rfl,hs.1.trans eq,h.active i⟩
  · intro j
    exact ⟨⟨h.site _,h.far _⟩,rfl⟩
  · intro j
    have hs := h.source (ha.active _ _ (.inl j.property)).2
    exact ⟨⟨h.site _,hs.2.2⟩,rfl,hs.1⟩
  · intro j
    exact ⟨⟨h.site _,by simp [menu]⟩,rfl⟩

end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.SiteRates.bundle
