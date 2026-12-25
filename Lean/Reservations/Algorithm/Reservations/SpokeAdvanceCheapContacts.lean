import Reservations.SpokeAdvanceCheapPlan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Insert a fixed contact at each selected diffuse pair. These sites
already keep both mate directions but have no other attachment to the
final list. The prescribed contacts elsewhere are unchanged. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w
namespace Cheap
variable {T : Finset (Label (n+1))} {far : Fin L.m → ℝ}

abbrev Dormant (L : D.Schedules hx) := {i : Fin L.m // support L i}

def target (j : Dormant L) : Piece (n+1) := Classical.choose j.property.2

theorem target_spec (j : Dormant L) :
    target j ∈ (L.localPlan (L.site j.val)).final ∧
    ∃ e ∈ L.contactEdges j.val (L.U j.val) (target j), c e / L.price j.val - 1 ≤ 0.0045 :=
  Classical.choose_spec j.property.2

section Insert
variable {I : Type} (P : ContactPlan L I)

def Vacant : Prop := ∀ j, ¬ support L (P.owner j)

variable (no : Vacant P)

def extend (no : Vacant P) : ContactPlan L (I ⊕ Dormant L) where
  owner := Sum.elim P.owner Subtype.val
  source := Sum.elim P.source (fun j => L.U j.val)
  target := Sum.elim P.target target
  extra := Sum.elim P.extra (fun _ => False)
  removed := by
    rintro (j|i)
    · exact P.removed j
    exact mem_insert_self ..
  remaining := by
    rintro (j|i)
    · exact P.remaining j
    exact (L.localPlan _).after _ (L.in_plan i.val) (target_spec i).1
  adj := by
    rintro (j|i)
    · exact P.adj j
    obtain ⟨hv,e,he,_⟩ := target_spec i
    have hu : L.U i.val ∈ (L.step i.val).ends := mem_insert_self ..
    exact ⟨(end_separate hu ((L.localPlan _).after _ (L.in_plan i.val) hv)).1,e,he⟩
  regular := by
    rintro (j|i) (k|l) hj hk he hu
    · exact congrArg Sum.inl (P.regular j k hj hk he hu)
    · exact (no j ((show P.owner j = l.val from he).symm ▸ l.property)).elim
    · exact (no k ((show i.val = P.owner k from he) ▸ i.property)).elim
    exact congrArg Sum.inr (Subtype.ext he)
  separate := by
    rintro (j|i) (k|l) hj he hu
    · exact congrArg Sum.inl (P.separate j k hj he hu)
    · exact (no j ((show P.owner j = l.val from he).symm ▸ l.property)).elim
    · exact False.elim hj
    exact False.elim hj

def old (G : (extend P no).Placed C) : P.Placed C where
  pick j := G.pick (.inl j)
  injective := fun i j h => Sum.inl.inj (G.injective (a₁:=.inl i) (a₂:=.inl j) h)
  realized j := G.realized (.inl j)

theorem unique (k : Fin L.m) (h : P.onlyOne k) : (extend P no).onlyOne k := by
  rintro (j|i) (r|l) hj hr
  · exact congrArg Sum.inl (h j r hj hr)
  · have eq : P.owner j = l.val := hj.trans hr.symm
    exact (no j (eq.symm ▸ l.property)).elim
  · have eq : P.owner r = i.val := hr.trans hj.symm
    exact (no r (eq.symm ▸ i.property)).elim
  exact congrArg Sum.inr (Subtype.ext (hj.trans hr.symm))

end Insert

theorem vacant (H : (𝒵).Selection) (ha : H.CompatibleFar far)
    (hq : LowDirections L rx q) (hw : WitnessDirections L w) :
    Vacant ((valid H hq hw).extended ha) := by
  rintro ((j|k)|r) hi
  · change support L j.1 at hi
    have hs := cheapest_sharing hi.1.primary
    have hu := (H.valid j).2.1
    have he := unassigned_out H hq hw hs.1.1 hu (side_unassigned hs hu)
    exact (H.prescribed_pos j).ne he.symm
  · change support L k.val at hi
    exact ExtraAttachments.lowOpen_off hi.1.primary.1.1 (((ha.1 k.val).2.1 k.property).1.1)
  change support L r.val.1 at hi
  exact r.property.ne (off rx hi r.val.2).symm

end Cheap
end Reservations.Assembly
#print axioms Reservations.Assembly.Cheap.vacant
