import Reservations.SiteFarthestOffer
import Reservations.SiteChronologicalCover
import Reservations.SiteSupplement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Joint covering for farthest contacts and ordinary assignments (§12)
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {Z : SiteRequests L} {a : Fin L.m → ℝ}

def farPortion (L : D.Schedules hx) (a : Fin L.m → ℝ) (i : Fin L.m) (U : Piece (n+1)) : ℝ :=
  if U = smallerEnd L i then a i else 0

abbrev FarIndex (a : Fin L.m → ℝ) := {i : Fin L.m // 0 < a i}

namespace SiteRequests.Selection
variable (H : Z.Selection)

def CompatibleFar (a : Fin L.m → ℝ) : Prop :=
  FarDirections L a ∧ ∀ i, 0 < a i →
    H.outgoing i (smallerEnd L i) = 0 ∧ Z.witness i = 0

theorem prescribed_pos (j : Z.Index) :
    0 < H.outgoing j.1 (H.plan.source j) := by
  have hm : j.2 ∈ H.fromEnd j.1 (H.plan.source j) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact (Z.mass_pos j).trans_le (single_le_sum (f := fun k : Z.At j.1 => Z.mass ⟨j.1,k⟩)
    (fun _ _ => (Z.mass_pos _).le) hm)

variable {H} (ha : H.CompatibleFar a)
include ha in
theorem disjoint_far (j : Z.Index) (i : FarIndex a)
    (he : H.plan.owner j = i.val) : H.plan.source j ≠ smallerEnd L i.val ∧ ¬H.plan.extra j := by
  have ha' : 0 < a j.1 := by change 0 < a (H.plan.owner j); rw [he]; exact i.property
  obtain ⟨h0,hw⟩ := ha.2 j.1 ha'
  constructor
  · intro hn
    have hh := H.prescribed_pos j
    change j.1 = i.val at he
    rw [hn,← he,h0] at hh
    exact lt_irrefl _ hh
  · rcases j with ⟨k,⟨_|U,h⟩⟩
    · exact fun _ => (show 0 < Z.witness k from h).ne hw.symm
    exact Option.some_ne_none _

def farTarget (ha : H.CompatibleFar a) (i : FarIndex a) :=
  Classical.choose ((ha.1 i.val).2.1 i.property).2

theorem farTarget_spec (ha : H.CompatibleFar a) (i : FarIndex a) :
    farTarget ha i ∈ (L.step i.val).C ∧
      farTarget ha i ∈ (L.localPlan (L.site i.val)).final ∧
      (L.site i.val).graph.Adj (smallerEnd L i.val) (farTarget ha i) ∧
      a i.val ≤ 1 ∧ a i.val ≤ (L.site i.val).link (smallerEnd L i.val) (farTarget ha i) :=
  Classical.choose_spec ((ha.1 i.val).2.1 i.property).2

def farPlan (ha : H.CompatibleFar a) : ContactPlan L (Z.Index ⊕ FarIndex a) where
  owner := Sum.elim H.plan.owner Subtype.val
  source := Sum.elim H.plan.source (fun i => smallerEnd L i.val)
  target := Sum.elim H.plan.target (farTarget ha)
  extra := Sum.elim H.plan.extra (fun _ => False)
  removed := by
    rintro (j|i)
    · exact H.plan.removed j
    exact (smallerEnd_spec L i.val).1
  remaining := by
    rintro (j|i)
    · exact H.plan.remaining j
    exact (L.avail i.val).C_sub (farTarget_spec ha i).1
  adj := by
    rintro (j|i)
    · exact H.plan.adj j
    exact (farTarget_spec ha i).2.2.1
  regular := by
    rintro (j|i) (k|l) hj hk he hu
    · exact congrArg Sum.inl (H.plan.regular j k hj hk he hu)
    · exact ((disjoint_far ha j l he).1 hu).elim
    · exact ((disjoint_far ha k i he.symm).1 hu.symm).elim
    exact congrArg Sum.inr (Subtype.ext he)
  separate := by
    rintro (j|i) (k|l) hj he hu
    · exact congrArg Sum.inl (H.plan.separate j k hj he hu)
    · exact ((disjoint_far ha j l he).2 hj).elim
    · exact False.elim hj
    exact False.elim hj

variable {C : ChildTrees D}

def originalPlacement (ha : H.CompatibleFar a) (E : (farPlan ha).Placed C) :
    H.plan.Placed C where
  pick j := E.pick (.inl j)
  injective := fun i j h => Sum.inl.inj (E.injective (a₁ := .inl i) (a₂ := .inl j) h)
  realized j := E.realized (.inl j)

end SiteRequests.Selection
end Reservations.Assembly
