import Reservations.SiteExtraDirection
import Reservations.SiteConnectorCost
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Optional two-way contacts and the retained pair for low sites (§12)

Unused requests are zero. A selected contact at the end without an
assignment can use both directions, and either mate may be an incoming
head. At most one attachment to the final vertices is permitted when
the pair is retained.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Discount
set_option maxHeartbeats 1300000
set_option maxRecDepth 4100
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def lowOpen (i : Fin L.m) := (L.trial i).z < (k0:ℝ) ∧
    (smallAssigned L i = false ∨ largeAssigned L i = false)

structure ExtraAttachments where
  out : Fin L.m → Piece (n+1) → ℝ
  inc : Fin L.m → Piece (n+1) → ℝ
  mate : Fin L.m → Piece (n+1) → ℝ

variable {L} {Z : SiteRequests L} {C : ChildTrees D} {a : Fin L.m → ℝ}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

namespace ExtraAttachments
variable (A : ExtraAttachments L)

def far (a : Fin L.m → ℝ) (i : Fin L.m) (U : Piece (n+1)) :=
  farPortion L a i U + A.out i U

def pair (i : Fin L.m) (U : Piece (n+1)) := pairPortion L rx i U + A.mate i U

def en (i : Fin L.m) (U : Piece (n+1)) : Prop := enabled L rx i U ∨
  (U = L.U i ∧ 0 < A.mate i (L.V i)) ∨ (U = L.V i ∧ 0 < A.mate i (L.U i))

def contact (i : Fin L.m) (U : Piece (n+1)) := ∃ v ∈ (L.localPlan (L.site i)).final,
  (L.site i).graph.Adj U v ∧ A.out i U ≤ (L.site i).link U v

def retained (i : Fin L.m) := 0 < A.mate i (L.U i) ∨ 0 < A.mate i (L.V i)

structure Valid (H : Z.Selection) : Prop where
  bounds : ∀ i U, 0 ≤ A.inc i U ∧ A.inc i U ≤ A.out i U ∧ A.out i U ≤ 1 ∧
    0 ≤ A.mate i U ∧ A.mate i U ≤ min 1 ((L.site i).link (L.U i) (L.V i))
  active : ∀ i U, 0 < A.out i U ∨ 0 < A.mate i U → lowOpen L i ∧ U ∈ (L.step i).ends
  attach : ∀ i U, 0 < A.out i U → A.contact i U ∧ H.outgoing i U = 0 ∧ Z.witness i = 0
  incoming : ∀ i U, 0 < A.inc i U ∨ 0 < A.mate i U →
    HeadSite.ordinaryRange (Grid.excess x U) (Z.incoming i U + A.inc i U + A.mate i U)
  compatible : ∀ i, A.retained i → Z.witness i = 0 ∧
    ∀ U V, 0 < H.outgoing i U + A.out i U → 0 < H.outgoing i V + A.out i V → U = V

def empty (L : D.Schedules hx) : ExtraAttachments L :=
  ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩

theorem empty_valid (H : Z.Selection) : (empty L).Valid H where
  bounds i U := ⟨le_rfl,le_rfl,zero_le_one,le_rfl,le_min zero_le_one
    ((L.site i).link_nn hx _ _)⟩
  active i U := by simp [empty]
  attach i U := by simp [empty]
  incoming i U := by simp [empty]
  compatible i := by simp [retained,empty]

variable {A}
theorem Valid.off (h : A.Valid H) {i : Fin L.m} (hi : ¬lowOpen L i) (U : Piece (n+1)) :
    A.out i U = 0 ∧ A.inc i U = 0 ∧ A.mate i U = 0 := by
  obtain ⟨h0,h1,_,h2,_⟩ := h.bounds i U
  have ho := le_antisymm (not_lt.mp (fun hp => hi (h.active i U (.inl hp)).1)) (h0.trans h1)
  exact ⟨ho,le_antisymm (h1.trans_eq ho) h0,
    le_antisymm (not_lt.mp (fun hp => hi (h.active i U (.inr hp)).1)) h2⟩

end ExtraAttachments

def extraPrice (H : (𝒵).Selection) (E : H.plan.Placed C)
    (a : Fin L.m → ℝ) (A : ExtraAttachments L) (i : Fin L.m) :=
  countedSiteCost L rx p q t l i +
    (H.enabledNet (A.far a) (A.en rx) (fun j U => A.inc j U + A.pair rx j U) i -
      (lowBonus (bonusRate L rx) (𝒵) A.inc (A.pair rx) i (L.U i) +
        lowBonus (bonusRate L rx) (𝒵) A.inc (A.pair rx) i (L.V i)) -
      H.lowRefund (A.far a) (A.en rx) i) - H.fixed E i

end Reservations.Assembly
