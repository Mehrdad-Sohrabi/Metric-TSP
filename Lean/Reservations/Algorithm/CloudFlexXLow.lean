import CloudFlexHigh
import CloudFlexWalkGuard
import Reservations.SiteLowJoint
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Computing the ordinary sign below the low threshold

All positively rising terminals have at least one responsible end.
The final inequality defining responsibility is independent of that
end. Consequently it suffices to prefer the first end whenever the
ordinary assignment test at that end passes.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

def owner (g : Evaluation) (K : Cells) (V : Cell) :=
  if canAssign g K (g.2.1.1.1,V) then g.2.1.1.1 else g.2.1.1.2

def picks (g : Evaluation) (K : Cells) (W : Cell) :=
  sees K fun V => highTarget g K V && equalCity g.1.1.1 (owner g K V) W

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {K : Cells}
    {rx : RationalData x} {q : Fin L.m → Piece (n+1) → ℝ}

def FirstOwner (L : d.Schedules hx) : Prop :=
  ∀ i, (L.trial i).z < (k0:ℝ) →
    let s := L.step i
    let S := L.localPlan (L.site i)
    ∀ V ∈ S.highPositive s,
      S.lowOwner s V = if S.canAssign s s.U V then s.U else s.V

theorem owner_valid (L : d.Schedules hx) (i : Fin L.m)
    (full : (L.localPlan (L.site i)).Full) (hz : (L.trial i).z < (k0:ℝ))
    {V} (hv : V ∈ (L.localPlan (L.site i)).highPositive (L.step i)) :
    let s := L.step i
    let S := L.localPlan (L.site i)
    S.lowResponsible s V (if S.canAssign s s.U V then s.U else s.V) := by
  intro s S
  obtain ⟨hc,hr⟩ := mem_filter.mp hv
  obtain ⟨W,hw,ha,hb⟩ := S.low_exists hx full (L.in_plan i) hz hc hr
  split
  next h => exact ⟨mem_insert_self ..,h,hb⟩
  next h =>
    rcases mem_insert.mp hw with rfl|hw
    · exact (h ha).elim
    rw [mem_singleton.mp hw] at ha
    exact ⟨mem_insert_of_mem (mem_singleton_self _),ha,hb⟩

theorem star_pos : (0:ℝ) < Sites.aStar := by
  exact_mod_cast (by decide +kernel : (0:ℚ) < Sites.aStar)

local notation "𝕢" => L.localPlan (L.site i)

namespace Snapshot
variable (h : Snapshot L i g)
include h

theorem owner_eq (hk : reads (n+1) K = (𝕢).contributes)
    (rule : FirstOwner L) (hz : (L.trial i).z < (k0:ℝ)) {V : Cell}
    (hv : members (n+1) V ∈ (𝕢).highPositive (L.step i)) :
    members (n+1) (owner g K V) = (𝕢).lowOwner (L.step i) (members (n+1) V) := by
  rw [rule i hz _ hv]
  simp only [owner,apply_ite (members (n+1)),h.canAssign_iff hk,h.atStep.first,h.atStep.second]

theorem picks_iff (hk : reads (n+1) K = (𝕢).contributes)
    (rule : FirstOwner L) (hz : (L.trial i).z < (k0:ℝ)) (W : Cell) :
    picks g K W = true ↔ ((𝕢).assignedLow (L.step i) (members (n+1) W)).Nonempty := by
  simp only [picks,sees_iff,Bool.and_eq_true,h.highTarget_iff hk,h.size,equalCity_iff]
  constructor
  · rintro ⟨V,_,hv,eq⟩
    rw [h.owner_eq hk rule hz hv] at eq
    obtain ⟨hm,hr⟩ := mem_filter.mp hv
    exact ⟨_,mem_filter.mpr ⟨hm,hr,eq⟩⟩
  rintro ⟨U,hu⟩
  obtain ⟨hc,hr,eq⟩ := mem_filter.mp hu
  obtain ⟨V,hv,rfl⟩ := reads_iff.mp (show U ∈ reads (n+1) K by rw [hk];exact hc)
  have ht : members (n+1) V ∈ (𝕢).highPositive (L.step i) := mem_filter.mpr ⟨hc,hr⟩
  exact ⟨V,hv,ht,(h.owner_eq hk rule hz ht).trans eq⟩

theorem low_sign (hk : reads (n+1) K = (𝕢).contributes)
    (rule : FirstOwner L) (hz : (L.trial i).z < (k0:ℝ)) (hq : LowDirections L rx q)
    {W : Cell} (hw : members (n+1) W ∈ (L.step i).ends) :
    picks g K W = true ↔ 0 < q i (members (n+1) W) := by
  rw [h.picks_iff hk rule hz]
  rcases ((hq i).2 hz).1 _ hw with ⟨eq,he⟩|⟨V,hv,_,pos,_⟩
  · simp [eq,he]
  exact iff_of_true ⟨V,hv⟩ (star_pos.trans pos)
end Snapshot
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.low_sign

