import CloudKeepCredit
import Reservations.CloudCycleScheduled
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Agreement of computed amounts with the enlarged-credit gate

Only a removed cell below the strict activation cutoff can inspect
the amount. There the support cap agrees with the enlarged amount
whenever the scheduled credit is positive, and both are zero otherwise.
Consequently the two mark lists suffice, without numerical credit advice. -/
noncomputable section
namespace Reservations.Paper.Flex
open TSPGap RecursiveTSP Finset Classical Column Grid Bands Laminar
open HeadTripod HeadSite HeadSite.Access Laminar.WallAudit.Scheduled
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (C : ChildTrees d) (M : d.Schedules hx)
    (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
    (en : Piece (n+1) → Prop) (m : Piece (n+1) → ℝ)
    (ok : Laminar.HeadSite.Access.FinalCredit C M m en)

local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d hx
local notation "Original" => enlarged C M en m
local notation "Computed" => offered C M 𝕣 en m

include ok in
theorem offered_eq {D : Piece (n+1)} (hd : D ∈ M.removals) (he : Grid.excess x D < 0.24) :
    Computed D = Original D := by
  have nn := (ok D hd).1
  by_cases pos : 0 < m D
  · exact (ite_eq_left (And.intro hd pos)).trans (ite_eq_left (And.intro pos he.le)).symm
  have eq := le_antisymm (le_of_not_gt pos) nn
  simp [offered,enlarged,eq]

include ok in
theorem allowed_iff (R : d.Region) :
    allowed hc hx C M ht en Computed R ↔ allowed hc hx C M ht en Original R := by
  unfold allowed
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact forall_congr' fun hr => and_congr_right fun he => by
    rw [offered_eq C M en m ok hr he]

include ok in
theorem enable_eq :
    enable hc hx C M ht en Computed = enable hc hx C M ht en Original := by
  funext K D
  apply propext
  exact exists_congr fun R => and_congr Iff.rfl (allowed_iff C M hc ht en m ok R)

include ok in
theorem pick_eq : pick hc hx C M ht en Computed = pick hc hx C M ht en Original := by
  funext K R i j
  exact propext (and_congr (allowed_iff C M hc ht en m ok R) Iff.rfl)

include ok in
theorem activated_coverage {z : ℝ} (hz : 0 ≤ z) :
    procKeep x 𝕣 (WallAudit.wall (T:=K₀) 𝕟 C 𝔼 M hc ht 𝕣 Computed) z =
      procKeep x 𝕣 (Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
        (enable hc hx C M ht en Original) (pairOnCut (T:=K₀) 𝕟 C M hc ht)
        (pick hc hx C M ht en Original)) z := by
  rw [audit_retention hc hx C M ht en Computed z hz,enable_eq C M hc ht en m ok,
    pick_eq C M hc ht en m ok]

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.activated_coverage
