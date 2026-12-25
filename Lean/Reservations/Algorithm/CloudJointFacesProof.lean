import CloudJointFacesPlan
import CloudJointFacesTime
import Reservations.CloudKruskalBridgeSide
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The direction set used to price a bridge comes from the edge tables -/
noncomputable section
namespace Reservations.Paper.Cable.Pins
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly Discount.Cutoff
open Manuscript.Sparse.Shore
set_option maxHeartbeats 1250000
set_option maxRecDepth 9800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {code : ℤ ↪ ℕ} {F : Finset (Fin L.m)}
  {b : Bundle} {h : ℝ} {p : Fin B.sites.card → Occupied}

theorem right_deficit {i : Fin L.m} {w : Contact} {C : City}
    (raw : Raw L i (L.V i) w) (pr : Side (L.C i) C) :
    (deficit w C:ℝ) = partnerDeficit L i := by
  rw [deficit_eq raw (mem_insert_of_mem (mem_singleton_self _)) pr (L.principal_disjoint_V i)]
  have px := sum_sdiff (f:=x) (Rotation.final_subset L i)
  rw [partnerDeficit,←L.principal_massW i]
  exact eq_sub_of_add_eq px

theorem Data.bridge_flags (ok : Data B code h F b p) :
    Data B code h (univ.filter (bridge_side L)) (install moveRight b) (adjust moveRight ∘ p) := by
  apply ok.with_flags
  intro j
  have spec := ok.ports j
  have a := L.principal_disjoint_U (B.pick j)
  have d := L.principal_disjoint_V (B.pick j)
  have left : L.U (B.pick j) ∈ (L.step (B.pick j)).ends := mem_insert_self ..
  have right : L.V (B.pick j) ∈ (L.step (B.pick j)).ends :=
    mem_insert_of_mem (mem_singleton_self _)
  simp only [moveRight,mem_filter,mem_univ,true_and,Bool.and_eq_true,
    Bool.not_eq_true',←Bool.not_eq_true,Bool.or_eq_true,
    survived_iff spec.left left spec.principal a,survived_iff spec.right right spec.principal d,
    decide_eq_true_eq,bridge_side]
  rw [←Rat.cast_le (K:=ℝ),right_deficit spec.right spec.principal,
    deficit_eq spec.left left spec.principal a]
  rfl
end Reservations.Paper.Cable.Pins
#print axioms Reservations.Paper.Cable.Pins.Data.bridge_flags
