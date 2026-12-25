import Reservations.ProposalTodayHigh
import Reservations.ProposalTodayCredit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Incoming targets of the low site requests

The small and large ends of every low site use the assigned table.
Only requests carrying supplementary directions can exceed the
advertised target limit of 0.845.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access
open Exterior.Proposals.Small.Survivor (target assigned premium)
set_option maxHeartbeats 4700000
set_option maxRecDepth 9200
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w
local notation "B" => supplement L rx

theorem low_column {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ))
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    ∃ j : ℚ, Grid.excess x U = (j:ℝ) ∧
      rateMap (L:=L) (bonusRate L rx) U = (Sites.Low.assignedCoeff j:ℝ) := by
  rw [rateMap_eq _ i hu,HeadPole.child_excess_eq (L.site i) (L.removal_parent i hu)]
  have hn : ¬ highSingle L i := fun h => hz.not_ge (Incidence.paperPolicy.ordered'.trans h.1)
  rw [bonusRate,ite_eq_right hn,ite_eq_left hz]
  split
  next h =>
    subst U
    exact ⟨exactSmall L rx i,(smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm,rfl⟩
  next h =>
    have he : U = largerEnd L i := by
      have hp : U = (L.step i).U ∨ U = (L.step i).V :=
        (mem_insert.mp hu).imp_right mem_singleton.mp
      unfold largerEnd
      unfold smallerEnd at h
      split <;> split at h <;> tauto
    rw [he]
    exact ⟨exactLarge L rx i,(largerEnd_spec L i).2.trans (exactLarge_cast L rx i).symm,rfl⟩

theorem assigned_target_floor {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ))
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) (m : ℝ) :
    min m 0.845 ≤ Exterior.Proposals.Small.Survivor.target (Grid.excess x U) (rateMap (L:=L) (bonusRate L rx) U) m := by
  obtain ⟨j,he,hb⟩ := low_column L rx hz hu
  rw [he,hb,Exterior.Proposals.Small.Survivor.target]
  split
  · exact le_rfl
  next h =>
    have hn : ¬premium j (Sites.Low.assignedCoeff j) := by
      rintro ⟨v,hv,hp⟩
      have he' : j = v := Rat.cast_injective (α:=ℝ) hv
      subst v
      exact h ⟨j,rfl,hp,rfl⟩
    rw [ite_eq_right hn]
    exact min_le_left _ _

theorem low_request (p : Fin L.m → ℝ) (t l w : Fin L.m → ℝ)
    (hq : LowDirections L rx q) {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ))
    (full : (L.localPlan (L.site i)).Full)
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    (fundedRequests L p q t l w).extraAt ((B).pair rx) (B).inc U ≤
      0.845 + ((B).inc i U + (B).mate i U) := by
  let Z := fundedRequests L p q t l w
  obtain ⟨_,hq₀,hq₁⟩ := low_fixed_at L rx full hz (((hq i).2 hz).1 U hu)
  have h₁ : Z.incoming i U ≤ 0.845 := by
    have hh := (Z.incoming_bounds i U).2
    have eq : Z.pool i U = q i U := low_pool_eq p q t l w hz U
    rw [eq,max_eq_right hq₀] at hh
    have hf : (f:ℝ) ≤ (L.trial i).z := (L.valid i).2.2.2
    linarith only [hh,hq₁,hf,show (0.155:ℝ) ≤ f by norm_num [f]]
  have hp : 0 ≤ (B).inc i U := (freeOutput_bounds L i U).1
  have hm := (supplement_bound L rx i U).1
  have hh : ¬highSingle L i := fun h => hz.not_ge (Incidence.paperPolicy.ordered'.trans h.1)
  have eq : (B).pair rx i U = (B).mate i U := by
    rw [ExtraAttachments.pair,pairPortion,ite_eq_right (fun h => hh h.1.1),zero_add]
  change Z.extraAt ((B).pair rx) (B).inc U ≤ _
  rw [Z.extraAt_eq _ _ i hu,extraIncoming,eq]
  split_ifs <;> linarith only [h₁,hp,hm]

end Reservations.Assembly
#print axioms Reservations.Assembly.low_request
#print axioms Reservations.Assembly.assigned_target_floor
