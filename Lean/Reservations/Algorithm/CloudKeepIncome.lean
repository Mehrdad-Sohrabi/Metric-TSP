import CloudKeepPolicy
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Correctness of the local incoming and source flags -/
noncomputable section
namespace Reservations.Paper.Flex.Sign
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule
open SmallCut
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {rx : RationalData x} {Z : SiteRequests L} {i : Fin L.m}
  {a : Site}

private theorem pos_ite (P : Prop) [Decidable P] (r : ℝ) :
    0 < (if P then r else 0) ↔ P ∧ 0 < r := by
  split <;> simp_all

private theorem pos_sum {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 < r+s ↔ 0 < r ∨ 0 < s := by
  constructor
  · contrapose!
    exact fun h => add_nonpos h.1 h.2
  exact Or.rec (fun h => add_pos_of_pos_of_nonneg h hs) (fun h => add_pos_of_nonneg_of_pos hr h)

theorem corner_choice (L : d.Schedules hx) (i : Fin L.m) (b : Bool) :
    corner L i b = L.U i ↔ b = false := by
  change corner L i b = corner L i false ↔ _
  exact (corner_inj L i).eq_iff

theorem corner_choice' (L : d.Schedules hx) (i : Fin L.m) (b : Bool) :
    corner L i b = L.V i ↔ b = true := by
  change corner L i b = corner L i true ↔ _
  exact (corner_inj L i).eq_iff

local notation "A" => Cheap.plan L rx
local notation "E" => corner L i
local notation "r₀" => Fin.last n

namespace Describes
variable (h : Describes rx Z i a)
include h

theorem assigned_iff (b : Bool) : (datum a b).2.2.1 = false ↔ unassigned L i (E b) := by
  rw [(h.side b).assignment]
  rfl

theorem excess_le (b : Bool) (q : ℚ) :
    (datum a b).2.1.1 ≤ q ↔ cutSum x (E b) - 2 ≤ q := by
  rw [(h.side b).excess,← Rat.cast_le (K:=ℝ),exactExcess_cast]

theorem available_iff (b : Bool) :
    available a b = true ↔ 0 < freeOutput L i (E b) := by
  have hm : (datum a b).2.1.2 ≤ Column.theta ↔ missingAt L i (E b) ≤ (Column.theta:ℝ) := by
    rw [← Rat.cast_le (K:=ℝ),(h.side b).missing]
  simp only [available,Bool.and_eq_true,h.low_iff,h.principal,Bool.not_eq_true',
    h.assigned_iff,decide_eq_true_eq,h.excess_le,hm,(h.side b).offer,
    freeOutput,pos_ite,eligibleEnd,needy,corner_mem,true_and,and_assoc]
  constructor
  · rintro ⟨w,p,u,x,y,v⟩
    refine ⟨w,p,u,x,y,v,?_⟩
    have g : (fH:ℝ) + (Column.theta:ℝ) < 1 := by norm_num [fH,Column.theta]
    linarith only [g,y]
  exact fun ⟨w,p,u,x,y,v,_⟩ => ⟨w,p,u,x,y,v⟩

theorem open_iff (b : Bool) :
    openEnd a b = true ↔ unassigned L i (E b) ∧ freeOutput L i (E b) = 0 := by
  rw [openEnd,Bool.and_eq_true,Bool.not_eq_true',h.assigned_iff,Bool.not_eq_true',
    ← Bool.not_eq_true,h.available_iff,not_lt]
  exact and_congr_right fun _ => ⟨fun h => le_antisymm h (freeOutput_bounds L i _).1,fun h => h.le⟩

theorem keep_iff : (openEnd a false || openEnd a true) = true ↔ keepMate L i := by
  rw [Bool.or_eq_true,h.open_iff,h.open_iff,keepMate]
  constructor
  · rintro (e|e)
    · exact ⟨_,corner_mem L i false,e⟩
    exact ⟨_,corner_mem L i true,e⟩
  rintro ⟨U,hU,e⟩
  rcases mem_insert.mp hU with rfl|hU
  · exact Or.inl e
  obtain rfl := mem_singleton.mp hU
  exact Or.inr e

theorem spare_iff : spare a = true ↔ 0 < mateMass L i := by
  have hU : missingAt L i (L.U i) = shortLoss L i := by simp [missingAt]
  rw [spare,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Rat.cast_zero,Rat.cast_sub,
    Rat.cast_sub,Rat.cast_one,h.rate,exactRate_cast,h.left.missing,hU,
    mateMass,lt_max_iff,lt_self_iff_false,false_or]

theorem mate_iff (b : Bool) : mate a b = true ↔ 0 < (A).mate i (E b) := by
  change _ ↔ 0 < if mateEligible L i rx (E b) then mateMass L i else 0
  rw [pos_ite]
  simp only [mate,Bool.and_eq_true,h.keep_iff,Bool.or_eq_true,h.low_iff,
    decide_eq_true_eq,h.excess_le,h.mixed_eq,Bool.not_eq_true',h.assigned_iff,
    h.spare_iff,mateEligible,corner_mem,true_and,and_assoc]

theorem piece_iff (b : Bool) : piece a b = true ↔ 0 < Z.incoming i (E b) := by
  have small' : b = small a ↔ E b = smallerEnd L i := by
    rw [← h.small_eq.1,(corner_inj L i).eq_iff]
  have z : a.2.1.1 < k0 ↔ (L.trial i).z < (k0:ℝ) := by
    rw [h.rate,← Rat.cast_lt (K:=ℝ),exactRate_cast]
  simp only [piece,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,h.excess_le,z,
    h.high_iff,beq_iff_eq,small',(h.side b).pool,incoming,pos_ite,
    lt_max_iff,lt_self_iff_false,false_or]

theorem enabled_iff (b : Bool) : enabled a b = true ↔ (A).en rx i (E b) := by
  have large' : b = !(small a) ↔ E b = largerEnd L i := by
    rw [← h.small_eq.2,(corner_inj L i).eq_iff]
  rw [enabled,Bool.or_eq_true,Bool.and_eq_true,h.upper_iff,beq_iff_eq,
    large',h.mate_iff,ExtraAttachments.en,Assembly.enabled,corner_choice,corner_choice']
  cases b <;> simp [corner]

theorem grant_iff (b : Bool) : grant a b = true ↔ 0 < (A).pair rx i (E b) := by
  have small' : b = small a ↔ E b = smallerEnd L i := by
    rw [← h.small_eq.1,(corner_inj L i).eq_iff]
  have h₁ : 0 ≤ pairPortion L rx i (E b) := ite_nonneg (le_max_left _ _) le_rfl
  have h₂ : 0 ≤ (A).mate i (E b) := ite_nonneg (le_max_left _ _) le_rfl
  rw [grant,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,h.upper_iff,beq_iff_eq,
    small',h.spare_iff,h.mate_iff,ExtraAttachments.pair,pos_sum h₁ h₂,pairPortion,pos_ite]
  rfl

theorem positive_iff (b : Bool) :
    positive (r₀).val a b = true ↔ 0 < Z.extraIncoming ((A).pair rx) (A).inc i (E b) := by
  have h₁ : 0 ≤ Z.incoming i (E b) := ite_nonneg (le_max_left _ _) le_rfl
  have h₂ : 0 ≤ (A).inc i (E b) := (freeOutput_bounds L i _).1
  have h₃ : 0 ≤ (A).pair rx i (E b) :=
    add_nonneg (ite_nonneg (le_max_left _ _) le_rfl) (ite_nonneg (le_max_left _ _) le_rfl)
  have h₄ : 0 ≤ if pairCleared L i then (0:ℝ) else (A).pair rx i (E b) := ite_nonneg le_rfl h₃
  rw [positive,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,
    ← mem_members (i:=r₀),(h.side b).member,Bool.or_eq_true,Bool.or_eq_true,
    h.piece_iff,h.available_iff,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    clear,Bool.or_eq_true,List.contains_iff_mem,List.contains_iff_mem,
    ← mem_members (i:=r₀),← mem_members (i:=r₀),h.left.member,h.right.member,h.grant_iff,
    extraIncoming,← ite_not,pos_ite,pos_sum (add_nonneg h₁ h₂) h₄,pos_sum h₁ h₂,
    ← ite_not (pairCleared L i),pos_ite]
  rfl

end Describes
end Reservations.Paper.Flex.Sign
#print axioms Reservations.Paper.Flex.Sign.Describes.positive_iff
