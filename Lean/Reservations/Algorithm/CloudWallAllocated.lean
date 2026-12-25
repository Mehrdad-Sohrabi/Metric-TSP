import CloudWallOrder
import CloudKeepMargins
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact incident allocations from the scheduled snapshots -/
namespace Reservations.Paper.Due
open TSPGap Finset RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Assembly.Discount.Cutoff Bands Bands.Schedules Early
open Flex Flex.Measure Cable SmallCut MetricTSP
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 9300

def outsideRegion (g : Evaluation) :=
  (List.range g.1.1.1).filter fun w => !(g.2.2.1.flatten.contains w)

def top (g : Evaluation) :=
  up g.1 g.2.2.1 g.2.1.1.1 + up g.1 g.2.2.1 g.2.1.1.2 - above g.1 g.2.1.1

def room (g : Evaluation) (A : Cell) :=
  pair g.1.1 (A,outsideRegion g) + up g.1 g.2.2.1 A - above g.1 g.2.1.1

def required (g : Evaluation) := if primary g.1 g.2.1 then chargeB g else 0

def fraction (G : List Evaluation) (g : Evaluation) (A : Cell) :=
  max 0 (required g - room g A) / previous G g A

def transfer (G : List Evaluation) (g a : Evaluation) (A : Cell) :=
  if before a g then fraction G a A * weight g A else 0

def allocated (G : List Evaluation) (g : Evaluation) :=
  ((sameRegion G g).map fun a =>
    transfer G g a a.2.1.1.1 + transfer G g a a.2.1.1.2).sum

def shortage (g : Evaluation) :=
  2 * (1 + trialRate g) + excess g g.2.1.1.1 + excess g g.2.1.1.2 -
    ((distinctCells g.1.1.1 g.2.2.2).map (weight g)).sum

noncomputable section
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i j : Fin L.m} {g a : Evaluation} {G : List Evaluation}
    {A : Cell}
namespace Valid
variable (h : Snapshot L i g)
include h

theorem rate : g.1 = ((n+1,g.1.1.2.1,g.1.1.2.2),g.1.2) :=
  congrArg (fun m => ((m,g.1.1.2),g.1.2)) h.size

theorem main_iff : primary g.1 g.2.1 = true ↔ L.Principal i := by
  rw [rate h]
  exact h.ctx.primary_iff (L.avail i) h.atStep

theorem outer : members (n+1) (outsideRegion g) = (L.site i).Pᶜ := by
  ext w
  simp only [outsideRegion,h.size,mem_members,List.mem_filter,List.mem_range,w.isLt,true_and,
    Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,List.mem_flatten,mem_compl]
  apply not_congr
  constructor
  · rintro ⟨D,hd,hw⟩
    have child : members (n+1) D ∈ (L.site i).children := by
      rw [← h.children,List.mem_toFinset]
      exact List.mem_map_of_mem hd
    exact ((L.site i).mem_children.mp child).2 (mem_members.mpr hw)
  intro hP
  obtain ⟨V,hv,hw⟩ := (L.site i).children_cover hP
  rw [← h.children,List.mem_toFinset,List.mem_map] at hv
  obtain ⟨D,hd,rfl⟩ := hv
  exact ⟨D,hd,mem_members.mp hw⟩

theorem upper (ha : members (n+1) A ∈ (L.site i).children) :
    (up g.1 g.2.2.1 A:ℝ) = (L.site i).up (members (n+1) A) := by
  rw [rate h]
  exact h.ctx.up_eq h.children ha

theorem left : members (n+1) g.2.1.1.1 ∈ (L.site i).children := by
  rw [h.atStep.first]; exact L.U_mem i

theorem right : members (n+1) g.2.1.1.2 ∈ (L.site i).children := by
  rw [h.atStep.second]; exact L.V_mem i

theorem overhead : (above g.1 g.2.1.1:ℝ) =
    (L.site i).above (L.step i).U (L.step i).V := by
  rw [rate h,h.ctx.above_eq g.2.1.1 (left h) (right h),h.atStep.first,h.atStep.second]

theorem top_eq : (top g:ℝ) = Region.Schedule.high (L.site i) (L.step i) := by
  rw [top,Rat.cast_sub,Rat.cast_add,upper h (left h),upper h (right h),overhead h,
    h.atStep.first,h.atStep.second]
  rfl

theorem room_eq (ha : members (n+1) A ∈ (L.site i).children) :
    (room g A:ℝ) = Region.Schedule.liquid (L.site i) (L.step i) (members (n+1) A) := by
  have hd : Disjoint (members (n+1) A) (members (n+1) (outsideRegion g)) := by
    rw [outer h]
    exact disjoint_compl_right.mono_left ((L.site i).mem_children.mp ha).2
  rw [room,Rat.cast_sub,Rat.cast_add,upper h ha,overhead h,h.pair_eq' (A,outsideRegion g) hd,outer h]
  rfl

theorem required_eq : (required g:ℝ) = Region.Schedule.need (L.site i) (L.step i) := by
  rw [required,apply_ite ((↑) : ℚ → ℝ),Rat.cast_zero,h.b_eq,Region.Schedule.need]
  exact if_congr (main_iff h) rfl rfl

theorem fraction_eq (ord : Ordered L G) (ha : members (n+1) A ∈ (L.site i).children) :
    (fraction G g A:ℝ) = (L.localPlan (L.site i)).fraction (L.step i) (members (n+1) A) := by
  unfold fraction
  push_cast
  rw [required_eq h,room_eq h ha,previous_eq h ord]
  rfl

theorem transfer_eq (ord : Ordered L G) (s : Snapshot L j a) (eq : L.site j = L.site i)
    (ha : members (n+1) A ∈ (L.site j).children) :
    (transfer G g a A:ℝ) =
      (L.localPlan (L.site i)).part (L.step j) (L.step i) (members (n+1) A) := by
  rw [transfer,apply_ite ((↑) : ℚ → ℝ),Rat.cast_zero,Rat.cast_mul,
    weight_eq h,fraction_eq s ord ha,eq,Region.Schedule.part]
  exact if_congr (before_iff s h) rfl rfl

theorem allocated_eq (ord : Ordered L G) :
    (allocated G g:ℝ) = (L.localPlan (L.site i)).allocated (L.step i) := by
  unfold allocated Region.Schedule.allocated
  apply region_sum h ord
  intro j eq a s
  rw [Rat.cast_add,transfer_eq h ord s eq (left s),transfer_eq h ord s eq (right s),
    s.atStep.first,s.atStep.second]

theorem shortage_eq (hp : L.Principal i) :
    (shortage g:ℝ) = (L.localPlan (L.site i)).deficit (L.step i) := by
  change (L.step i).increase (L.site i) = 0 at hp
  have sum := distinct_sums g.2.2.2 h.final (weight g) ((L.site i).load (L.step i))
    (fun U _ => weight_eq h U)
  rw [shortage,Rat.cast_sub,Rat.cast_add,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_add,
    Rat.cast_one,h.trialRate_eq,h.excess_eq,h.excess_eq,h.atStep.first,h.atStep.second,h.size,
    sum,Region.Schedule.deficit,ite_eq_left hp,mul_zero,add_zero]
  rfl
end Valid
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Valid.allocated_eq
#print axioms Reservations.Paper.Due.Valid.shortage_eq
