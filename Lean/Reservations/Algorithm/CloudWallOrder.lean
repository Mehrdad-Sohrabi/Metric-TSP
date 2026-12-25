import CloudWallEarly
import CloudFlexWalkRecords
import Reservations.PairPositive
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Summation over exactly one copy of each step in the same region -/
namespace Reservations.Paper.Due
open TSPGap Finset RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Laminar Assembly Assembly.Discount.Cutoff Bands Bands.Schedules Early
open Flex Flex.Measure Cable SmallCut MetricTSP
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9300

def localStep (g a : Evaluation) := listedIn g.1.1.1 g.2.2.1 a.2.1.1.1
def sameRegion (G : List Evaluation) (g : Evaluation) := G.filter (localStep g)
def before (a b : Evaluation) :=
  !(sees (liveAt a.2.1) fun U => !(listedIn a.1.1.1 b.2.1.2.1 U))

def previous (G : List Evaluation) (g : Evaluation) (A : Cell) :=
  ((sameRegion G g).map fun b => if before g b then weight b A else 0).sum

noncomputable section
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i j : Fin L.m} {g a b : Evaluation} {G : List Evaluation}

structure Ordered (L : d.Schedules hx) (G : List Evaluation) : Prop where
  covers : ∃ m : Fin L.m → Evaluation, G = (List.finRange L.m).map m ∧ ∀ i, Snapshot L i (m i)

theorem localStep_iff (h : Snapshot L i g) (s : Snapshot L j a) :
    localStep g a = true ↔ L.site j = L.site i := by
  rw [localStep,h.size,listedIn_iff,← reads_iff,s.atStep.first]
  change L.U j ∈ (g.2.2.1.map (members (n+1))).toFinset ↔ _
  rw [h.children]
  exact ⟨fun u => Grid.child_unique (L.U_mem j) u,fun e => e ▸ L.U_mem j⟩

theorem before_iff (h : Snapshot L i a) (s : Snapshot L j b) :
    before a b = true ↔ (L.step i).live ⊆ (L.step j).rest := by
  simp only [before,h.size,Bool.not_eq_true',← Bool.not_eq_true,sees_iff,not_exists,
    not_and,not_not]
  simp only [listedIn_iff]
  rw [← h.atStep.liveAt_eq (L.avail i),← s.atStep.rest]
  simp only [subset_iff,List.mem_toFinset,List.mem_map]
  constructor
  · rintro f U ⟨A,ha,rfl⟩
    exact f A ha
  exact fun f A ha => f ⟨A,ha,rfl⟩

theorem region_sum (h : Snapshot L i g) (ord : Ordered L G)
    (cost : Evaluation → ℚ) (f : Region.Step (n+1) → ℝ)
    (eq : ∀ j, L.site j = L.site i → ∀ a, Snapshot L j a → (cost a:ℝ) = f (L.step j)) :
    (((sameRegion G g).map cost).sum:ℝ) = ∑ s ∈ (L.localPlan (L.site i)).steps, f s := by
  obtain ⟨m,rfl,ok⟩ := ord.covers
  have hz : (∑ j, if L.site j = L.site i then f (L.step j) else 0) =
      ∑ s ∈ (L.localPlan (L.site i)).steps, f s := by
    rw [L.by_region (fun R s => if R = L.site i then f s else 0)]
    rw [sum_eq_single (L.site i)]
    · simp
    · intro R _ ne
      simp [ne]
    · simp
  rw [← hz,← List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  unfold sameRegion
  rw [rat_sum,List.filter_map,List.map_map,List.map_map]
  induction List.finRange L.m with
  | nil => simp
  | cons j js ih =>
    by_cases hk : L.site j = L.site i
    · simp only [List.filter_cons,List.map_cons,Function.comp_apply,localStep_iff h (ok j),hk,
        ite_true,List.sum_cons,eq j hk _ (ok j),ih]
    · simp only [List.filter_cons,List.map_cons,Function.comp_apply,localStep_iff h (ok j),hk,
        ite_false,List.sum_cons,zero_add,ih]

theorem previous_eq (h : Snapshot L i g) (ord : Ordered L G) (A : Cell) :
    (previous G g A:ℝ) = (L.localPlan (L.site i)).prior (L.step i) (members (n+1) A) := by
  unfold previous Region.Schedule.prior
  apply region_sum h ord
  intro j eq b hb
  rw [apply_ite ((↑) : ℚ → ℝ),Rat.cast_zero,Valid.weight_eq hb,eq]
  simp only [before_iff h hb]
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.previous_eq
