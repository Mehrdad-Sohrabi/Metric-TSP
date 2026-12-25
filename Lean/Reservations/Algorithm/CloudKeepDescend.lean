import CloudKeepMarket
import CloudFlexBOptimize
import Reservations.PathSearchReady
import Reservations.PairKruskal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing the descendant surcharge from the schedule

Every lower region contributes its scale for each ordinary child
containing either endpoint. A child containing both is charged once.
-/
namespace Reservations.Paper.Basis.ScanPrice
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Grid Grid.PriceFamily
open Bands Region.Schedule SmallCut MetricTSP Flex Flex.Measure
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

def extractLower (H : History) : ℚ × Cells :=
  (H.1.1.2,distinctCells H.1.1.1.1 (H.1.2.filter (ordinary H)))

def lower (z : Environment) (b : Cluster) := extractLower (history z b)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {R Q : d.Region} {cs xs : List ℚ} {s : ℚ}
    {F : Cells} {P : List Location} {K : Cells} {b : Cluster} {G : List Evaluation}
    {M : Ledger}

local notation "z" => (((n+1,cs,xs),K),locations G)
local notation "H₀" => ((((n+1,cs,xs),s),F),P)

structure Sources (L : d.Schedules hx) (cs xs : List ℚ) (K : Cells) (G : List Evaluation) : Prop where
  status : Summaries L G
  metric : edgeVec (n+1) cs = c
  solution : edgeVec (n+1) xs = x
  removals : ∀ U, (∃ D ∈ K, members (n+1) D = U) ↔ U ∈ L.removals

theorem Sources.final (src : Sources L cs xs K G) (hb : ClusterFor R b) :
    reads (n+1) (b.2.2.filter (omitListed (n+1) K)) = (L.localPlan R).final := by
  ext U
  rw [reads,omitListed_spec,src.removals,hb.child]
  constructor
  · exact fun h => Classical.byContradiction fun bad => h.2 (L.removed_of_not_final h.1 bad)
  exact fun h => ⟨(L.localPlan _).final_sub h,L.final_not_removed h⟩

def LowerFor (L : d.Schedules hx) (R : d.Region) (a : ℚ × Cells) : Prop :=
  (a.1:ℝ) = R.price ∧ (a.2.map (members (n+1))).Nodup ∧
    (a.2.map (members (n+1))).toFinset = (L.localPlan R).ordinary

theorem lower_spec (h : Context R cs xs s) (hf : reads (n+1) F = (L.localPlan R).final)
    (hp : StepsFor (L.localPlan R) P) :
    LowerFor L R (extractLower H₀) := by
  have u := distinct_spec (n+1) (F.filter (ordinary H₀)) [] (by simp)
  refine ⟨h.level,u.1,?_⟩
  ext W
  simp only [extractLower,distinctCells,List.mem_toFinset,u.2,List.map_nil,List.not_mem_nil,
    or_false,List.mem_map,List.mem_filter,ordinary_test h hf hp]
  constructor
  · exact fun ⟨_,⟨_,hit⟩,eq⟩ => eq ▸ hit
  intro hw
  obtain ⟨a,ha,rfl⟩ := reads_iff.mp (hf.symm ▸ (L.localPlan R).ordinary_final hw)
  exact ⟨a,⟨ha,hw⟩,rfl⟩

theorem Sources.lower_for (src : Sources L cs xs K G) (hb : ClusterFor R b) :
    LowerFor L R (lower z b) :=
  lower_spec ⟨src.metric,src.solution,hb.price⟩ (src.final hb) (src.status.records hb.child)

theorem LowerFor.entry {a : ℚ × Cells} (h : LowerFor L Q a)
    (s : ℚ) (hs : (s:ℝ) = R.price) (i j : Fin (n+1)) :
    (lowerGroup s (i.val,j.val) a : ℝ) =
      ∑ W ∈ (L.localPlan Q).ordinary,
        if Q.level < R.level ∧ ∃ u ∈ s(i,j), u ∈ W then Q.price else 0 := by
  have cmp : a.1 < s ↔ Q.level < R.level := by
    rw [← Rat.cast_lt (K:=ℝ),h.1,hs]
    exact d.strict_price.lt_iff_lt
  rw [lowerGroup]
  by_cases lt : Q.level < R.level
  · rw [ite_eq_left (cmp.mpr lt),rat_sum,← h.2.2,List.sum_toFinset _ h.2.1,List.map_map,List.map_map]
    refine congrArg List.sum (List.map_congr_left fun W _ => ?_)
    change (lowerOne a.1 (i.val,j.val) W:ℝ) = _
    rw [lowerOne,apply_ite ((↑) : ℚ → ℝ),Rat.cast_zero,h.1]
    exact if_congr (by
      simp only [Bool.or_eq_true,List.contains_iff_mem,← mem_members (i:=i),← mem_members (i:=j),
        Sym2.mem_iff,lt,true_and]
      constructor
      · exact fun hh => hh.elim (fun hi => ⟨i,.inl rfl,hi⟩) (fun hj => ⟨j,.inr rfl,hj⟩)
      rintro ⟨a,rfl|rfl,ha⟩
      · exact .inl ha
      exact .inr ha) rfl rfl
  simp [lt,mt cmp.mp lt]

theorem surcharge_ledger {I : List d.Region} (src : Sources L cs xs K G)
    (f : d.Region → Cluster) (nd : I.Nodup) (all : I.toFinset = univ)
    (ok : ∀ R, ClusterFor R (f R)) (R : d.Region) :
    LedgerFor (L.quoted (paperChords L) R) (f R).1 ((I.map f).map (lower z)) := by
  intro i j
  change (retained (f R).1 _ (i.val,j.val) : ℝ) =
    (Column.B:ℝ) * L.belowCharge R s(i,j)
  rw [retained,Rat.cast_mul,Rat.cast_div,(ok R).price,rat_sum,Bands.Schedules.belowCharge,
    Bands.Schedules.descending]
  congr 2
  rw [← all,List.sum_toFinset _ nd,List.map_map,List.map_map,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun Q _ =>
    (src.lower_for (ok Q)).entry _ (ok R).price i j)

theorem information (src : Sources L cs xs K G) (hb : ClusterFor R b)
    (hM : LedgerFor (L.quoted (paperChords L) R) b.1 M) :
    ∃ σ, Info (L.quoted (paperChords L) R) (history z b) M σ := by
  obtain ⟨σ,h⟩ := obtain_reading (cs:=cs) (xs:=xs) (s:=b.1)
    (P:=Measure.records (n+1) b.2.2 (locations G)) (src.final hb)
  exact ⟨σ,h,⟨src.metric,src.solution,hb.price⟩,src.final hb,src.status.records hb.child,hM,rfl⟩

end
end Reservations.Paper.Basis.ScanPrice
#print axioms Reservations.Paper.Basis.ScanPrice.surcharge_ledger
