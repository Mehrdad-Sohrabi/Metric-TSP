import CloudWallProgramInputTime
import CloudWallSelectedTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Simulate a common real threshold at every active site by one rational trial. -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff Flex Flex.Measure
open Cable Cable.OldRows Manuscript.Sparse.Shore
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2100000
set_option maxRecDepth 10900

def shifts (a : OldRows.Program) :=
  thresholds a.1.1.2.1 ((arranged a.2).map fun g => g.1.2)

section
attribute [local irreducible] encPair encList encRat encNat encUnary encBool arranged thresholds

theorem shifts_poly : ComputableInPolyTime shifts OldRows.programCode SmallCut.ratListEnc := by
  have p := id' (encIn:=OldRows.programCode)
  have g := id' (encIn:=evaluationCode)
  exact thresholds_poly.comp (p.fst'.fst'.snd'.fst'.prod
    ((ComputableInPolyTime.map g.fst'.snd').comp (arranged_poly.comp p.snd')))
end

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {a : OldRows.Program} (ok : Good W a) {rx : RationalData x}
  {h : ℝ} {r : ℚ} {p : ℚ} {s : Sample} {i : Fin L.m} {j : ℤ}
include ok
theorem shifts_spec (rx : RationalData x) (hh : h ∈ Set.Ioc 0 0.07204) :
    ∃ r ∈ shifts a, Simulates d (Assembly.Discount.levels L rx) h r := by
  refine thresholds_spec ok.cost ?_ hh
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  have ord : Ordered L (arranged a.2) := ⟨ok.table.arranged⟩
  obtain ⟨g,hg,v⟩ := ord.summaries.2 i
  exact ⟨_,List.mem_map_of_mem hg,v.ctx.level⟩

theorem simulated_prefix (hh : h ∈ Set.Ioc 0 0.07204)
    (sim : Simulates d (Assembly.Discount.levels L rx) h r)
    (level : (L.site i).level = j) (mem : j ∈ Assembly.Discount.levels L rx)
    (rate : (p:ℝ) = d.s j) (f : At W (OldRows.code L) i s) :
    Records (L.lowPrefix (ceiling d j h))
      (OldRows.lower a.1.1 (sequence a.2) s (limit p r)) := by
  subst j
  obtain ⟨⟨⟨m,cs,xs⟩,es⟩,src⟩ := a
  have sz : m = n+1 := ok.count
  subst m
  have cost : edgeVec (n+1) cs = c := ok.cost
  intro u w
  have valid : (u.val,w.val) ∈ Receipt.pairs (List.range (n+1)) (List.range (n+1)) := by
    simp [Receipt.pairs]
    exact ⟨Nat.le_of_lt_succ u.isLt,Nat.le_of_lt_succ w.isLt⟩
  have label : Names s(u,w) (u.val,w.val) := ⟨u,w,rfl,rfl⟩
  dsimp only
  rw [OldRows.lower,List.mem_filter,and_iff_right valid,opens,Bool.and_eq_true,
    Bool.and_eq_true,ok.table.listing.clearance f u w,Receipt.quote_value label,decide_eq_true_eq,
    ← Rat.cast_lt (K:=ℝ),Market.vector_cast,cost,← (sim _ mem p rate _).1,
    prefix_iff (window _ _ hh)]
  simp [TSPGap.edgeFinset,Fin.ext_iff]
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.shifts_spec
#print axioms Reservations.Paper.Due.simulated_prefix
#print axioms Reservations.Paper.Due.shifts_poly
