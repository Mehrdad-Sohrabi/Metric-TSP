import CloudFlexStaticPreTime
import CloudKeepEvaluationTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Ordinary and marker data from scheduled steps and their three labels -/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex Flex.Measure SmallCut
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500

abbrev Sheet := Sample × Cells

def sheet (g : Evaluation) (id : Index) (e : Keys) : Sheet :=
  (((id,Column.mu * g.1.2,primary g.1 g.2.1),
    (g.2.1.1,g.2.1.2.1.flatten,g.2.1.2.2.flatten),e),g.2.2.2)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {i : Fin L.m} {g : Evaluation} {e : Keys} {id : Index}

theorem side_of_members {U : Piece (n+1)} {D : Cell} (h : SmallCut.members (n+1) D = U) :
    Side U D := by
  intro j
  rw [← h,mem_members]

theorem rest_flatten (h : Snapshot L i g) : SmallCut.members (n+1) g.2.1.2.1.flatten = L.rest i := by
  ext u
  rw [Bands.Schedules.rest,← h.atStep.rest]
  simp only [mem_members,List.mem_flatten,mem_biUnion,List.mem_toFinset,List.mem_map,id_eq]
  constructor
  · rintro ⟨U,hU,hu⟩
    exact ⟨_,⟨U,hU,rfl⟩,mem_members.mpr hu⟩
  rintro ⟨_,⟨U,hU,rfl⟩,hu⟩
  exact ⟨U,hU,mem_members.mp hu⟩

theorem sheet_spec (h : Snapshot L i g) (rank : id.1 = i.val)
    (level : id.2 = code (L.site i).level)
    (u : Names (W.plan.a i) e.1) (v : Names (W.plan.b i) e.2.1)
    (w : Names (W.plan.alt i) e.2.2) :
    At W code i (sheet g id e).1 ∧
      ((sheet g id e).2.map (SmallCut.members (n+1))).toFinset = (L.localPlan (L.site i)).final := by
  refine ⟨⟨rank,level,?_,?_,side_of_members h.atStep.first,side_of_members h.atStep.second,
    side_of_members (rest_flatten h),side_of_members h.flatten,u,v,w⟩,h.final⟩
  · change ((Column.mu * g.1.2 : ℚ) : ℝ) = L.topPrice i
    rw [Rat.cast_mul,h.ctx.level,topPrice,d.upper]
    rfl
  change primary ((g.1.1.1,g.1.1.2.1,g.1.1.2.2),g.1.2) g.2.1 = true ↔ L.Principal i
  rw [h.size]
  exact h.ctx.primary_iff (L.avail i) h.atStep

end

abbrev sheetCode := encPair sampleCode nodesCode
abbrev idKeysCode := encPair indexCode keysCode
abbrev writeCode := encPair evaluationCode idKeysCode

section
attribute [local irreducible] encPair encNat encRat encList encUnary encBool Column.mu

theorem sheet_poly : ComputableInPolyTime
    (fun p : Evaluation × Index × Keys => sheet p.1 p.2.1 p.2.2) writeCode sheetCode := by
  have g := fst evaluationCode idKeysCode
  have d := snd evaluationCode idKeysCode
  have p := g.snd'.fst'
  have top := rat_mul' (const Column.mu) g.fst'.snd'
  have stamp := d.fst'.prod (top.prod (primary_poly.comp (g.fst'.prod p)))
  have rest := (flatten encNat).comp p.snd'.fst'
  have centre := (flatten encNat).comp p.snd'.snd'
  have cells := p.fst'.prod (rest.prod centre)
  exact (stamp.prod (cells.prod d.snd')).prod g.snd'.snd'.snd'

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.sheet_spec
#print axioms Reservations.Paper.Cable.OldRows.sheet_poly

