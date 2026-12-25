import CloudKeepEvaluation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Testing for a cheap attachment to a final child -/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 1550000
set_option maxRecDepth 8000

def inexpensive (v : Rate) (a : Arc) (e : Edge) :=
  below v a e && decide (edgeEntry v.1.1 v.1.2.1 e.1 e.2/v.2 - 1 ≤ 0.0045)

def cheapArc (v : Rate) (a : Arc) :=
  !((edgePairs v.1.1).filter (inexpensive v a)).isEmpty

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation}

theorem Context.inexpensive_iff (h : Context R cs xs s) (a : Arc)
    (u v : Fin n) (huv : u ≠ v) :
    inexpensive ((n,cs,xs),s) a (u.val,v.val) = true ↔
    s(u,v) ∈ betweenEdges (members n a.1) (members n a.2) ∩ d.F (R.level+1) ∧
    c s(u,v)/R.price - 1 ≤ 0.0045 := by
  have eq : (edgeEntry n cs u.val v.val : ℝ) = c s(u,v) := by rw [← h.metric]; rfl
  simp only [inexpensive,Bool.and_eq_true,decide_eq_true_eq,low_edge h a u v huv]
  rw [← Rat.cast_le (K:=ℝ),Rat.cast_sub,Rat.cast_div,Rat.cast_one,eq,h.level]
  norm_num

theorem Context.cheapArc_iff (h : Context R cs xs s) (a : Arc) :
    cheapArc ((n,cs,xs),s) a = true ↔
      ∃ e ∈ betweenEdges (members n a.1) (members n a.2) ∩ d.F (R.level+1),
      c e/R.price - 1 ≤ 0.0045 := by
  simp only [cheapArc,Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff,
    List.filter_eq_nil_iff]
  constructor
  · intro ht
    by_contra no
    apply ht
    intro e he yes
    obtain ⟨hu,hv⟩ := mem_edgePairs_prod.mp he
    let u : Fin n := ⟨_,hu.trans hv⟩
    let v : Fin n := ⟨_,hv⟩
    exact no ⟨_,(h.inexpensive_iff a u v (ne_of_lt hu)).mp yes⟩
  rintro ⟨e,he,hc⟩ no
  induction e using Sym2.ind with
  | _ u v =>
    have ne : u ≠ v := mt Sym2.mk_isDiag_iff.mpr
      (mem_filter.mp (mem_filter.mp (mem_inter.mp he).2).1).2
    rcases lt_or_gt_of_ne ne with uv|vu
    · exact no _ (mem_edgePairs_prod.mpr ⟨uv,v.isLt⟩)
        ((h.inexpensive_iff a u v ne).mpr ⟨he,hc⟩)
    exact no _ (mem_edgePairs_prod.mpr ⟨vu,u.isLt⟩)
      ((h.inexpensive_iff a v u ne.symm).mpr (by rw [Sym2.eq_swap]; exact ⟨he,hc⟩))

theorem Snapshot.cheapArc_iff (h : Snapshot L i g) (a : Arc) :
    cheapArc g.1 a = true ↔
      ∃ e ∈ L.contactEdges i (members n a.1) (members n a.2), c e / L.price i - 1 ≤ 0.0045 := by
  have hs := congrArg (fun n => cheapArc ((n,g.1.1.2),g.1.2) a) h.size
  exact (iff_of_eq (congrArg (· = true) hs)).trans (h.ctx.cheapArc_iff a)

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.cheapArc_iff
