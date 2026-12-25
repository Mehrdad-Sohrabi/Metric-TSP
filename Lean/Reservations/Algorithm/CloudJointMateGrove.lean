import CloudJointMateSeed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recovering the selected internal trees from rational inputs -/
noncomputable section
namespace Reservations.Paper.Cable.Mate
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500

open scoped Classical
open Paths.Graphic
open SmallCut (members)

namespace Bed
variable {n : ℕ} {T : Labels n} {c : Vec n} {l z : ℝ} {J : Piece n}
  {p : Seed} {q : ℚ} (b : Bed T c l z J p q)
include b

theorem first (u v : Fin n) :
    Records (Scan.prior (Scan.refined (tariff T c l J)) (insideLow c z J) s(u,v))
      (windowTree p q (u.val,v.val)).2 := by
  intro i j
  simp only [windowTree,List.mem_filter,b.available_spec i j,comesFirst,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,tie_eq,Scan.prior,mem_filter,Scan.refined,
    Prod.Lex.lt_iff,ofLex_toLex]
  rw [←Rat.cast_lt (K:=ℝ),←Rat.cast_inj (α:=ℝ),b.priority_eq,b.priority_eq]

theorem selected : Records (plant T c l z J) (chosen p q) := by
  intro u v
  have edges : insideLow c z J ⊆ TSPGap.edgeFinset n :=
    (filter_subset _ _).trans (insideEdges_subset _)
  let U := (windowTree p q (u.val,v.val)).1
  have length : U.length = n := by simp [U,windowTree,Market.vertices,b.count]
  have reach := prior_connected ((filter_subset _ _).trans edges) (b.first u v) U length u v
  simp only [chosen,List.mem_filter,b.available_spec u v,addNow,Bool.not_eq_true',
    ← Bool.not_eq_true,List.contains_iff_mem,plant,Scan.select,mem_filter,Scan.correct]
  exact and_congr_right fun _ => not_congr reach

theorem printed :
    Copies (plant T c l z J).val
      ((edgePairs p.1.1.1).filter fun e => (chosen p q).contains e) := by
  rw [b.count]
  apply Exterior.Code.Ordered.copies
  apply Exterior.Code.ordered_filter
  · intro e
    rw [List.contains_iff_mem,Exterior.Code.recorded b.selected]
  exact (filter_subset _ _).trans ((filter_subset _ _).trans (insideEdges_subset _))

end Bed

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {a : OldRows.Program} {r : ℚ}

theorem grove_spec (ok : OldRows.Good W a) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (F : ContactFamily L T)
    (sim : ∀ j ∈ F.levels, ∀ p : ℚ, (p:ℝ) = d.s j →
      ∀ e, c e < ceiling d j (F.h j) ↔ c e < (Due.limit p r:ℝ)) :
    ∃ Y, Assembly.Discount.Cutoff.Valid F Y ∧
      cost (Windows.clipped d) (F.edited Y) - F.correction ≤
        cost (Windows.clipped d) W.plan.full + (F.windows hT).earned ∧
      ∀ j ∈ F.levels, ∀ K ∈ F.pieces j, ∀ v : Job, (v.1:ℝ) = d.s j →
        members (n+1) v.2.1 = K → members (n+1) v.2.2 = F.child j K →
          Copies (Y j K).val (grow a r v).2.2 := by
  obtain ⟨valid,bound⟩ := trees_spec F W hc hT
  refine ⟨trees F,valid,bound,?_⟩
  intro j hj K _ v level piece child
  have b : Bed T c (d.s j) (ceiling d j (F.h j)) (F.rest j K)
      (a.1,v) (Due.limit v.1 r) :=
    ⟨ok.count,ok.cost,ok.tree,congrArg₂ (· \ ·) piece child,level,sim j hj _ level⟩
  exact b.printed

end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.grove_spec
