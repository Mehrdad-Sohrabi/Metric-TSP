import Reservations.ZeroTodayDiscount
import Reservations.ZeroTodayEMargin

/-!
# §13. Represented neighbors and the ordinary excess

An edge to a one-sided neighbor can exceed 9/4 only in the exceptional
plane. The cographic chart permits at most one two-sided neighbor.
A special owner has none. We sum the positive excess at most once
for the two-sided neighbor, using the actual singleton index.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical Paths
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k w M i : J} {b : Bool} {r : J × Bool}

def twoSides (D : System I J A) (M k : J) := ∀ b, Paths.Uses D M k b

theorem edge_index (hh : D.Distinct) {r t : J × Bool}
    (h : siteEdge D k j r) (e : siteEdge D k j t) : r = t := by
  obtain ⟨a,b⟩ := value_inj hh (add_left_cancel (h.2.symm.trans e.2))
  exact Prod.ext a b

theorem touched_at (e : boundary D k j r) : touched D {j} k :=
  ⟨e.1,j,mem_singleton_self _,r,e.2.2⟩

theorem endpoint_used (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j))
    (e : boundary D k j r) : ∃ b, Paths.Uses D M k b := by
  have kt : D.Top (D.ht M) (D.mark k) := by
    rw [←D.unique_top (D.height_top reg (hh.nz j)) top]
    change D.Top (level D j) _
    rw [e.2.2.1]
    exact D.height_top reg (hh.nz _)
  have lev : D.ht M = level D k := D.unique_top kt (D.height_top reg (hh.nz k))
  have rep : D.Represented (D.mark k) :=
    Classical.byContradiction fun no => e.1 ⟨no,fun u => u M lev⟩
  obtain ⟨N,y,p,d,lt,h⟩ := rep
  have nm := D.inj (D.unique_top (D.repr_top _ _ lt h) kt)
  subst N
  exact ⟨p,y,d,lt,h⟩

theorem one_side_price (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (top : D.Top (D.ht M) (D.mark j)) (e : boundary D k j (i,b))
    (one : ¬ twoSides D M k) (p : 9/4 < cost Z j k (i,b)) :
    ∃ q u a, u ≠ i ∧ remRow D j M q = D.value u a + D.value i b ∧
      (∃ s t, D.mark M + D.value u (!a) = D.plane i b s t) := by
  obtain ⟨q,used⟩ := endpoint_used reg hh top e
  have off : ¬Paths.Uses D M k (!q) := by
    intro use'
    apply one
    intro d
    by_cases same : d = q
    · exact same.symm ▸ used
    exact (bool_neP same).symm ▸ use'
  obtain ⟨K⟩ := contact_of_arm hh Z (touched_at e) used off
  obtain ⟨a,d⟩ := Prod.mk.inj (edge_index hh e.2.2 K.edge)
  subst i b
  have obs := Rebate.obstruction reg.complete hh (K.at_edge reg hh e.2.1) K.tag
    (p.trans_le (K.dominated reg hh ex e.2.1))
  exact ⟨q,K.q.i,K.q.b,obs.1,Rebate.side_label (K.at_edge reg hh e.2.1) K.tag K.side,obs.2⟩

theorem rebate_excess (T : ZeroData Z) {a : ℝ} (na : 0 ≤ a)
    (h : cost Z j k r ≤ T.scale j + a) : T.correction j k r ≤ a := by
  rw [correction]
  split
  swap
  · exact na
  next e =>
    have d : cost Z j k r - T.scale j ≤ a := by linarith only [h]
    have l : 0 ≤ 1-T.room k := by linarith only [T.small k e.1]
    exact max_le d ((mul_le_mul_of_nonneg_right d l).trans
      (by nlinarith only [na,T.nn k]))

theorem margin_exception (hh : D.Distinct) (T : ZeroData Z) (P : J → Prop)
    {a : ℝ} (na : 0 ≤ a)
    (uniq : ∀ k w, adj D j k → adj D j w → P k → P w → k = w)
    (off : ∀ k r,boundary D k j r → ¬P k → cost Z j k r ≤ T.scale j)
    (on : ∀ k r,boundary D k j r → P k → cost Z j k r ≤ T.scale j + a) :
    T.margin j ≤ a := by
  by_cases exists' : ∃ k r, boundary D k j r ∧ P k
  swap
  · push Not at exists'
    apply le_trans _ na
    apply sum_nonpos
    intro k _
    apply sum_nonpos
    intro r _
    by_cases e : boundary D k j r
    · exact T.correction_nonpos (off k r e (exists' k r e))
    simp [correction,e]
  obtain ⟨k,r,e,h⟩ := exists'
  let B := fun w t => if w = k ∧ t = r then a else 0
  have ub : T.margin j ≤ ∑ w, ∑ t, B w t := by
    apply sum_le_sum
    intro w _
    apply sum_le_sum
    intro t _
    by_cases hit : boundary D w j t
    swap
    · simp [correction,hit,B]
      split <;> simp [na]
    by_cases hw : P w
    · have eq := uniq w k (adj_symm ⟨t,hit.2.2⟩) (adj_symm ⟨r,e.2.2⟩) hw h
      subst w
      have et := edge_index hh hit.2.2 e.2.2
      subst t
      simpa [B] using T.rebate_excess na (on k r e h)
    exact (T.correction_nonpos (off w t hit hw)).trans (by unfold B; split <;> simp [na])
  simpa [B,ite_and] using ub

section ChartArguments
variable [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (ex : TopExclusion D)
include reg hh hg

theorem dual_unique (top : D.Top (D.ht M) (D.mark j))
    (a : adj D j k) (b : adj D j w) (ka : twoSides D M k) (wa : twoSides D M w) : k = w := by
  obtain ⟨W,R,ch⟩ := chart_full reg hh hg M
  have lev : level D j = D.ht M := D.unique_top (D.height_top reg (hh.nz j)) top
  by_contra ne
  exact common ch.clean (adj_arc ch reg hh a lev).reverse
    (ch.spoke reg hh (ka true)).reverse (ch.spoke reg hh (ka false)).reverse
    (adj_arc ch reg hh b lev).reverse (ch.spoke reg hh (wa true)).reverse
    (ch.spoke reg hh (wa false)).reverse (hh.inj.ne ne)
    (hh.sep _ _ _) (Isolated.separate hh M true) (hh.sep _ _ _)

include ex
theorem special_one_side (top : D.Top (D.ht M) (D.mark j))
    (sp : (seed Z).specialNode j) (a : adj D j k) : ¬ twoSides D M k := by
  obtain ⟨w,h⟩ := sp
  obtain ⟨W,R,ch⟩ := chart_full reg hh hg M
  have lev : level D j = D.ht M := D.unique_top (D.height_top reg (hh.nz j)) top
  intro both
  exact (seed Z).orientation reg hh hg ex (seed_ready Z) ch h lev a (both true) a (both false)

theorem special_load (sp : (seed Z).specialNode j) : 1 < (seed Z).burden {j} := by
  obtain ⟨w,h⟩ := sp
  exact (seed Z).heavy reg hh hg ex (seed_ready Z) h

end ChartArguments

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.margin_exception
#print axioms Reservations.Selection.System.Transfer.ZeroData.dual_unique
#print axioms Reservations.Selection.System.Transfer.ZeroData.special_one_side
