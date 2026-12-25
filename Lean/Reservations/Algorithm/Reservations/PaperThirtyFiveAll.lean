import Reservations.PaperThirtyFive

/-!
# The count 35 with an unrepresented lower mark in §13

The earlier witness of the upper mark is tested against the lower
mark's zero equation. When the witness lies above that equation, the
exception in the homogeneous estimate would give a slot equal to a mark.
The representation of the residual row rules this out.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1500000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

theorem count35_unrepresented (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (p : D.SinglePair q.k) (same : p.k = q.i)
    (hu : ¬D.Represented (D.mark q.i))
    (hr : D.Represented (D.mark q.i + D.value p.i p.b)) :
    M.loss j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  have ht : D.ht p.i < D.ht q.i := same ▸ p.earlier
  have top := D.repr_top p.c p.b p.earlier (p.pair.trans (add_comm _ _))
  have hm : D.ht q.i = D.height (D.mark q.k) := by
    rw [← same]
    exact D.unique_top top (D.height_top g (hh.nz q.k))
  have low : D.Below (D.height (D.mark q.k)) (D.mark q.i) := by
    rw [← hm]
    exact D.mark_lower q.i
  have z : D.ZeroRow p.i (D.mark q.i) := by
    refine ⟨D.mark_below _,hh.nz _,?_,hu⟩
    intro i le e
    exact (D.ht_ne (le.trans_lt ht)) (hh.inj e)
  have cost : samples J / 32 ≤ M.zeroMass p.i p.b (D.mark q.i) := by
    rcases le_or_gt (D.ht p.i) (D.height (D.mark q.i)) with h|h
    · exact M.free_cost hh g S p.i p.b h
    apply M.zero_mass hh g S p.b z
    intro _ mm _ he
    have tv : D.Top (D.ht p.i) (D.mark q.i + D.value p.i p.b) := by
      rw [add_comm]
      exact D.top_add_belowP (D.top p.i p.b) (fun l hl => (D.height_top g (hh.nz q.i)).1 l
        (by omega))
    obtain ⟨c,k,d,e⟩ := (D.represented_iff tv).mp hr
    by_cases b : c = p.b
    · rw [b,add_assoc,double_zero,add_zero] at e
      exact hh.sep q.i k d e
    have b' : c = !p.b := by cases c <;> cases h : p.b <;> simp_all
    rw [b',add_assoc,D.partner] at e
    exact hh.sep mm k d (he.trans e)
  have stop : M.EitherStop q p.i p.b := fun ω => Or.inl (Or.inl (S.lower q.k p ω))
  exact M.fresh_count hh g q ht stop (ht.le.trans_eq hm) low (fun _ => rfl) cost

/-- The two configurations of the count 35 in the manuscript. -/
def Case35 {j : J} (q : D.SinglePair j) : Prop :=
  (D.Represented (D.mark q.i) ∧ ∃ k b, D.mark q.i + D.mark q.k = D.value k b) ∨
    (¬D.Represented (D.mark q.i) ∧ ∃ p : D.SinglePair q.k, p.k = q.i ∧
      D.Represented (D.mark q.i + D.value p.i p.b))

theorem count35_all (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (h : Case35 q) :
    M.loss j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  rcases h with ⟨hr,k,b,eq⟩|⟨hu,p,same,hr⟩
  · exact M.count35_represented hh g S q hr eq
  exact M.count35_unrepresented hh g S q p same hu hr

end Reservations.Selection.System.SelectiveScan
