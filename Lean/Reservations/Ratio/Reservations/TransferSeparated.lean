import Reservations.TransferSourceCases
import Reservations.TransferShares

/-!
# Paired donors with distinct tops and a type-zero higher mark

The paired singleton gives a new independent bit even if its owner
is above the lower donor index. The mark and slot planes of distinct
owners are disjoint. The higher mark pays the whole event whenever
that bit vanishes, giving the one-half bound on either panel.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j M : J} {bM : Bool} (hh : D.Distinct) (q : D.SinglePair j)
    (e : D.mark q.k + D.mark q.i = D.value M bM)

include hh e in
theorem paired_fresh (b : Bool) :
    D.Fresh (Sum.elim ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i, D.value q.i q.b]
      ![D.mark M]) := by
  have e3 := q.earlier
  have e4 := q.below
  have hi : D.mark q.k = D.value M bM + D.mark q.i := (cancel_right e.symm).symm
  have ne : M ≠ q.i := by
    intro eq
    subst M
    exact hh.sep _ _ _ (hi.trans (D.mark_partner _ _))
  have hm : D.ht M < D.ht q.k := by
    apply D.lower_top (D.top M bM)
    rw [← e]
    exact D.below_add (D.mark_lower _) (fun m h => D.mark_lower _ m (e3.le.trans h))
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change (∑ i, u i • Sum.elim ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i,
      D.value q.i q.b] ![D.mark M] i) = 0 at hu
    rw [Fintype.sum_sum_type, Fin.sum_univ_five, Fin.sum_univ_one] at hu
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
      Matrix.head_cons] at hu
    have u2 : u (Sum.inl 2) = 0 := by
      have a := congrArg (D.test (D.ht j)) hu
      simp only [map_add, map_smul, map_zero, smul_eq_mul,
        D.mark_lower q.k (D.ht j) (by omega), D.mark_lower q.i (D.ht j) (by omega),
        D.mark_lower M (D.ht j) (by omega), (D.top q.k q.c).1 (D.ht j) (by omega),
        (D.top q.i q.b).1 (D.ht j) (by omega), (D.top j b).2,
        mul_zero, mul_one, zero_add, add_zero] at a
      exact a
    have u1 : u (Sum.inl 1) = 0 := by
      have a := congrArg (D.test (D.ht q.k)) hu
      simp only [map_add, map_smul, map_zero, smul_eq_mul,
        D.mark_lower q.k (D.ht q.k) le_rfl, D.mark_lower q.i (D.ht q.k) (by omega),
        D.mark_lower M (D.ht q.k) (by omega), (D.top q.k q.c).2,
        (D.top q.i q.b).1 (D.ht q.k) (by omega), u2, zero_mul,
        mul_zero, mul_one, zero_add, add_zero] at a
      exact a
    simp only [u1, u2, zero_smul, add_zero, hi, smul_add] at hu
    have hplanes : D.plane M bM (u (.inl 0)) (u (.inr 0)) +
        D.plane q.i q.b (u (.inl 4)) (u (.inl 0) + u (.inl 3)) = 0 := by
      unfold plane
      rw [add_smul]
      exact Eq.trans (by abel) hu
    have eq := add_right_cancel (hplanes.trans (double_zero _).symm)
    have zero := D.planes_disjoint hh ne bM q.b eq
    obtain ⟨u0, um⟩ := D.plane_zero hh M bM _ _ zero
    obtain ⟨u4, us⟩ := D.plane_zero hh q.i q.b _ _ (eq.symm.trans zero)
    rw [u0,zero_add] at us
    funext i
    rcases i with i|i
    · fin_cases i
      · exact u0
      · exact u1
      · exact u2
      · exact us
      · exact u4
    · fin_cases i
      exact um
  · rintro (i|i)
    · fin_cases i
      · exact D.mark_below _
      · exact D.value_below _ _
      · exact D.value_below _ _
      · exact D.mark_below _
      · exact D.value_below _ _
    · fin_cases i
      exact D.mark_below _
end Reservations.Selection.System.Transfer
