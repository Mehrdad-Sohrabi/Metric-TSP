import Reservations.PrimaryLocalLowBounds
/-!
# Low double records, including the 1502 override in §13

When both slots lie in the residual planes, evaluating all 25 pairs
directly costs at most 1728. The only order realizing 1760 uses
X=H+K and an independent mark. No assumptions about the relative
order of the lower indices are necessary.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel
open Finset Parity Classical LocalBits UpperPanel
set_option maxHeartbeats 3200000
set_option maxRecDepth 12500
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}
    (P : ResidualPair D (row q)) (reg : D.Regular) (hh : D.Distinct)
    (lt : D.ht q.i < D.ht P.k) (no : ¬ paired q) (hz : Z j = .single q)

include lt in
theorem lower_fresh (fr : D.Fresh (adjoin (D.mark q.i) (base P))) :
    D.Fresh (adjoin (D.mark q.i) P.rows) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change (∑ i, v i • adjoin (D.mark q.i) (adjoin (D.value P.k P.d) (base P)) i) = 0 at hv
    rw [Fintype.sum_option,Fintype.sum_option] at hv
    change v none • D.mark q.i + (v (some none) • D.value P.k P.d +
      ∑ i,v (some (some i)) • base P i) = 0 at hv
    have h0 := congrArg (D.test (D.ht P.k)) hv
    simp [map_sum,map_smul,(D.top P.k P.d).2,fun i => below_base P i _ le_rfl,
      D.mark_lower q.i _ lt.le] at h0
    rw [h0,zero_smul,zero_add] at hv
    let w := fun i : Option (Fin 4) => i.elim (v none) (fun i => v (some (some i)))
    have h : w = 0 := by
      apply fr.inj
      rw [map_zero]
      change (∑ i, w i • adjoin (D.mark q.i) (base P) i) = 0
      rw [Fintype.sum_option]
      exact hv
    funext i
    rcases i with _|(_|i)
    · exact congrFun h none
    · exact h0
    exact congrFun h (some i)
  rintro (_|(_|i))
  · exact D.mark_below _
  · exact D.value_below _ _
  exact fr.bounded (some i)

structure LowTally (Z : D.Family) (q : D.SinglePair j) (N : ℕ) : Prop where
  count : remainingCount Z q ≤ (N : ℝ)
  cap : N ≤ 1760
  grid : N ≤ 1728 ∨ N = 1760
  special : LowRecord q N

theorem one_grid (a : Slot) : one a false ≤ 1728 ∨ one a false = 1760 := by
  cases a <;> decide +kernel

theorem opposite_grid (a : Slot) : one a true ≤ 1728 := by cases a <;> decide +kernel

theorem small_tally {n : ℕ} (cnt : remainingCount Z q ≤ (n : ℝ)) (cap : n ≤ 1728) :
    ∃ N, LowTally Z q N :=
  ⟨n,cnt,by omega,.inl cap,fun eq => by omega⟩

include reg hh no hz
theorem low_counts (tw : twice D (row q)) (low : D.ht q.i < D.height (D.mark q.k)) :
    ∃ N, LowTally Z q N := by
  obtain ⟨P⟩ := tw.pair
  have top : D.Top (D.height (D.mark q.k)) (row q) :=
    top_add_below (D.height_top reg (hh.nz q.k)) (below_of_top_lt (D.top _ _) low)
  have lt : D.ht q.i < D.ht P.k := low.trans_eq (D.unique_top top P.top)
  rcases span_or_fresh (fresh_base P hh) (D.mark_below q.i) with ⟨w,e⟩|fr
  · rcases span_or_fresh (fresh_base P hh) (D.value_below q.i q.b) with ⟨v,h⟩|fx
    · have h' : D.value q.i (!q.b) = combination (base P) (v + w) := by
        rw [map_add,←e,←h,D.mark_partner]
      obtain ⟨a,eq⟩ := slot_span P hh lt no _ v h
      obtain ⟨b,eq'⟩ := slot_span P hh lt no _ _ h'
      exact small_tally (bound_aligned P reg hh lt no hz a b eq eq')
        (aligned_le a b)
    obtain ⟨m,eq⟩ := mark_span P hh lt no _ e
    exact small_tally (bound_marked P reg hh lt no hz m eq fx)
      ((marked_le m).trans (by decide))
  rcases span_or_fresh fr (D.value_below q.i q.b) with ⟨w,e⟩|bothFresh
  swap
  · exact small_tally (bound_both P reg hh lt no hz bothFresh) (by rw [both_eq];decide)
  change D.value q.i q.b = ∑ i, w i • adjoin (D.mark q.i) (base P) i at e
  rw [Fintype.sum_option] at e
  change D.value q.i q.b = w none • D.mark q.i + combination (base P) (w ∘ some) at e
  rcases binary (w none) with bit|bit
  · rw [bit,zero_smul,zero_add] at e
    obtain ⟨a,eq⟩ := slot_span P hh lt no _ _ e
    refine ⟨one a false,bound_one P reg hh lt no hz a false eq fr,(one_le a false).1,one_grid a,
      fun high => ⟨P,?_,lower_fresh P lt fr⟩⟩
    rw [(one_le a false).2 high |>.1] at eq
    exact eq
  rw [bit,one_smul] at e
  have e' := cancel_left e
  rw [D.mark_partner] at e'
  obtain ⟨a,eq⟩ := slot_span P hh lt no _ _ e'
  refine small_tally (bound_one P reg hh lt no hz a true eq fr) ?_
  exact opposite_grid a

#print axioms low_counts
end Reservations.Selection.System.Transfer.LowerPanel
