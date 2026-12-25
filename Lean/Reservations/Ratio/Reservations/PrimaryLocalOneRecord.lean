import Reservations.PrimaryLocalOnePrice
import Reservations.TransferOnePairedLow
/-!
# Remaining low single-owner discount

Even before the further rule 2 exclusions the primary count is
at most 1792. Only the two displayed dependencies can need more
than the ordinary mass allowance.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.OneLow
open Finset Parity Classical LocalBits UpperPanel OneHigh TwoFlows
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}
    (reg : D.Regular) (hh : D.Distinct)
    (once : ¬twice D (row q)) (hz : Z j = .single q)

def uncommon (q : D.SinglePair j) : Prop :=
  ∃ B : RowPair D (row q), D.mark B.u = D.value q.i (!q.b) + D.mark B.t ∨
    D.mark B.u = D.value q.i q.b + D.value B.t (!B.b)

theorem relation (B : RowPair D (row q)) (w : Bits)
    (e : D.mark B.u = combination (basis B) w)
    (h : w 0 = 1 ∧ w 3 = 1 ∧ (w 1 = 1 ∧ w 2 = 0 ∨ w 1 = 0 ∧ w 2 = 1)) : uncommon q := by
  obtain ⟨a,d,h⟩ := h
  refine ⟨B,?_⟩
  change D.mark B.u = ∑ i, w i • D.pairRows q.i B.t q.b B.b i at e
  rcases h with ⟨b,c⟩|⟨b,c⟩
  · left
    rw [← D.mark_partner]
    simpa [pairRows,Fin.sum_univ_succ,a,b,c,d,add_assoc] using e
  right
  rw [← D.mark_partner]
  simpa [pairRows,Fin.sum_univ_succ,a,b,c,d,add_assoc] using e

include reg hh once hz
theorem low_bound (rep : D.Represented (row q)) (lo : D.ht q.i < D.height (D.mark q.k))
    (no : ¬paired q) :
    remainingCount Z q ≤ 1792 ∧ (1712 < remainingCount Z q → uncommon q) := by
  obtain ⟨u,t,a,b,lt,e⟩ := rep
  let B : RowPair D (row q) := ⟨u,t,a,b,lt,e⟩
  have top : D.Top (D.height (D.mark q.k)) (row q) :=
    top_add_below (D.height_top reg (hh.nz q.k)) (below_of_top_lt (D.top _ _) lo)
  have hi : D.ht q.i < D.ht B.u := lo.trans_eq (D.unique_top top (D.repr_top a b lt e))
  have fr := basis_indep B hh hi no
  rcases span_or_fresh fr (D.mark_below B.u) with ⟨w,eq⟩|extra
  · let d := lin (w 0) (w 1) (w 2) (w 3)
    have h : remainingCount Z q ≤ (tallyAt (w 0) (w 1) (w 2) (w 3) : ℝ) :=
      count_bound B reg hh hi no once hz fr (basis_low B hi) id d
        (fun _ => rfl) (fun x => by rw [eq,two_planes]) 32 (by norm_num)
    obtain ⟨l,r⟩ := projections B hh hi w eq
    have v := OneLow.table _ _ _ _ l r
    refine ⟨h.trans (by exact_mod_cast v.1),fun high => relation B w eq (v.2 ?_)⟩
    exact_mod_cast high.trans_le h
  have h : remainingCount Z q ≤ (freeTotal : ℝ) :=
    count_bound B reg hh hi no once hz extra (by
      rintro (_|i)
      · exact D.mark_lower _
      exact basis_low B hi i)
      (fun v => v ∘ some) (fun v => v none) (fun _ => rfl) (fun _ => rfl) 16 (by norm_num)
  rw [free_eq] at h
  norm_num at h
  exact ⟨by linarith,fun high => by linarith⟩

theorem low_pass (rep : D.Represented (row q)) (lo : D.ht q.i < D.height (D.mark q.k))
    (discount : ¬paired q → (∃ y, D.mark y = row q) → uncommon q →
      1712 < remainingCount Z q → ¬representedPath D j → ZeroData.Limit Z j 640) :
    OneRecord Z q := by
  by_cases pair : paired q
  · exact one_paired_low reg hh q hz rep once lo pair
  have h := low_bound reg hh once hz rep lo pair
  intro owner
  refine ⟨?_,fun _ _ high => discount pair owner (h.2 high) high⟩
  rw [threshold,ite_eq_right lo.not_gt,ite_eq_left (Or.inl lo)]
  norm_num
  exact h.1

#print axioms low_pass
end Reservations.Selection.System.Transfer.OneLow
