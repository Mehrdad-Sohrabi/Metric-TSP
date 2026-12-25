import Reservations.PrimaryLocalPanel
/-!
# Exhaustive lower-mark forms for a double residual with ℓ > k

If the lower donor mark is dependent on the five panel rows, expand
it in the binary basis. Of the 32 forms, zero, three existing marks,
six slots and the residual itself are impossible. The other 21 rows
are exactly those in the finite orientation check.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel
open Finset Parity Classical LocalBits
set_option maxHeartbeats 5300000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {r : A} {q : D.SinglePair j}

theorem span_or_fresh {R : Type} [Fintype R] {p : R → A} {a : A}
    (fr : D.Fresh p) (ha : D.Below D.n a) :
    (∃ w, a = combination p w) ∨ D.Fresh (adjoin a p) := by
  by_cases he : ∃ w, a = combination p w
  · exact .inl he
  right
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change (∑ i,x i • adjoin a p i) = 0 at hx
    rw [Fintype.sum_option] at hx
    change x none • a + combination p (x ∘ some) = 0 at hx
    have h0 : x none = 0 := by
      rcases binary (x none) with e|e
      · exact e
      rw [e,one_smul] at hx
      exact (he ⟨x ∘ some,add_right_cancel (hx.trans (double_zero _).symm)⟩).elim
    rw [h0,zero_smul,zero_add] at hx
    have hh : x ∘ some = 0 := fr.inj (hx.trans (map_zero _).symm)
    funext i
    cases i with
    | none => exact h0
    | some i => exact congrFun hh i
  · rintro (_|i)
    · exact ha
    exact fr.bounded _

def value (P : ResidualPair D r) (t : Shape) :=
  t.form (D.value P.k P.d) (D.value P.t P.e) (D.mark P.t) (D.value P.z P.f) (D.mark P.z)

theorem form_read (P : ResidualPair D r) (t : Shape) (x : Mask A) :
    x (value P t) = t.read (observe P.rows x) := by
  cases t <;> simp only [value,Shape.form,Shape.read,map_add] <;> rfl

theorem selected (hh : D.Distinct) (P : ResidualPair D (row q))
    (lt : D.ht P.k < D.ht q.i) :
    (∃ t, D.mark q.i = value P t) ∨ D.Fresh (adjoin (D.mark q.i) P.rows) := by
  rcases span_or_fresh (P.fresh hh) (D.mark_below q.i) with ⟨w,e⟩|fr
  swap
  · exact .inr fr
  left
  have neM {m : J} (h : D.ht m < D.ht q.i) : D.mark q.i ≠ D.mark m :=
    fun h' => h.ne (congrArg D.ht (hh.inj h').symm)
  change D.mark q.i = (∑ i, w i • P.rows i) at e
  rw [Fintype.sum_option] at e
  change D.mark q.i = w none • D.value P.k P.d +
    ∑ i : Fin 4, w (some i) • D.pairRows P.t P.z P.e P.f i at e
  simp only [pairRows,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,add_zero] at e
  rcases binary (w none) with u|u <;>
    rcases binary (w (some 0)) with c|c <;>
    rcases binary (w (some (0 : Fin 3).succ)) with h|h <;>
    rcases binary (w (some (0 : Fin 2).succ.succ)) with f|f <;>
    rcases binary (w (some (0 : Fin 1).succ.succ.succ)) with k|k <;>
    simp only [u,c,h,f,k,zero_smul,one_smul,zero_add,add_zero] at e
  · exact (hh.nz _ e).elim
  · exact (neM (P.zk.trans lt) e).elim
  · exact (hh.sep _ _ _ e).elim
  · exact (hh.sep _ _ _ (e.trans (D.mark_partner _ _))).elim
  · exact (neM (P.tk.trans lt) e).elim
  · refine ⟨.hk,e.trans ?_⟩; unfold value Shape.form; abel
  · refine ⟨.fh,e.trans ?_⟩; unfold value Shape.form; abel
  · refine ⟨.fhk,e.trans ?_⟩; unfold value Shape.form; abel
  · exact (hh.sep _ _ _ e).elim
  · refine ⟨.ck,e.trans ?_⟩; unfold value Shape.form; abel
  · exact (neM lt (e.trans P.owner.symm)).elim
  · refine ⟨.cfk,e.trans ?_⟩; unfold value Shape.form; abel
  · exact (hh.sep _ _ _ (e.trans (D.mark_partner _ _))).elim
  · refine ⟨.chk,e.trans ?_⟩; unfold value Shape.form; abel
  · refine ⟨.cfh,e.trans ?_⟩; unfold value Shape.form; abel
  · refine ⟨.cfhk,e.trans ?_⟩; unfold value Shape.form; abel
  · exact (hh.sep _ _ _ e).elim
  · refine ⟨.ku,e.trans ?_⟩; unfold value Shape.form; abel
  · refine ⟨.fu,e.trans ?_⟩; unfold value Shape.form; abel
  · refine ⟨.fku,e.trans ?_⟩; unfold value Shape.form; abel
  · refine ⟨.hu,e.trans ?_⟩; unfold value Shape.form; abel
  · refine ⟨.hku,e.trans ?_⟩; unfold value Shape.form; abel
  · refine ⟨.fhu,e.trans ?_⟩; unfold value Shape.form; abel
  · refine ⟨.fhku,e.trans ?_⟩; unfold value Shape.form; abel
  · exact (row_ne_mark hh q (P.left.trans e.symm)).elim
  · refine ⟨.cku,e.trans ?_⟩; unfold value Shape.form; abel
  · rw [←P.owner,D.mark_partner] at e
    exact (hh.sep _ _ _ e).elim
  · refine ⟨.cfku,e.trans ?_⟩; unfold value Shape.form; abel
  · refine ⟨.chu,e.trans ?_⟩; unfold value Shape.form; abel
  · refine ⟨.chku,e.trans ?_⟩; unfold value Shape.form; abel
  · refine ⟨.cfhu,e.trans ?_⟩; unfold value Shape.form; abel
  · refine ⟨.cfhku,e.trans ?_⟩; unfold value Shape.form; abel

#print axioms selected
end Reservations.Selection.System.Transfer.UpperPanel
