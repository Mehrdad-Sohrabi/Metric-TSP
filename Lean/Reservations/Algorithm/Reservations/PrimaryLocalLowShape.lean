import Reservations.PaperLowPanel
import Reservations.PrimaryLocalLowGrid
/-!
# All dependent forms in the lower residual panel
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel
open Finset Parity Classical LocalBits UpperPanel
set_option maxHeartbeats 3400000
set_option maxRecDepth 11500
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j} (P : ResidualPair D (row q))
    (hh : D.Distinct) (lt : D.ht q.i < D.ht P.k) (no : ¬ paired q)

def base := D.pairRows P.t P.z P.e P.f
def X (a : Slot) := a.eval (D.value P.t P.e) (D.mark P.t) (D.value P.z P.f) (D.mark P.z)
def M (a : Mark) := a.eval (D.value P.t P.e) (D.mark P.t) (D.value P.z P.f) (D.mark P.z)

def fstLow : LowPanel q := ⟨P.k,P.t,P.d,P.e,P.tk,lt,P.left,no⟩
def sndLow : LowPanel q := ⟨P.k,P.z,!P.d,P.f,P.zk,lt,P.right,no⟩

theorem read_X (a : Slot) (x : Mask A) : x (X P a) = a.read (observe (base P) x) := by
  cases a <;> simp only [X,Slot.eval,Slot.read,map_add] <;> rfl
theorem read_M (a : Mark) (x : Mask A) : x (M P a) = a.read (observe (base P) x) := by
  cases a <;> simp only [M,Mark.eval,Mark.read,map_add] <;> rfl

theorem below_base : ∀ i, D.Below (D.ht P.k) (base P i) :=
  D.pair_lower P.e P.f P.tk P.zk
include hh in
theorem fresh_base : D.Fresh (base P) := D.pair_fresh hh (P.distinct hh) P.e P.f

include hh lt no
theorem unsupported : ¬ D.Represented (D.mark q.k) := by
  rintro ⟨k,t,b,c,hk,e⟩
  have same := D.inj (D.unique_top (D.repr_top _ _ hk e) (fstLow P lt no).top)
  have b1 := other_bit ((fstLow P lt no).off hh) e same
  have b2 := other_bit ((sndLow P lt no).off hh) e same
  change b = !P.d at b1
  change b = !(!P.d) at b2
  rw [Bool.not_not] at b2
  exact (show ∀ b : Bool, (!b) ≠ b by decide) P.d (b1.symm.trans b2)

theorem slot_span (b : Bool) (w : Fin 4 → F)
    (e : D.value q.i b = combination (base P) w) :
    ∃ t : Slot, D.value q.i b = X P t := by
  have nc (d : Bool) : D.value q.i b ≠ D.value P.t d :=
    fun h => (fstLow P lt no).distinct hh (D.slot_unique hh h).1.symm
  have nf (d : Bool) : D.value q.i b ≠ D.value P.z d :=
    fun h => (sndLow P lt no).distinct hh (D.slot_unique hh h).1.symm
  have sum (a d : Bool) : D.value q.i b ≠ D.value P.t a + D.value P.z d :=
    fun h => slot_add_slot_ne hh _ _ _ _ _ _ h.symm
  change D.value q.i b = (∑ i : Fin 4,w i • D.pairRows P.t P.z P.e P.f i) at e
  simp only [pairRows,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,add_zero] at e
  rcases binary (w 0) with c|c <;>
    rcases binary (w (0 : Fin 3).succ) with h|h <;>
    rcases binary (w (0 : Fin 2).succ.succ) with f|f <;>
    rcases binary (w (0 : Fin 1).succ.succ.succ) with k|k <;>
    simp only [c,h,f,k,zero_smul,one_smul,zero_add,add_zero,←add_assoc] at e
  · exact (D.value_nonzero _ _ e).elim
  · exact (hh.sep _ _ _ e.symm).elim
  · exact (nf _ e).elim
  · exact (nf _ (e.trans (D.mark_partner _ _))).elim
  · exact (hh.sep _ _ _ e.symm).elim
  · exact ⟨.hk,e⟩
  · exact ⟨.hf,e⟩
  · exact ⟨.hfk,e.trans (add_assoc _ _ _)⟩
  · exact (nc _ e).elim
  · exact ⟨.ck,e⟩
  · exact (sum _ _ e).elim
  · rw [add_assoc,D.mark_partner] at e
    exact (sum _ _ e).elim
  · exact (nc _ (e.trans (D.mark_partner _ _))).elim
  · exact ⟨.chk,e⟩
  · rw [D.mark_partner] at e
    exact (sum _ _ e).elim
  rw [add_assoc _ (D.value P.z _),D.mark_partner,D.mark_partner] at e
  exact (sum _ _ e).elim

theorem mark_span (w : Fin 4 → F) (e : D.mark q.i = combination (base P) w) :
    ∃ t : Mark, D.mark q.i = M P t := by
  change D.mark q.i = (∑ i : Fin 4,w i • D.pairRows P.t P.z P.e P.f i) at e
  simp only [pairRows,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,add_zero] at e
  rcases binary (w 0) with c|c <;>
    rcases binary (w (0 : Fin 3).succ) with h|h <;>
    rcases binary (w (0 : Fin 2).succ.succ) with f|f <;>
    rcases binary (w (0 : Fin 1).succ.succ.succ) with k|k <;>
    simp only [c,h,f,k,zero_smul,one_smul,zero_add,add_zero,←add_assoc] at e
  · exact (hh.nz _ e).elim
  · exact ((sndLow P lt no).distinct hh (hh.inj e.symm)).elim
  · exact (hh.sep _ _ _ e).elim
  · exact (hh.sep _ _ _ (e.trans (D.mark_partner _ _))).elim
  · exact ((fstLow P lt no).distinct hh (hh.inj e.symm)).elim
  · exact ⟨.hk,e⟩
  · exact ⟨.hf,e⟩
  · exact ⟨.hfk,e.trans (add_assoc _ _ _)⟩
  · exact (hh.sep _ _ _ e).elim
  · exact ⟨.ck,e⟩
  · exact (D.ht_ne lt (hh.inj (e.trans P.owner.symm).symm)).elim
  · exact ⟨.cfk,e.trans (add_assoc _ _ _)⟩
  · exact (hh.sep _ _ _ (e.trans (D.mark_partner _ _))).elim
  · exact ⟨.chk,e⟩
  · exact ⟨.chf,e⟩
  exact ⟨.chfk,e.trans (add_assoc _ _ _)⟩

#print axioms slot_span
#print axioms mark_span
end Reservations.Selection.System.Transfer.LowerPanel
