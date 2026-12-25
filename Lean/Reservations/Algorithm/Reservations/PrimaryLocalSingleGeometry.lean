import Reservations.PrimaryLocalSingleGrid
/-!
# Geometry behind the 1792 and 1856 upper counts
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.OneHigh
open Finset Parity Classical LocalBits UpperPanel
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} (B : RowPair D (row q))
    (reg : D.Regular) (hh : D.Distinct) (lt : D.ht B.u < D.ht q.i)
def rows := D.pairRows B.u B.t B.a B.b

include reg hh in
theorem lower (hi : D.height (D.mark q.k) = D.ht q.i) : D.ht B.u < D.ht q.i := by
  have top : D.Top (D.ht q.i) (D.mark q.k) := hi ▸ D.height_top reg (hh.nz q.k)
  exact D.lower_top (D.repr_top _ _ B.lt B.eq) (D.translate _ top q.b)

theorem observe_lin (w : Bits) (x : Mask A) :
    x (combination (rows B) w) = lin (w 0) (w 1) (w 2) (w 3) (observe (rows B) x) := by
  simp [combination,Fin.sum_univ_succ,map_smul,lin,observe,add_assoc]

include reg hh in
theorem allowed (hi : D.height (D.mark q.k) = D.ht q.i)
    (yes : D.Represented (D.mark q.k)) (w : Bits) (e : D.mark q.i = combination (rows B) w) :
    census (w 0) (w 1) (w 2) (w 3) ≤ 1792 := by
  by_contra! h
  obtain ⟨a,c,t⟩ := (checked _ _ _ _).2 h
  obtain ⟨p,hp⟩ := equal_upper q reg hh hi yes
  have eq : D.value p.i p.b = D.mark q.i + row q := by
    rw [mark_row q hp,←add_assoc,double_zero,zero_add]
  change D.mark q.i = ∑ i, w i • D.pairRows B.u B.t B.a B.b i at e
  simp [pairRows,Fin.sum_univ_succ] at e
  rw [e] at eq
  conv at eq => rhs; rhs; rw [B.eq]
  rcases t with ⟨b,d⟩|⟨b,d⟩
  · simp only [a,b,c,d,zero_smul,one_smul,zero_add] at eq
    apply hh.sep B.t p.i p.b
    rw [eq]
    calc
      _ = (D.value B.u B.a + D.value B.t B.b + (D.value B.u B.a + D.value B.t B.b)) +
          D.mark B.t := by rw [double_zero,zero_add]
      _ = _ := by ac_rfl
  simp only [a,b,c,d,zero_smul,one_smul,add_zero] at eq
  apply hh.sep B.u p.i p.b
  rw [eq]
  calc
    _ = (D.value B.u B.a + D.value B.t B.b + (D.value B.u B.a + D.value B.t B.b)) +
        D.mark B.u := by rw [double_zero,zero_add]
    _ = _ := by ac_rfl

#print axioms allowed
end Reservations.Selection.System.Transfer.OneHigh
