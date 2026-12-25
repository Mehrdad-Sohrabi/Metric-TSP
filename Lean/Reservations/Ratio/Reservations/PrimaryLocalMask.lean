import Reservations.PrimaryLocalCover

/-!
# Mask mass left after testing coverage of the upper donor (§13)
The two nonzero conditions at a double panel can be dependent.
Inclusion-exclusion and a homogeneous intersection bound suffice.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Third
open Finset Parity Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j M : J} {d : Bool}
    (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (lt : level D q.k < D.ht q.i) (e : D.mark q.k + D.mark q.i = D.value M d)

def base (q : D.SinglePair j) (M : J) (x : Mask A) := ind
  (x (D.mark q.k) = 0 ∧ x (D.mark q.i) = 0 ∧ x (D.mark M) ≠ 0)

def lower (Z : D.Family) (q : D.SinglePair j) (M : J) (x : Mask A) (s : J → Bool) :=
  base q M x * ind (¬ (Z q.k).protectedAt x s)

theorem base_eq (x : Mask A) (M : J) : base q M x =
    miss (D.mark q.k) x * miss (D.mark q.i) x -
      miss (D.mark q.k) x * miss (D.mark q.i) x * miss (D.mark M) x := by
  by_cases h : x (D.mark M) = 0 <;> by_cases ha : x (D.mark q.i) = 0 <;> simp [base,miss,ind,h,ha]

include reg hh lt e in
theorem below : D.ht M < D.ht q.i := by
  apply D.lower_top (D.top M d)
  rw [← e]
  exact D.below_add (fun l hl => (D.height_top reg (hh.nz q.k)).1 _ (lt.trans_le hl))
    (D.mark_lower _)

include reg hh e in
theorem three {t : J} (ht : D.ht t < D.ht q.i) :
    D.E 0 (fun x => miss (D.mark q.k) x * miss (D.mark q.i) x * miss (D.mark t) x) = 1/8 := by
  apply D.disjoint_char reg.complete (D.mark_below _) (D.mark_below _) (D.mark_below _)
    (hh.nz _) (hh.nz _) (hh.nz _)
  · exact fun h => q.earlier.ne (congrArg D.ht (hh.inj h.symm))
  · exact fun h => (ht.trans q.earlier).ne (congrArg D.ht (hh.inj h.symm))
  · exact fun h => ht.ne (congrArg D.ht (hh.inj h.symm))
  intro h
  exact hh.sep t M d ((cancel_left h).symm.trans e)

include reg hh e lt in
theorem base_mass : D.E 0 (base q M) = 1/8 := by
  have ne : q.k ≠ q.i := fun h => q.earlier.ne (congrArg D.ht h.symm)
  rw [funext (fun x => base_eq q x M),D.E_sub,D.fair_two hh reg.complete ne,
    three reg hh q e (below reg hh q lt e)]
  norm_num

include reg hh e lt in
theorem repeated {t : J} (ht : D.ht t < D.ht q.i) :
    1/16 ≤ D.E 0 (fun x => base q M x * ind (x (D.mark t) ≠ 0)) := by
  let v : Fin 4 → A := ![D.mark q.k,D.mark q.i,D.mark M,D.mark t]
  have hb : ∀ a, D.Below D.n (v a) := by
    intro a
    fin_cases a <;> simp [v] <;> exact D.mark_below _
  have hom := intersection D reg univ v hb
  let g := fun x => miss (D.mark q.k) x * miss (D.mark q.i) x * miss (D.mark t) x
  have eq (x : Mask A) : base q M x * ind (x (D.mark t) ≠ 0) =
      (base q M x - g x) + ∏ a, miss (v a) x := by
    simp only [Fin.prod_univ_succ,v,Finset.univ_eq_empty,prod_empty,Matrix.cons_val_zero,
      Matrix.cons_val_succ,mul_one,g,base_eq]
    have hh' : ind (x (D.mark t) ≠ 0) = 1 - miss (D.mark t) x := by
      by_cases h : x (D.mark t) = 0 <;> simp [ind,miss,h]
    rw [hh']
    ring
  rw [funext eq,D.E_add,D.E_sub,base_mass reg hh q lt e]
  have tg : D.E 0 g = 1/8 := three reg hh q e ht
  norm_num only [card_univ,Fintype.card_fin] at hom
  linarith only [tg,hom]

include reg hh lt e in
theorem lower_mass (Z : D.Family) : 1/16 ≤ D.mean (lower Z q M) := by
  cases h : Z q.k with
  | empty no =>
    have he : lower Z q M = fun x _ => base q M x := by
      funext x s
      have n := zero_not_protected (Z:=Z) (j:=q.k) (x:=x) (s:=s) (by rw [h,code_empty])
      simp [lower,ind,n]
    rw [he,D.mean_ignore,base_mass reg hh q lt e]
    norm_num
  | single p =>
    have cap := single_uncovered_mass p (base q M) (fun _ => ind_nonneg _)
    rw [base_mass reg hh q lt e] at cap
    unfold lower
    rw [h]
    linarith only [cap]
  | double p =>
    have ht := D.unique_top (D.repr_top p.d p.b p.lt p.left) (D.height_top reg (hh.nz q.k))
    have hl : D.ht p.i < D.ht q.i := by rw [ht]; exact lt
    apply (repeated reg hh q lt e hl).trans
    rw [← D.mean_ignore]
    apply D.mean_mono
    intro x s
    unfold lower
    rw [h]
    apply mul_le_mul_of_nonneg_left _ (ind_nonneg _)
    by_cases hf : x (D.mark p.i) = 0
    · rw [ind,ite_eq_right (by simpa using hf)]
      exact ind_nonneg _
    simp [ind,hf,double_uncovered p x s hf]

#print axioms lower_mass
end Reservations.Selection.System.Transfer.Third
