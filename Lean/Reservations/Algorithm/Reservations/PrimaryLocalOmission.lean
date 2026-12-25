import Reservations.PrimaryLocalMask
/-!
# The third primary omission saves at least 128 counts (§13)
The mask below the lower slot is read first. The two slot coordinates
and their orientations lie above this observation. The owner condition
then holds automatically, giving the factor of two in the charged law.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Third
open Finset Parity Classical LocalBits
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j M : J} {d : Bool}
    (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (lt : level D q.k < D.ht q.i) (e : D.mark q.k + D.mark q.i = D.value M d)

def high (q : D.SinglePair j) (x : Mask A) (s : J → Bool) :=
  ind (s q.k = !q.c) * (ind (s q.i = q.b) * (miss (D.value q.i q.b) x * miss (D.value q.k q.c) x))

include reg in
theorem high_mass : 1/16 ≤ D.mean (high q) := by
  let v : Fin 2 → A := ![D.value q.i q.b,D.value q.k q.c]
  let f : Draw J A := fun x _ => miss (D.value q.i q.b) x * miss (D.value q.k q.c) x
  let g : Draw J A := fun x s => ind (s q.i = q.b) * f x s
  have ne : q.i ≠ q.k := fun h => q.earlier.ne (congrArg D.ht h)
  have free : CoinFree q.k g := fun x s => by simp [g,f,flip,ne]
  have hg : D.mean g = D.mean f / 2 := coin_half D q.i q.b (fun _ _ => rfl)
  have hm : D.mean (high q) = D.mean g / 2 := coin_half D q.k (!q.c) free
  have hb : ∀ a, D.Below D.n (v a) := by
    intro a
    fin_cases a <;> simp [v] <;> exact D.value_below _ _
  have h := intersection D reg univ v hb
  have hf : D.mean f = D.E 0 (fun x => miss (D.value q.i q.b) x * miss (D.value q.k q.c) x) :=
    D.mean_ignore _
  simp only [Fin.prod_univ_succ,v,Finset.univ_eq_empty,prod_empty,Matrix.cons_val_zero,
    Matrix.cons_val_succ,mul_one,card_univ,Fintype.card_fin] at h
  linarith only [h,hf,hg,hm]

include reg hh lt e in
theorem lower_readable (Z : D.Family) : D.Readable (D.ht q.i) (lower Z q M) := by
  have ml := below reg hh q lt e
  have b := (mark_at reg hh lt).comp₂
    ((mark_at reg hh (top_le reg hh q.i)).comp₂
      ((mark_at reg hh ((top_le reg hh M).trans ml)).comp Not) And) And
  exact (b.comp ind).comp₂ (((protected_at reg hh lt (Z q.k)).comp Not).comp ind) (· * ·)

def event (Z : D.Family) (q : D.SinglePair j) (M : J) (x : Mask A) (s : J → Bool) :=
  (x (D.mark q.k) = 0 ∧ x (D.mark q.i) = 0 ∧ x (D.mark M) ≠ 0) ∧
  ¬ (Z q.k).protectedAt x s ∧ s q.k = !q.c ∧ s q.i = q.b ∧
    x (D.value q.i q.b) = 0 ∧ x (D.value q.k q.c) = 0

theorem event_eq (Z : D.Family) (M : J) (x : Mask A) (s : J → Bool) :
    miss (D.mark j) x * ind (event Z q M x s) = lower Z q M x s * high q x s := by
  have eq : miss (D.mark j) x * ind (event Z q M x s) = ind (event Z q M x s) := by
    by_cases hit : event Z q M x s
    · have hj : x (D.mark j) = 0 := by
        rw [q.pair,map_add,hit.2.2.2.2.1,hit.2.2.2.2.2,zero_add]
      simp [miss,ind,hj]
    simp [ind,hit]
  rw [eq]
  simp only [lower,base,high,event,miss,ind_and]
  ring

include reg hh lt e in
theorem mass (Z : D.Family) : 1/128 ≤ D.chargeMean j (fun x s => ind (event Z q M x s)) := by
  let r := ![D.value q.i q.b,D.value q.k q.c,D.value j true]
  let jr := ![q.k,j,q.i]
  have hr : D.HighRows (D.ht q.i) r :=
    highRows3 (D.top _ _) (D.top _ _) (D.top _ _) q.earlier q.below (D.bound _) le_rfl
  have hj : ∀ t, D.ht q.i ≤ D.ht (jr t) := by
    have h := q.earlier
    have h' := q.below
    intro t
    fin_cases t <;> simp [jr] <;> omega
  let g : (Fin 3 → F) → (Fin 3 → Bool) → ℝ := fun w t =>
    ind (t 0 = !q.c) * (ind (t 2 = q.b) * (ind (w 0 = 0) * ind (w 1 = 0)))
  have he : D.mean (fun x s => lower Z q M x s * high q x s) =
      D.mean (lower Z q M) * D.mean (high q) :=
    D.mean_mul_readable (lower_readable reg hh q lt e Z) hr jr (inj_kji3 q) hj g
  have hm := mul_le_mul (lower_mass reg hh q lt e Z) (high_mass reg q) (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 1/16).trans (lower_mass reg hh q lt e Z))
  unfold chargeMean
  simp_rw [event_eq]
  rw [he]
  linarith only [hm]

#print axioms mass
end Reservations.Selection.System.Transfer.Third
