import Reservations.ZeroTodayContact
import Reservations.ZeroTodayMoments

/-!
# §13. A two-unit single-neighbor coefficient

In the zero regime only one orientation can be live. The finite table
keeps one copy of its indicator there and two copies in the other
regime. The top mark is required to be outside the two lower planes.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData.Rebate
open Finset Parity LocalBits Classical Signed.Table Isolated
set_option maxHeartbeats 5200000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false

def halfGrid (w : Option (Option (Fin 4)) → F) (s : Coins) :=
  (if w (some none) = 0 then 1 else 2) * planeGrid w s

theorem half_sum : (∑ w, ∑ s, halfGrid w s) ≤ 32 := by decide +kernel

theorem pay_same : ∀ p : F, ∀ w : Base, ∀ s t : Coins,
    s 2 = t 2 → pay p 0 w s = pay p 0 w t := by decide +kernel

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {k i : J} {b : Bool} {q : D.SinglePair k}

def readHalf (q : D.SinglePair k) (i : J) (b : Bool) (x : Mask A) (s : J → Bool) : ℝ :=
  (halfGrid (observe (adjoin (D.value q.k q.c) (adjoin (D.mark q.k) (D.pairRows q.i i q.b b))) x)
    (fun t => decide (s (ids q i t) = tags q b t)) : ℝ)

theorem half_bound (complete : D.Coordinates) (lt : D.ht i < D.ht q.k) (ne : q.i ≠ i)
    (fr : D.Fresh (adjoin (D.mark q.k) (D.pairRows q.i i q.b b))) :
    16 * D.mean (readHalf q i b) ≤ 1 := by
  have h0 := D.adjoin_fresh fr (D.top q.k q.c) (D.bound _)
    (by
      rintro (_|t)
      · exact D.mark_lower _
      exact D.pair_lower _ _ q.earlier lt t)
  have hf : Function.Injective (ids q i) := D.classify3 ne q.earlier lt
  let f := fun w t => (halfGrid w t : ℝ)
  have h := D.oriented_table complete h0 (ids q i) hf (tags q b) f
  change D.mean (readHalf q i b) = _ at h
  have cap : tally f ≤ 32 := by
    simp only [f,tally,← Nat.cast_sum]
    refine (le_of_eq ?_).trans ((Nat.cast_le.mpr half_sum).trans (by norm_num))
    apply congrArg Nat.cast
    refine sum_congr (by ext t; simp) fun z _ => ?_
    exact sum_congr (by ext t; simp) (fun _ _ => rfl)
  rw [h]
  norm_num
  linarith only [cap]

theorem zero_flip (lt : D.ht i < D.ht q.k) {x : Mask A} (s : J → Bool)
    (zero : x (D.mark q.k) = 0) : readHalf q i b x (flip q.k s) = readHalf q i b x s := by
  let code := fun (s : J → Bool) (t : Fin 3) => decide (s (ids q i t) = tags q b t)
  have eq : code (flip q.k s) 2 = code s 2 := by
    have neq : i ≠ q.k := fun h => lt.ne (congrArg D.ht h)
    simp [code,ids,flip,neq,tags]
    rfl
  unfold readHalf halfGrid
  congr 2
  change pay (x (D.value q.k q.c)) (x (D.mark q.k)) (observe (D.pairRows q.i i q.b b) x)
    (code (flip q.k s)) = pay (x (D.value q.k q.c)) (x (D.mark q.k))
    (observe (D.pairRows q.i i q.b b) x) (code s)
  rw [zero]
  exact pay_same _ _ _ _ eq

theorem one_payment {x : Mask A} {s : J → Bool} (e : survives q i b x s) :
    readHalf q i b x s = if x (D.mark q.k) = 0 then 1 else 2 := by
  have eq : planeGrid
      (observe (adjoin (D.value q.k q.c) (adjoin (D.mark q.k) (D.pairRows q.i i q.b b))) x)
      (fun t => decide (s (ids q i t) = tags q b t)) = 1 := remaining e
  unfold readHalf halfGrid
  rw [eq,mul_one]
  change ((if x (D.mark q.k) = 0 then 1 else 2 : ℕ) : ℝ) = _
  split <;> norm_num

theorem paired_cost (complete : D.Coordinates) (lt : D.ht i < D.ht q.k) (ne : q.i ≠ i)
    (fr : D.Fresh (adjoin (D.mark q.k) (D.pairRows q.i i q.b b)))
    {E : Mask A → (J → Bool) → Prop} (covers : ∀ x s,E x s → survives q i b x s)
    (disj : ∀ x s,E x s → E x (flip q.k s) → x (D.mark q.k) ≠ 0) :
    64 * D.mean (fun x s => ind (E x s)) ≤ 2 := by
  have point (x : Mask A) (s : J → Bool) :
      2 * (ind (E x s) + ind (E x (flip q.k s))) ≤ readHalf q i b x s + readHalf q i b x (flip q.k s) := by
    have nn (s) : 0 ≤ readHalf q i b x s := Nat.cast_nonneg _
    by_cases h : x (D.mark q.k) = 0
    · rw [zero_flip lt s h]
      by_cases y : E x s
      · have e := one_payment (covers x s y)
        have z : ¬ E x (flip q.k s) := fun z => disj x s y z h
        norm_num [ind,y,z,e,h]
      by_cases z : E x (flip q.k s)
      · have e := one_payment (covers x _ z)
        rw [zero_flip lt s h] at e
        norm_num [ind,y,z,e,h]
      rw [ind_zeroP y,ind_zeroP z];linarith only [nn s]
    have le (s) : 2 * ind (E x s) ≤ readHalf q i b x s := by
      by_cases y : E x s
      · rw [one_payment (covers x s y),ind_oneP y,ite_eq_right h];norm_num
      rw [ind_zeroP y,mul_zero]
      exact nn s
    rw [mul_add]
    exact add_le_add (le s) (le _)
  have bound := D.mean_mono point
  rw [D.mean_mul,D.mean_add,D.mean_add,D.mean_flip q.k (fun x s => ind (E x s)),
    D.mean_flip q.k (readHalf q i b)] at bound
  linarith only [bound,half_bound complete lt ne fr]

end Reservations.Selection.System.Transfer.ZeroData.Rebate
#print axioms Reservations.Selection.System.Transfer.ZeroData.Rebate.paired_cost
