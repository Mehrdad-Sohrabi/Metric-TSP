import Reservations.PaperSingleCounts
import Reservations.PaperStrongZ

/-!
# High witness gains from the actual witness union in §13

The two chosen witness designations are excluded before exposing
the lower donor's sign. All opposite tests are charged only outside
these exclusions. The resulting estimate retains the full contribution
of the lower slot when the upper mark is not active.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

def testRem (T : PaperTests J A) (V : Mask A → (J → Bool) → Prop)
    (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  ∑ c ∈ T.opp j b, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
      D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬V x s)

omit [Fintype J] in
theorem testRem_nonneg (T : PaperTests J A) (V : Mask A → (J → Bool) → Prop)
    (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ D.testRem T V j b x s := sum_nonneg fun _ _ => ind_nonneg _

theorem rem_cost (T : PaperTests J A) (V : Mask A → (J → Bool) → Prop)
    (j : J) (b : Bool) :
    D.E 0 (fun x => miss (D.mark j) x * ∑ s, D.testRem T V j b x s) = D.testCostP T V j b := by
  unfold testRem testCostP
  rw [← D.E_sum]
  congr 1
  funext x
  rw [sum_comm,← mul_sum]

/-- Witness and residual-test estimates needed for the comparison of high pairs. -/
structure HighPrice (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) (r : ℝ) : Prop where
  flip : ∀ x s, V x (flip q.i s) ↔ V x s
  excl : ∀ x s, ind (D.ExclAt (D.paperRule T) x s q.k q.c) ≤
    ind (V x s) + D.testRem T V q.k q.c x s
  conditioned : D.E 0 (fun x => (1 - miss (D.mark q.i) x) * (miss (D.mark q.k) x *
    ∑ s, ind (V x s))) ≤ samples J / 8
  cost : D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, ind (V x s)) +
    2*D.testCostP T V q.k q.c ≤ (5/8 - 4*r)*samples J

theorem high_price (hh : D.Distinct) (g : D.Regular)
    (T : PaperTests J A) (P : D.DescentA T) {j : J} (q : D.SinglePair j)
    (hu : ({D.value q.k q.c} : Finset A) ∈ T.excl j)
    (ha : ({D.value q.i q.b} : Finset A) ∈ T.excl j)
    (V : Mask A → (J → Bool) → Prop) {r : ℝ} (cost : D.HighPrice T q V r)
    (b : Bool) :
    r + D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
      D.massR (D.paperRule T) x (D.value q.i q.b)) / samples J ≤
    D.gainRb (D.paperRule T) j b := by
  let W := fun x s => 1 - ind (V x s)
  let C := fun x s => ind (D.ExclAt (D.paperRule T) x s q.k q.c)
  have w0 (x s) : 0 ≤ W x s := sub_nonneg.mpr (ind_le_one _)
  have eq (x s) : W x (flip q.i s) = W x s := by simp only [W,cost.flip]
  have acc (x s) : miss (D.mark q.k) x * W x s * (1-C x s) ≤
      ind (D.AllowedAt (D.paperRule T) x s q.k q.c) := by
    rw [D.ind_allowedAt]
    have h := mul_nonneg (mul_nonneg (miss_bounds (D.mark q.k) x).1 (ind_nonneg (V x s)))
      (sub_nonneg.mpr (ind_le_one (D.ExclAt (D.paperRule T) x s q.k q.c)))
    unfold W C
    linarith only [h]
  have point (x s) : miss (D.mark q.k) x * W x s * C x s *
      (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b))) ≤
      miss (D.mark q.k) x * D.testRem T V q.k q.c x s := by
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (miss_bounds _ _).1
    by_cases hit : V x s
    · simp only [W,ind_oneP hit,sub_self,zero_mul]
      exact D.testRem_nonneg _ _ _ _ _ _
    have pos : 0 ≤ C x s := ind_nonneg _
    have upper : C x s ≤ D.testRem T V q.k q.c x s := by
      have h := cost.excl x s
      rw [ind_zeroP hit,zero_add] at h
      exact h
    simp only [W,ind_zeroP hit,sub_zero,one_mul]
    exact le_trans (mul_le_of_le_one_right pos (sub_le_self _ (ind_nonneg _))) upper
  have charge : D.E 0 (fun x => ∑ s, miss (D.mark q.k) x * W x s * C x s *
      (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b)))) ≤ D.testCostP T V q.k q.c := by
    rw [← D.rem_cost]
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    rw [mul_sum]
    exact sum_le_sum fun s _ => point x s
  have h := D.hg_xyz_side b hh g.complete T P.toDescentM P.hopp q hu ha W C w0 eq acc
  have part (x) : ∑ s, W x s = samples J - ∑ s, ind (V x s) := by
    simp only [W,sum_sub_distrib,sum_oneP]
  have E : D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, W x s) =
      samples J/2 - D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, ind (V x s)) := by
    simp only [part,mul_sub,D.E_sub,D.E_mul',D.miss_mean,D.fair_mark hh g.complete]
    ring
  have E' : D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) * ∑ s, W x s) =
      samples J /4 - D.E 0 (fun x => (1-miss (D.mark q.i) x) * (miss (D.mark q.k) x *
        ∑ s, ind (V x s))) := by
    have e (x) : miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) * ∑ s, W x s =
        (miss (D.mark q.k) x - miss (D.mark q.k) x * miss (D.mark q.i) x) * samples J -
          (1-miss (D.mark q.i) x) * (miss (D.mark q.k) x * ∑ s, ind (V x s)) := by
      rw [part]
      ring
    simp only [e,D.E_sub,D.E_mul',D.miss_mean,D.fair_mark hh g.complete,
      D.fair_two hh g.complete (D.ht_ne q.earlier)]
    ring
  rw [E,E'] at h
  have hS := samples_pos (J := J)
  field_simp at h ⊢
  have cond := cost.conditioned
  simp only [← mul_assoc] at cond h
  linarith only [h,charge,cost.cost,cond]

end Reservations.Selection.System
