import Reservations.PaperWitnessXor

/-!
# Accounting for the extra conditioning gain in §13

Only the sum of the two witness losses and twice the residual test
charge matters. This refinement of `high_price` can exploit the better
conditioned union when the two witness bits are not complementary.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1700000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

structure NetPrice (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) (r : ℝ) : Prop where
  flip : ∀ x s, V x (flip q.i s) ↔ V x s
  excl : ∀ x s, ind (D.ExclAt (D.paperRule T) x s q.k q.c) ≤
    ind (V x s) + D.testRem T V q.k q.c x s
  net : D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, ind (V x s)) +
    D.E 0 (fun x => (1 - miss (D.mark q.i) x) * (miss (D.mark q.k) x * ∑ s, ind (V x s))) +
    2*D.testCostP T V q.k q.c ≤ (3/4 - 4*r)*samples J

theorem net_price (hh : D.Distinct) (g : D.Regular)
    (T : PaperTests J A) (P : D.DescentA T) {j : J} (q : D.SinglePair j)
    (hu : ({D.value q.k q.c} : Finset A) ∈ T.excl j)
    (ha : ({D.value q.i q.b} : Finset A) ∈ T.excl j)
    (V : Mask A → (J → Bool) → Prop) {r : ℝ} (cost : D.NetPrice T q V r)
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
  have cond := cost.net
  simp only [← mul_assoc] at cond h
  linarith only [h,charge,cond]


theorem HighPrice.net_price {D : System I J A} {T : PaperTests J A} {j : J}
    {q : D.SinglePair j} {V : Mask A → (J → Bool) → Prop} {r s : ℝ}
    (h : D.HighPrice T q V r) (le : s ≤ r) : D.NetPrice T q V s := by
  refine ⟨h.flip,h.excl,?_⟩
  linarith only [h.cost,h.conditioned,mul_le_mul_of_nonneg_right le (samples_pos (J:=J)).le]

theorem improved_price (hh : D.Distinct) (g : D.Regular)
    {T : PaperTests J A} {j m a : J} {q : D.SinglePair j}
    {u v : Bool} {r : ℝ} (am : D.ht a < D.ht m) (mk : D.ht m < D.ht q.i)
    (price : D.HighPrice T q (D.designPair m a u v) r)
    (nk : D.mark m + D.mark a ≠ D.mark q.i)
    (ns : D.mark m + D.mark a ≠ D.mark q.k + D.mark q.i) :
    D.NetPrice T q (D.designPair m a u v) (r+1/256) := by
  refine ⟨price.flip,price.excl,?_⟩
  have h := D.design_improved hh g u v (D.ht_ne am) (D.ht_ne (mk.trans q.earlier))
    (D.ht_ne (am.trans (mk.trans q.earlier))) (D.ht_ne q.earlier) nk ns
  linarith only [h,price.cost]

namespace SelectiveScan
variable {D} [Fintype Ω] (M : D.SelectiveScan Ω)

theorem net_avg (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) {r : ℝ}
    (hcost : ∀ ω, ∃ V, D.NetPrice (M.tests ω) q V r) (b : Bool) :
    r + 3/64 ≤ M.gain j b := by
  have hz := D.homAll_descP hh g.complete M.w M.tests M.nonnegative M.unit M.descent
    S.singles S.doubles S.unrep q.i q.b (D.mark_below q.k) (hh.nz q.k)
    (fun he => q.earlier.ne (congrArg D.ht (hh.inj he).symm))
  let Z := fun ω => D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
    D.massR (D.paperRule (M.tests ω)) x (D.value q.i q.b))
  change 3*samples J ≤ 64*∑ ω, M.w ω * Z ω at hz
  have h : 3/64 ≤ (∑ ω, M.w ω * Z ω)/samples J := by
    rw [le_div_iff₀ samples_pos]
    linarith only [hz]
  calc
    r + 3/64 ≤ r + (∑ ω, M.w ω * Z ω)/samples J := add_le_add_right h _
    _ = ∑ ω, M.w ω * (r + Z ω / samples J) := by
      simp only [mul_add,sum_add_distrib,←sum_mul,M.unit,one_mul,←mul_div_assoc,
        ←sum_div]
    _ ≤ M.gain j b := by
      apply sum_le_sum
      intro ω _
      obtain ⟨V,hV⟩ := hcost ω
      exact mul_le_mul_of_nonneg_left
        (D.net_price hh g _ (M.descent ω) q (S.upper _ q ω) (S.lower _ q ω) V hV b)
        (M.nonnegative ω)

end SelectiveScan
end Reservations.Selection.System
