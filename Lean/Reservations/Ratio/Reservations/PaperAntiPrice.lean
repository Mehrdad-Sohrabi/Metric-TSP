import Reservations.PaperAntiFlip

/-!
# Net prices for one-sided exclusions in §13

The ordinary net price extends to exclusions that are more likely
under the designated lower sign. Both versions use the same charge.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1700000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

structure AntiPrice (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) (r : ℝ) : Prop where
  flip : ∀ x s, s q.i = q.b → V x (flip q.i s) → V x s
  excl : ∀ x s, ind (D.ExclAt (D.paperRule T) x s q.k q.c) ≤
    ind (V x s) + D.testRem T V q.k q.c x s
  net : D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, ind (V x s)) +
    D.E 0 (fun x => (1 - miss (D.mark q.i) x) * (miss (D.mark q.k) x * ∑ s, ind (V x s))) +
    2*D.testCostP T V q.k q.c ≤ (3/4 - 4*r)*samples J

theorem anti_price (hh : D.Distinct) (g : D.Regular)
    (T : PaperTests J A) (P : D.DescentA T) {j : J} (q : D.SinglePair j)
    (hu : ({D.value q.k q.c} : Finset A) ∈ T.excl j)
    (ha : ({D.value q.i q.b} : Finset A) ∈ T.excl j)
    (V : Mask A → (J → Bool) → Prop) {r : ℝ} (cost : D.AntiPrice T q V r)
    (b : Bool) :
    r + D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
      D.massR (D.paperRule T) x (D.value q.i q.b)) / samples J ≤
    D.gainRb (D.paperRule T) j b := by
  let W := fun x s => 1 - ind (V x s)
  let C := fun x s => ind (D.ExclAt (D.paperRule T) x s q.k q.c)
  have w0 (x s) : 0 ≤ W x s := sub_nonneg.mpr (ind_le_one _)
  have eq (x s) (h : s q.i = q.b) : W x s ≤ W x (flip q.i s) :=
    sub_le_sub_left (ind_imp (cost.flip x s h)) _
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
  have h := D.anti_xyz b hh g.complete T P.toDescentM P.hopp q hu ha W C w0 eq acc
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


theorem NetPrice.anti {D : System I J A} {T : PaperTests J A} {j : J}
    {q : D.SinglePair j} {V : Mask A → (J → Bool) → Prop} {r : ℝ}
    (h : D.NetPrice T q V r) : D.AntiPrice T q V r :=
  ⟨fun x s _ => (h.flip x s).mp,h.excl,h.net⟩

namespace SelectiveScan
variable {D} [Fintype Ω] (M : D.SelectiveScan Ω)

theorem anti_avg (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) {r : ℝ}
    (hcost : ∀ ω, ∃ V, D.AntiPrice (M.tests ω) q V r) (b : Bool) :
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
        (D.anti_price hh g _ (M.descent ω) q (S.upper _ q ω) (S.lower _ q ω) V hV b)
        (M.nonnegative ω)

theorem anti_sharp_avg (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) {r : ℝ}
    (hz : D.SharpBoundZ M.w M.tests q.i q.b (D.mark q.k))
    (hcost : ∀ ω, ∃ V, D.AntiPrice (M.tests ω) q V r) (b : Bool) :
    r + 7/128 ≤ M.gain j b := by
  let Z := fun ω => D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
    D.massR (D.paperRule (M.tests ω)) x (D.value q.i q.b))
  change 7*samples J ≤ 128*∑ ω, M.w ω * Z ω at hz
  have h : 7/128 ≤ (∑ ω, M.w ω * Z ω)/samples J := by
    rw [le_div_iff₀ samples_pos]
    linarith only [hz]
  calc
    r + 7/128 ≤ r + (∑ ω, M.w ω * Z ω)/samples J := add_le_add_right h _
    _ = ∑ ω, M.w ω * (r + Z ω / samples J) := by
      simp only [mul_add,sum_add_distrib,←sum_mul,M.unit,one_mul,←mul_div_assoc,
        ←sum_div]
    _ ≤ M.gain j b := by
      apply sum_le_sum
      intro ω _
      obtain ⟨V,hV⟩ := hcost ω
      exact mul_le_mul_of_nonneg_left
        (D.anti_price hh g _ (M.descent ω) q (S.upper _ q ω) (S.lower _ q ω) V hV b)
        (M.nonnegative ω)

end SelectiveScan
end Reservations.Selection.System
