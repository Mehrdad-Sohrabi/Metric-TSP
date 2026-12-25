import Reservations.MeanMid
import Reservations.RawLink

/-!
# The type-one lower donor under the normal `(1,1,1)` (Draft 7598–7601, 7629–7630)

Notation of `CaseSplit`/`MeanMid`: lower donor `q.i` (slot `a`, index `l`) with single pair `q'`
(`h_a = c1 + c2`, `c1 = value q'.i q'.b`, `c2 = value q'.k q'.c`), upper mark `h_i = mark q.k` of
top `m`. The raw panel bits of the lower donor are `z = [c1]`, `g = [h_c1]`, `d = [h_c2]`
(`rawBitsS`).

* `normal7_100c_sums` (kernel): restricted to the raw classes with `z + g + d` even, the clipped
  samples of layout `100` in own state C sum to `100000000700` over `16` of the `32` entries, for
  both orientations.
* `lower100_normal7`: hence, for every singly represented owner of layout `100` in own state C,
  the conditional mean of its table source given `[c1 + h_c1 + h_c2] = 0` is exactly
  `1000000007/8000000000` (just above `1/8`; unrestricted it is at least `1/4`).
  This is the lower donor's own contribution when `h_i = c1' + h_c2`.
* `fresh_of_not_span`: the lower panel is unrestricted on `J_C` (the freshness used by
  `meanC_rows_free`, `meanB_rows_free`) as soon as `m < l` and `h_i` is not in the span of the four
  lower pair rows;
* `span_cases_high`: if the lower mark's top is above `m` (`m < ht q'.k`) and `h_i` is in that
  span, then `h_i` is `c1 + h_c2`, `h_c1 + h_c2` or `c1 + h_c1 + h_c2` (the first one is the paired
  case);
* `meanBounds_mid_span`: both `MeanBounds` fields (`α ≤ 64`, `β ≤ 56`) at a type-one owner with a
  single lower donor, `m < l`, and `h_i` outside the span of the lower pair rows.
-/

noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table LocalBits
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-- Even parity of the three raw panel bits `z + g + d` (the normal `(1,1,1)`). -/
def evenZGD (c : ℕ) : Bool := (c % 2 + c / 2 % 2 + c / 4 % 2) % 2 == 0

theorem normal7_100c_sums :
    DonorPanels.total (DonorPanels.S100c0.filter (fun e => evenZGD e.1))
        (fun e => DonorPanels.clip e.2.2) = 100000000700 ∧
      (DonorPanels.S100c0.filter (fun e => evenZGD e.1)).length = 16 ∧
      DonorPanels.total (DonorPanels.S100c1.filter (fun e => evenZGD e.1))
        (fun e => DonorPanels.clip e.2.2) = 100000000700 ∧
      (DonorPanels.S100c1.filter (fun e => evenZGD e.1)).length = 16 := by
  decide +kernel

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- **The lower donor under the normal `(1,1,1)`**: at layout `100` in own state C, the table
source has conditional mean `1000000007/8000000000` given `[c1 + h_c1 + h_c2] = 0`. -/
theorem lower100_normal7 [Fintype J] (reg : D.Regular) (hh : D.Distinct) {i : J}
    (q' : D.SinglePair i) (h100 : (Profile.single q').code = .l100) (t : Bool) :
    8 * D.mean (fun x s => if (Profile.single q').addr x s = activeDatum 2 t ∧
        evenZGD (rawBitsS (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x)) = true
      then tableSource (Profile.single q').code ((Profile.single q').read x s) else 0) =
      (1000000007 / 8000000000 : ℝ) *
        (8 * D.mean (fun x s => if (Profile.single q').addr x s = activeDatum 2 t ∧
          evenZGD (rawBitsS (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x)) = true
        then (1:ℝ) else 0)) ∧
    8 * D.mean (fun x s => if (Profile.single q').addr x s = activeDatum 2 t ∧
        evenZGD (rawBitsS (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x)) = true
      then (1:ℝ) else 0) = 1/2 := by
  obtain ⟨h1, h2⟩ := rawLink_samples reg hh q' 2 (Or.inr rfl) t evenZGD
  rw [h1, h2, h100]
  obtain ⟨a0, b0, a1, b1⟩ := normal7_100c_sums
  cases t
  · simp only [sampleS]
    rw [a0, b0]
    norm_num
  · simp only [sampleS]
    rw [a1, b1]
    norm_num

/-- **Freshness from the span condition**: if `m < l` and `h_i` is not in the span of the lower
pair rows, the lower panel rows, `h_i`, `p` and the owner's slot are fresh. -/
theorem fresh_of_not_span (hh : D.Distinct) {j : J} (q : D.SinglePair j) (q' : D.SinglePair q.i)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hml : m < D.ht q.i)
    (hspan : ∀ u : Fin 4 → F, combination (D.pairRows q'.i q'.k q'.b q'.c) u ≠ D.mark q.k)
    (b : Bool) :
    D.Fresh (Sum.elim (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c)
      ![D.mark q.k, D.value q.k q.c, D.value j b]) := by
  have e1 : D.ht q'.i < D.ht q'.k := q'.earlier
  have e2 : D.ht q'.k < D.ht q.i := q'.below
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have ne : q'.i ≠ q'.k := fun e => by rw [e] at e1; exact lt_irrefl _ e1
  have pf := D.pair_fresh hh ne q'.b q'.c
  have plow : ∀ t, D.Below (D.ht q.i) (D.pairRows q'.i q'.k q'.b q'.c t) :=
    D.pair_lower q'.b q'.c (by omega) e2
  have ta := D.top q.i q'.zero
  have t₁ := D.top q.k q.c
  have t₂ := D.top j b
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change (∑ i, u i • Sum.elim (adjoin (D.value q.i q'.zero) (D.pairRows q'.i q'.k q'.b q'.c))
      ![D.mark q.k, D.value q.k q.c, D.value j b] i) = 0 at hu
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fin.sum_univ_three] at hu
    simp only [Sum.elim_inl, Sum.elim_inr, adjoin, Option.elim, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hu
    have ha2 : D.test (D.ht j) (D.value q.i q'.zero) = 0 := ta.1 _ (by omega)
    have ha1 : D.test (D.ht q.k) (D.value q.i q'.zero) = 0 := ta.1 _ (by omega)
    have hr2 : ∀ t, D.test (D.ht j) (D.pairRows q'.i q'.k q'.b q'.c t) = 0 :=
      fun t => plow t _ (by omega)
    have hr1 : ∀ t, D.test (D.ht q.k) (D.pairRows q'.i q'.k q'.b q'.c t) = 0 :=
      fun t => plow t _ (by omega)
    have hrl : ∀ t, D.test (D.ht q.i) (D.pairRows q'.i q'.k q'.b q'.c t) = 0 :=
      fun t => plow t _ le_rfl
    have h02 : D.test (D.ht j) (D.mark q.k) = 0 := top.1 _ (by omega)
    have h01 : D.test (D.ht q.k) (D.mark q.k) = 0 := top.1 _ (by omega)
    have h0l : D.test (D.ht q.i) (D.mark q.k) = 0 := top.1 _ (by omega)
    have h12' : D.test (D.ht j) (D.value q.k q.c) = 0 := t₁.1 _ (by omega)
    have e2' : u (Sum.inr 2) = 0 := by
      have e := congrArg (D.test (D.ht j)) hu
      simpa [map_add, map_sum, map_smul, ha2, hr2, h02, h12', t₂.2] using e
    have e1' : u (Sum.inr 1) = 0 := by
      have e := congrArg (D.test (D.ht q.k)) hu
      simpa [map_add, map_sum, map_smul, ha1, hr1, h01, t₁.2, e2'] using e
    have ea : u (Sum.inl none) = 0 := by
      have e := congrArg (D.test (D.ht q.i)) hu
      simpa [map_add, map_sum, map_smul, ta.2, hrl, h0l, e1', e2'] using e
    rw [ea, e1', e2'] at hu
    simp only [zero_smul, zero_add, add_zero] at hu
    have e0 : u (Sum.inr 0) = 0 := by
      rcases binary (u (Sum.inr 0)) with h | h
      · exact h
      · exfalso
        rw [h, one_smul] at hu
        apply hspan (fun t => u (Sum.inl (some t)))
        change (∑ t, u (Sum.inl (some t)) • D.pairRows q'.i q'.k q'.b q'.c t) = D.mark q.k
        have h2 := congrArg (· + D.mark q.k) hu
        simp only [zero_add] at h2
        rw [add_assoc, double_zero, add_zero] at h2
        exact h2
    rw [e0, zero_smul, add_zero] at hu
    have hl : (fun t => u (Sum.inl (some t))) = 0 := pf.inj (hu.trans (map_zero _).symm)
    funext i
    rcases i with (_ | i) | i
    · exact ea
    · exact congrFun hl i
    · fin_cases i
      · exact e0
      · exact e1'
      · exact e2'
  · rintro ((_ | i) | i)
    · exact below_of_top_lt ta (by have := D.bound j; omega)
    · exact pf.bounded i
    · have nm : m < D.n := by have := D.bound j; omega
      fin_cases i
      · exact below_of_top_lt top nm
      · exact below_of_top_lt t₁ (by have := D.bound j; omega)
      · exact below_of_top_lt t₂ (D.bound j)

/-- **Which upper marks lie in the lower pair span** when the lower mark's top is above `m`:
only `c1 + h_c2`, `h_c1 + h_c2` and `c1 + h_c1 + h_c2`. -/
theorem span_cases_high (hh : D.Distinct) {j : J} (q : D.SinglePair j) (q' : D.SinglePair q.i)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hk : m < D.ht q'.k) (u : Fin 4 → F)
    (hu : combination (D.pairRows q'.i q'.k q'.b q'.c) u = D.mark q.k) :
    D.mark q.k = D.value q'.i q'.b + D.mark q'.k ∨
      D.mark q.k = D.mark q'.i + D.mark q'.k ∨
      D.mark q.k = D.value q'.i q'.b + D.mark q'.i + D.mark q'.k := by
  have e1 : D.ht q'.i < D.ht q'.k := q'.earlier
  have e2 : D.ht q'.k < D.ht q.i := q'.below
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have hne1 : q.k ≠ q'.i := fun e => by rw [e] at e3; omega
  have hne2 : q.k ≠ q'.k := fun e => by rw [e] at e3; omega
  change (∑ t, u t • D.pairRows q'.i q'.k q'.b q'.c t) = D.mark q.k at hu
  rw [Fin.sum_univ_four] at hu
  simp only [pairRows, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at hu
  -- the coefficient of `c2` vanishes (test at the lower mark's top)
  have u2 : u 2 = 0 := by
    have e := congrArg (D.test (D.ht q'.k)) hu
    have a0 : D.test (D.ht q'.k) (D.value q'.i q'.b) = 0 := (D.top q'.i q'.b).1 _ (by omega)
    have a1 : D.test (D.ht q'.k) (D.mark q'.i) = 0 := D.mark_lower q'.i _ (by omega)
    have a3 : D.test (D.ht q'.k) (D.mark q'.k) = 0 := D.mark_lower q'.k _ le_rfl
    have a4 : D.test (D.ht q'.k) (D.mark q.k) = 0 := top.1 _ (by omega)
    simpa [map_add, map_smul, a0, a1, a3, a4, (D.top q'.k q'.c).2] using e
  rw [u2, zero_smul, add_zero] at hu
  have hv : D.value q'.i q'.b + D.mark q'.i = D.value q'.i (!q'.b) := by
    rw [← D.partner q'.i q'.b, ← add_assoc, double_zero, zero_add]
  rcases binary (u 0) with h0 | h0 <;> rcases binary (u 1) with h1 | h1 <;>
    rcases binary (u 3) with h3 | h3 <;>
    simp only [h0, h1, h3, zero_smul, one_smul, zero_add, add_zero] at hu
  · exact absurd hu.symm (hh.nz q.k)
  · exact absurd (hh.inj hu.symm) hne2
  · exact absurd (hh.inj hu.symm) hne1
  · exact Or.inr (Or.inl hu.symm)
  · exact absurd hu.symm (hh.sep q.k q'.i q'.b)
  · exact Or.inl hu.symm
  · rw [hv] at hu
    exact absurd hu.symm (hh.sep q.k q'.i (!q'.b))
  · exact Or.inr (Or.inr hu.symm)

variable [Fintype J]

/-- **Both mean bounds when the upper mark is outside the lower pair span** (`m < l`, single lower
donor), for `α ≤ 64`, `β ≤ 56`. -/
theorem meanBounds_mid_span (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {q' : D.SinglePair q.i}
    (hZ : Z q.i = .single q') {m : ℕ} (top : D.Top m (D.mark q.k)) (hml : m < D.ht q.i)
    (hspan : ∀ u : Fin 4 → F, combination (D.pairRows q'.i q'.k q'.b q'.c) u ≠ D.mark q.k)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have hcode : number (Z q.i).code ≠ 0 := by rw [hZ]; exact code_single_ne q'
  have fr : D.Fresh (Sum.elim (freeSingleAt hh hZ).rows
      ![D.mark q.k, D.value q.k q.c, D.value j b]) := fresh_of_not_span hh q q' top hml hspan b
  have hfl : ∀ x s, x (D.mark q.i) = 0 → s q.i ≠ q.b →
      ¬ (number (Z q.i).code = 100 ∧ ((Z q.i).item x s).key = 33) → 0 ≤ w.floor q.i q.b x s :=
    fun x s _ _ h33 => w.floor_nonneg q.i q.b x s h33
  have hC := meanC_rows_free reg hh Z w q hpc (freeSingleAt hh hZ) hcode b C fr hfl
  have hB := meanB_rows_free reg hh Z w q hpc (freeSingleAt hh hZ) hcode b C fr hfl
  have hl : (1:ℝ)/4 ≤ lowC (Z q.i).code := by
    unfold lowC
    split_ifs <;> norm_num
  constructor
  · unfold Totals.takeC
    linarith
  · unfold Totals.takeB
    linarith

end System
end Reservations.Selection
