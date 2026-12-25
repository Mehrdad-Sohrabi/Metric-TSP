import RecursiveTSP.Sampling
import RecursiveTSP.SecondMoment
import RecursiveTSP.Threshold

/-!
# Integrality ratio with the actual subtour optimum in the denominator

The multiplicative inequality is also proved when the LP optimum is zero.
The ratio uses only instances with positive LP optimum.
-/
noncomputable section
namespace RecursiveTSP
open Finset TSPGap
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ}

def lpValues (c : Sym2 (Fin n) → ℝ) : Set ℝ :=
  {v | ∃ x ∈ subtourLP n, lpCost c x = v}

def tourValues (c : Sym2 (Fin n) → ℝ) : Set ℝ :=
  {v | ∃ (i : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk i i),
      w.IsHamiltonianCycle ∧ tourCost c w = v}

def lpOpt (c : Sym2 (Fin n) → ℝ) : ℝ := sInf (lpValues c)
def tourOpt (c : Sym2 (Fin n) → ℝ) : ℝ := sInf (tourValues c)

/-- Pointwise version, including all nonoptimal LP points. -/
def RoundsAt (c : Sym2 (Fin n) → ℝ) (r : ℝ) : Prop :=
  ∀ x ∈ subtourLP n, TourLE c (r * lpCost c x)

def target : ℝ := 3 / 2 - 1 / 10 ^ 7

theorem target_eq : target = 3 / 2 - 1e-7 := by norm_num [target]

theorem lp_nonempty (hn : 3 ≤ n) (c : Sym2 (Fin n) → ℝ) : (lpValues c).Nonempty := by
  let x := fun _ : Sym2 (Fin n) => (2 : ℝ) / ((n : ℝ) - 1)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) - 1 := by linarith
  have cuts (S : Finset (Fin n)) : cutSum x S =
      (S.card : ℝ) * ((n : ℝ) - S.card) * 2 / ((n : ℝ) - 1) := by
    rw [cutSum_eq_pairSum]
    simp only [pairSum, x, sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin]
    rw [Nat.cast_sub (by simpa using card_le_univ S : S.card ≤ n)]
    ring
  refine ⟨lpCost c x,x,⟨fun _ => div_nonneg (by norm_num) hpos.le,?_,?_⟩,rfl⟩
  · intro v
    rw [cuts, card_singleton, Nat.cast_one, one_mul, mul_comm _ (2 : ℝ), mul_div_cancel_right₀ _ hpos.ne']
  · intro S hS hV
    have hlo : 1 ≤ (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
    have hlt := card_lt_univ_of_notMem (not_forall.mp (mt (fun h => eq_univ_of_forall h) hV)).choose_spec
    rw [Fintype.card_fin] at hlt
    have hhi : (S.card : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    rw [cuts, le_div_iff₀ hpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ (n : ℝ) - S.card - 1 by linarith)]

theorem tourOpt_le (hc : IsMetric c) {b : ℝ} (h : TourLE c b) : tourOpt c ≤ b := by
  have hb : BddBelow (tourValues c) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i,w,_,rfl⟩
    refine List.sum_nonneg ?_
    intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    exact hc.nonneg e
  obtain ⟨i,w,hw,hcost⟩ := h
  exact (csInf_le hb (show tourCost c w ∈ tourValues c from ⟨i,w,hw,rfl⟩)).trans hcost

theorem RoundsAt.opt {r : ℝ} (h : RoundsAt c r) (hn : 3 ≤ n) (hc : IsMetric c)
    (hr : 0 < r) : tourOpt c ≤ r * lpOpt c := by
  rw [mul_comm, ← div_le_iff₀ hr]
  refine le_csInf (lp_nonempty hn c) ?_
  rintro _ ⟨x,hx,rfl⟩
  rw [div_le_iff₀ hr, mul_comm]
  exact tourOpt_le hc (h x hx)

/-- The unconditional size-dependent inequality between optima. -/
theorem size_opt (hn : 3 ≤ n) (hc : IsMetric c) :
    tourOpt c ≤ (3 / 2 - 1 / (n : ℝ)) * lpOpt c := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine RoundsAt.opt (fun _ hx => finite_bound hn hc hx) hn hc ?_
  rw [sub_pos, div_lt_iff₀ (by linarith : 0 < (n : ℝ))]
  linarith

theorem target_opt (hn : 3 ≤ n) (hc : IsMetric c) (hsize : n ≤ 10000000) :
    tourOpt c ≤ target * lpOpt c := by
  rw [target_eq]
  exact RoundsAt.opt (fun _ hx => ten_million hn hc hx hsize) hn hc (by norm_num)

/-- Supremum over metric instances of the given sizes, restricted to positive LP cost. -/
def ratios (sizes : Set ℕ) : Set ℝ :=
  {q | ∃ n ∈ sizes, 3 ≤ n ∧ ∃ c : Sym2 (Fin n) → ℝ, IsMetric c ∧
         0 < lpOpt c ∧ tourOpt c / lpOpt c = q}

def integralityRatio (sizes : Set ℕ) := sSup (ratios sizes)

theorem ratio_le {r : ℝ} (hr : 0 ≤ r) {sizes : Set ℕ}
    (h : ∀ n ∈ sizes, 3 ≤ n → ∀ c : Sym2 (Fin n) → ℝ, IsMetric c →
      tourOpt c ≤ r * lpOpt c) : integralityRatio sizes ≤ r := by
  rcases (ratios sizes).eq_empty_or_nonempty with he | he
  · simpa [integralityRatio, he] using hr
  apply csSup_le he
  rintro _ ⟨m,hm,hn,c,hc,hpos,rfl⟩
  exact (div_le_iff₀ hpos).mpr (h m hm hn c hc)

/-- The supremum for the dimension range where 1/n is enough. -/
theorem ten_million_ratio :
    integralityRatio (Set.Iic 10000000) ≤ 3 / 2 - 1 / 10 ^ 7 :=
  ratio_le (by norm_num) (fun _ hs hn _ hc => target_opt hn hc hs)

end RecursiveTSP
