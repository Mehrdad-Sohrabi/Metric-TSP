import RecursiveTSP.Pricing

/-!
# Activation, parity and independent proposals

Fix the sampled tree. Every change is specified before any coins are
drawn. A proposal changes a count by a sum of site contributions. If
activating that proposal alone gives an even count, then the probability
of activation and even parity together is at least a quarter. The final
factor of two comes from two-coloring the directed conflicts.
-/

noncomputable section
namespace RecursiveTSP.Activation
open Finset
variable {k : ℕ}

abbrev Bits (k : ℕ) := Fin k → Bool

def onlyBit (i : Fin k) : Bits k := fun j => decide (j = i)

private def toggle (i : Fin k) : Bits k ≃ Bits k where
  toFun b j := if j = i then !(b j) else b j
  invFun b j := if j = i then !(b j) else b j
  left_inv b := by ext j; by_cases h : j = i <;> simp [h]
  right_inv b := by ext j; by_cases h : j = i <;> simp [h]

private theorem toggle_eq (i : Fin k) (b : Bits k) : (toggle i b) i = !(b i) := by
  simp [toggle]

private theorem toggle_ne {i j : Fin k} (h : i ≠ j) (b : Bits k) :
    (toggle j b) i = b i := by
  simp [toggle,h]

private theorem even_sum_congr (F : Finset (Fin k)) (f g : Fin k → ℕ)
    (h : ∀ i ∈ F, Even (f i) ↔ Even (g i)) :
    Even (∑ i ∈ F, f i) ↔ Even (∑ i ∈ F, g i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [sum_insert hi, sum_insert hi, Nat.even_add, Nat.even_add,
      h i (mem_insert_self _ _), ih (fun j hj => h j (mem_insert_of_mem hj))]

private theorem active_half (i : Fin k) (u : ℝ) :
    2 * (∑ b : Bits k, if b i then u else 0) = ∑ _b : Bits k, u := by
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [← (toggle i).sum_comp]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [toggle_eq]
  cases b i <;> simp

/-- An active proposal either always passes the parity test or another
bit pairs passing and failing assignments of equal probability. -/
theorem parity_quarter (i : Fin k) (N : Bits k → ℕ) (base : ℕ)
    (a : Fin k → Bool → ℕ)
    (hadd : ∀ b, N b = base + ∑ j, a j (b j))
    (hone : Even (N (onlyBit i))) (w : ℝ) (hw : 0 ≤ w) :
    (∑ _b : Bits k, w) ≤ 4 * (∑ b : Bits k, if b i ∧ Even (N b) then w else 0) := by
  have pair : ∃ τ : Bits k ≃ Bits k, ∀ b, b i = true →
      τ b i = true ∧ (Even (N b) ∨ Even (N (τ b))) := by
    by_cases h : ∃ j, j ≠ i ∧ ¬(Even (a j false) ↔ Even (a j true))
    · obtain ⟨j,hji,hj⟩ := h
      refine ⟨toggle j, fun b hb => ⟨(toggle_ne hji.symm b).trans hb, ?_⟩⟩
      have heq : (∑ l ∈ univ.erase j, a l (toggle j b l)) =
          ∑ l ∈ univ.erase j, a l (b l) :=
        sum_congr rfl fun l hl => by rw [toggle_ne (mem_erase.mp hl).1]
      rw [hadd, hadd, ← sum_erase_add _ _ (mem_univ j),
        ← sum_erase_add _ (fun l => a l (toggle j b l)) (mem_univ j), heq, toggle_eq]
      simp only [Nat.even_add]
      cases b j <;> simp only [Bool.not_false, Bool.not_true] <;> tauto
    · refine ⟨Equiv.refl _, fun b hb => ⟨hb, Or.inl ?_⟩⟩
      have heq : Even (∑ j, a j (b j)) ↔ Even (∑ j, a j (onlyBit i j)) := by
        refine even_sum_congr _ _ _ fun j _ => ?_
        by_cases hji : j = i
        · simp [hji,hb,onlyBit]
        have ha : Even (a j false) ↔ Even (a j true) :=
          Classical.byContradiction fun hf => h ⟨j,hji,hf⟩
        cases hb' : b j <;> simp [onlyBit,hji,ha]
      rw [hadd, Nat.even_add, heq, ← Nat.even_add, ← hadd]
      exact hone
  obtain ⟨τ,hτ⟩ := pair
  let f := fun b : Bits k => if b i ∧ Even (N b) then w else 0
  have hf (b) : 0 ≤ f b := ite_nonneg hw le_rfl
  have hsum : (∑ b : Bits k, if b i then w else 0) ≤ ∑ b, f b + ∑ b, f (τ b) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    by_cases hb : b i = true
    · rw [ite_eq_left hb]
      obtain ⟨ht,he|he⟩ := hτ b hb
      · rw [show f b = w from ite_eq_left (And.intro hb he)]
        exact le_add_of_nonneg_right (hf _)
      · rw [show f (τ b) = w from ite_eq_left (And.intro ht he)]
        exact le_add_of_nonneg_left (hf _)
    · rw [ite_eq_right hb]
      exact add_nonneg (hf _) (hf _)
  rw [τ.sum_comp] at hsum
  rw [← active_half i w]
  change _ ≤ 4 * ∑ b, f b
  linarith

/-- Strict increase of rank and at most one successor suffice for
two-colorability. -/
theorem two_color (r : Fin k → ℕ) (E : Fin k → Fin k → Prop)
    (up : ∀ i j, E i j → r i < r j)
    (uniq : ∀ i j l, E i j → E i l → j = l) (F : Finset (Fin k)) :
    ∃ col : Fin k → Bool, ∀ i ∈ F, ∀ j ∈ F, E i j → col i ≠ col j := by
  classical
  refine Finset.strongInductionOn F ?_
  intro F ih
  ·
    rcases F.eq_empty_or_nonempty with rfl | hn
    · exact ⟨fun _ => false, by simp⟩
    obtain ⟨i,hi,hmin⟩ := exists_min_image F r hn
    obtain ⟨col,hcol⟩ := ih (F.erase i) (erase_ssubset hi)
    have hex : ∃ c : Bool, ∀ j, E i j → c ≠ col j := by
      by_cases h : ∃ j, E i j
      · obtain ⟨j,hj⟩ := h
        refine ⟨!(col j), fun l hl => ?_⟩
        rw [uniq i l j hl hj]
        cases col j <;> decide
      · exact ⟨false, fun j hj => (h ⟨j,hj⟩).elim⟩
    obtain ⟨c,hc⟩ := hex
    refine ⟨fun j => if j = i then c else col j, ?_⟩
    intro j hj l hl h
    have hli : l ≠ i := fun he => not_lt_of_ge (hmin j hj) (he ▸ up j l h)
    dsimp only
    rw [ite_eq_right hli]
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact hc l h
    · rw [ite_eq_right hji]
      exact hcol j (mem_erase.mpr ⟨hji,hj⟩) l (mem_erase.mpr ⟨hli,hl⟩) h

/-- Simultaneous choice of active sites and a conflict-free set of
eligible sites, paying for all active changes even when not reserved. -/
theorem select (r : Fin k → ℕ) (E : Fin k → Fin k → Prop)
    (up : ∀ i j, E i j → r i < r j)
    (uniq : ∀ i j l, E i j → E i l → j = l)
    (N : Fin k → Bits k → ℕ) (base : Fin k → ℕ) (a : Fin k → Fin k → Bool → ℕ)
    (hadd : ∀ i b, N i b = base i + ∑ j, a i j (b j))
    (hone : ∀ i, Even (N i (onlyBit i)))
    (w d : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ (b : Bits k) (D : Finset (Fin k)),
      (∀ i ∈ D, b i = true ∧ Even (N i b)) ∧
      (∀ i ∈ D, ∀ j ∈ D, ¬E i j) ∧
      (∑ i, (w i / 8 - d i / 2)) ≤ (∑ i ∈ D, w i) - ∑ i, if b i then d i else 0 := by
  classical
  let gain := fun (b : Bits k) i =>
    (if b i ∧ Even (N i b) then w i else 0) / 2 - (if b i then d i else 0)
  have avg : (∑ _b : Bits k, ∑ i, (w i / 8 - d i / 2)) ≤ ∑ b, ∑ i, gain b i := by
    rw [sum_comm, sum_comm (f := gain)]
    refine sum_le_sum fun i _ => ?_
    simp only [gain, sum_sub_distrib, ← sum_div]
    linarith only [active_half i (d i),
      parity_quarter i (N i) (base i) (a i) (hadd i) (hone i) (w i) (hw i)]
  obtain ⟨b,-,hb⟩ := exists_le_of_sum_le univ_nonempty avg
  let F := univ.filter fun i => b i ∧ Even (N i b)
  obtain ⟨col, hcol⟩ := two_color r E up uniq F
  have half : ∃ D ⊆ F, (∀ i ∈ D, ∀ j ∈ D, col i = col j) ∧
      (∑ i ∈ F, w i) / 2 ≤ ∑ i ∈ D, w i := by
    have hadd' := sum_filter_add_sum_filter_not F (fun i => col i = true) w
    by_cases h : (∑ i ∈ F, w i) / 2 ≤ ∑ i ∈ F with col i = true, w i
    · refine ⟨_, filter_subset _ _, ?_, h⟩
      intro i hi j hj
      exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    · refine ⟨F.filter (fun i => ¬col i = true), filter_subset _ _, ?_, by linarith⟩
      intro i hi j hj
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      simp only [Bool.not_eq_true] at hi' hj'
      exact hi'.trans hj'.symm
  obtain ⟨D,hD,hmono,hhalf⟩ := half
  refine ⟨b,D,fun i hi => (mem_filter.mp (hD hi)).2,
    fun i hi j hj h => hcol i (hD hi) j (hD hj) h (hmono i hi j hj), ?_⟩
  refine hb.trans ?_
  simp only [gain, sum_sub_distrib, ← sum_div]
  refine sub_le_sub ?_ le_rfl
  simpa only [F, sum_filter] using hhalf

end RecursiveTSP.Activation
