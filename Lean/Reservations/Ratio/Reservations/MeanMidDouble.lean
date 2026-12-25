import Reservations.MeanHighAll

/-!
# Double lower donors with the upper mark outside their panel span (`m < l`)

The analogue of `fresh_of_not_span` / `meanBounds_mid_span` for any lower panel of the form
"own slot (top `l`) adjoined to fresh rows below `l`" (`fresh_adjoin_not_span`), and its instance
for a doubly represented lower donor (layouts `31x`, `32x`, `33x`): when `m < l` and `h_i` is not in
the span of the double's rows below `l`, the lower donor is unrestricted and both `MeanBounds`
fields hold for `α ≤ 128` (`E(S | J_C) ≥ 3/8`) and `β ≤ 56` (`meanBounds_mid_span_double`).
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- **Freshness from the span condition, for any lower panel** "own slot adjoined to fresh rows
below `l`". -/
theorem fresh_adjoin_not_span {j : J} (q : D.SinglePair j) {R₀ : Type} [Fintype R₀]
    {r₀ : R₀ → A} (pf : D.Fresh r₀) (plow : ∀ t, D.Below (D.ht q.i) (r₀ t)) {a : A}
    (ta : D.Top (D.ht q.i) a) {m : ℕ} (top : D.Top m (D.mark q.k)) (hml : m < D.ht q.i)
    (hspan : ∀ u : R₀ → F, combination r₀ u ≠ D.mark q.k) (b : Bool) :
    D.Fresh (Sum.elim (adjoin a r₀) ![D.mark q.k, D.value q.k q.c, D.value j b]) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have t₁ := D.top q.k q.c
  have t₂ := D.top j b
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change (∑ i, u i • Sum.elim (adjoin a r₀) ![D.mark q.k, D.value q.k q.c, D.value j b] i) = 0
      at hu
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fin.sum_univ_three] at hu
    simp only [Sum.elim_inl, Sum.elim_inr, adjoin, Option.elim, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hu
    have ha2 : D.test (D.ht j) a = 0 := ta.1 _ (by omega)
    have ha1 : D.test (D.ht q.k) a = 0 := ta.1 _ (by omega)
    have hr2 : ∀ t, D.test (D.ht j) (r₀ t) = 0 := fun t => plow t _ (by omega)
    have hr1 : ∀ t, D.test (D.ht q.k) (r₀ t) = 0 := fun t => plow t _ (by omega)
    have hrl : ∀ t, D.test (D.ht q.i) (r₀ t) = 0 := fun t => plow t _ le_rfl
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
        change (∑ t, u (Sum.inl (some t)) • r₀ t) = D.mark q.k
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
  · have nj := D.bound j
    rintro ((_ | i) | i)
    · exact below_of_top_lt ta (by omega)
    · exact pf.bounded i
    · fin_cases i
      · exact below_of_top_lt top (by omega)
      · exact below_of_top_lt t₁ (by omega)
      · exact below_of_top_lt t₂ nj

variable [Fintype J]

/-- **Both mean bounds at a double lower donor with `h_i` outside its panel span** (`m < l`), for
`α ≤ 128`, `β ≤ 56`. -/
theorem meanBounds_mid_span_double (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {P : D.Doubled q.i}
    (hZ : Z q.i = .double P) {m : ℕ} (top : D.Top m (D.mark q.k)) (hml : m < D.ht q.i)
    (hspan : ∀ u : Option (Fin 4) → F,
      combination (D.singleRows P.i P.k P.l P.d P.b P.c) u ≠ D.mark q.k)
    (hα : (w.numbers j).α ≤ 128) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have k1 : D.ht P.k < D.ht P.i := P.lt
  have k2 : D.ht P.l < D.ht P.i := P.lt'
  have k3 : D.ht P.i < D.ht q.i := P.top
  have plow : ∀ t, D.Below (D.ht q.i) (D.singleRows P.i P.k P.l P.d P.b P.c t) := by
    intro t
    rcases t with _ | t
    · exact below_of_top_lt (D.top P.i P.d) k3
    · exact D.pair_lower P.b P.c (by omega) (by omega) t
  have fr : D.Fresh (Sum.elim (freeDoubleAt hh hZ).rows
      ![D.mark q.k, D.value q.k q.c, D.value j b]) :=
    fresh_adjoin_not_span q (D.single_fresh hh P.ne P.lt P.lt' P.d P.b P.c) plow
      (D.top q.i P.zero) top hml hspan b
  have h300 : 300 ≤ number (Z q.i).code := by rw [hZ]; exact code_double P
  have hcode : number (Z q.i).code ≠ 0 := by omega
  have hfl : ∀ x s, x (D.mark q.i) = 0 → s q.i ≠ q.b →
      ¬ (number (Z q.i).code = 100 ∧ ((Z q.i).item x s).key = 33) → 0 ≤ w.floor q.i q.b x s :=
    fun x s _ _ h33 => w.floor_nonneg q.i q.b x s h33
  have hC := meanC_rows_free reg hh Z w q hpc (freeDoubleAt hh hZ) hcode b C fr hfl
  have hB := meanB_rows_free reg hh Z w q hpc (freeDoubleAt hh hZ) hcode b C fr hfl
  have hl : lowC (Z q.i).code = 3/8 := by
    unfold lowC
    rw [ite_eq_right (by omega)]
  rw [hl] at hC
  constructor
  · unfold Totals.takeC
    linarith
  · unfold Totals.takeB
    linarith

end Reservations.Selection.System
