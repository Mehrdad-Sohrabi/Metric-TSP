import Reservations.PaperGainOne

/-!
# Bridge: the second comparison with the paper's rule (proposal for `DrawData`)

`Uniform.second_comparison` turns Lean's all-rows pass into the price expression
`7/12 - collapse/3` (marks) and `1/2 + (2 collapse + gain)/12` (slots), and `OwnerPlan`/`DrawData`
then bound `collapse` and `gain` (Clear rule). This file gives the same statement for the
paper's rule, averaged over a family of rules (the optional witness coins), so that the paper-rule
gains (`drawGainP`, `drawGainOne_mixP`) can be used in place of `D.gain`:

* `final_selectionR`: the final span of any **sound** rule (`SoundRule`, e.g. `soundRule_paper`)
  satisfies `Parity.Selection`; `actual_scoreR`: its actual score dominates the selection prices.
* `priceR`, `priceR_eq`: the average selection price under the uniform mask is
  `7/12 + coeff/12 - (2/3) lossR`; `prices_markR`, `prices_slotR`: `7/12 - collapseR/3` and
  `1/2 + (2 collapseR + gainRb b)/12`, where `gainRb j b = 1 - 2 collapseR j - 4 pickedR j b` is
  the gain **per designation** (the paper's tests depend on it; `gainRb j true = gainR j`).
* `second_comparisonP`: there is a functional `y` whose actual score is at least the price
  expression with the **averaged** paper-rule collapse and gains.
* `DrawGainP` (**proposal**): the `loss`, `gainOne`, `gain` fields of `DrawData` for the paper's
  rule, averaged over the family and for both designations.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

/-- The final span of a sound rule satisfies `Parity.Selection` (cf. `final_selection`). -/
theorem final_selectionR (hsound : D.SoundRule ok) (x : Mask A) (s : J → Bool) :
    Parity.Selection D.raw D.p D.v x (D.runR ok x s D.n) := by
  intro j hx
  by_cases hc : D.mark j ∉ pins D.raw (D.runR ok x s (D.ht j)) ∧
      ok j (s j) (D.runR ok x s (D.ht j))
  · have ha : D.AllowedR ok x s j := ⟨hx, hc.1, hc.2⟩
    have mem : D.slot j (s j) ∈ D.runR ok x s D.n := by
      apply D.runR_mono ok x s (D.bound j)
      rw [D.runR_step, ite_eq_left ha]
      exact mem_insert_self _ _
    unfold slot at mem
    split at mem
    · exact Or.inl mem
    · exact Or.inr (Or.inl mem)
  · right; right
    by_cases hz : D.mark j ∈ pins D.raw (D.runR ok x s (D.ht j))
    · exact Or.inl (D.LR_mono ok x s (D.bound j).le hz)
    · right
      have hno : ¬ok j (s j) (D.runR ok x s (D.ht j)) := fun h => hc ⟨hz, h⟩
      obtain ⟨i,hi⟩ := hsound j (s j) _ hz hno
      refine ⟨i,?_⟩
      have neg : -D.mark j = D.mark j := neg_eq_of_add_eq_zero_left (double_zero _)
      change D.raw i - D.mark j ∈ D.LR ok x s D.n
      rw [sub_eq_add_neg, neg, add_comm]
      exact D.LR_mono ok x s (D.bound j).le hi

variable [Fintype J]

/-- The actual score of a sound rule dominates its selection prices (cf. `actual_score`). -/
theorem actual_scoreR {V E : Type} [Fintype V] [Fintype E] [Fintype I]
    {G : MGraph V E} {edge : E ↪ I} (hg : Cographic G edge D.raw) (hsound : D.SoundRule ok)
    (x : Mask A) (s : J → Bool) (w : I ⊕ J → ℝ) :
    ∃ y : A →ₗ[F] F, (∑ t, w t * selectionPrice (D.LR ok x s D.n) x
      (augmented D.raw D.p D.v t)) ≤ score (augmented D.raw D.p D.v) w y :=
  marked_selection_score hg D.p D.v x _ (D.final_selectionR ok hsound x s) w


/-- The average selection price of a row for the rule `ok` under the uniform mask. -/
def priceR (a : A) : ℝ :=
  D.E 0 (fun x => (∑ s : J → Bool, selectionPrice (D.LR ok x s D.n) x a) / samples J)

theorem priceR_eq (a : A) : D.priceR ok a = 7/12 + D.coeff 0 a/12 - 2/3 * D.lossR ok a := by
  have he (x : Mask A) : (∑ s : J → Bool, selectionPrice (D.LR ok x s D.n) x a) / samples J =
      1/2 + miss a x/6 - 2/3*(miss a x * D.massR ok x a)/samples J := by
    have h (s : J → Bool) : selectionPrice (D.LR ok x s D.n) x a =
        1/2 + miss a x/6 - 2/3*miss a x*ind (D.FallsR ok x s a) := by
      unfold selectionPrice miss ind FallsR
      dsimp only
      congr 5
    simp only [h,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum]
    have hp := samples_pos (J := J)
    unfold massR
    unfold samples at *
    field_simp
  unfold priceR
  simp only [he]
  rw [D.E_sub,D.E_add,D.E_const,D.E_div,D.miss_mean,D.E_div,D.E_mul]
  unfold lossR
  ring

/-- The gain of the designation `b` (Lean's `gainR` is `b = true`). -/
def gainRb (j : J) (b : Bool) := 1 - 2*D.collapseR ok j - 4*D.pickedR ok j b

theorem gainRb_true (j : J) : D.gainRb ok j true = D.gainR ok j := by
  rw [gainRb, D.gainR_eq]

theorem prices_markR (hh : D.Distinct) (complete : D.Coordinates) (j : J) :
    D.priceR ok (D.mark j) = 7/12 - D.collapseR ok j/3 := by
  rw [D.priceR_eq, D.fair_mark hh complete j, collapseR]
  ring

theorem prices_slotR (j : J) (b : Bool) :
    D.priceR ok (D.value j b) = 1/2 + (2*D.collapseR ok j + D.gainRb ok j b)/12 := by
  rw [D.priceR_eq, D.fair_coeff (D.top j b) (D.bound j), gainRb, D.picked_lossR]
  ring

theorem prices_rawR {i : I} {k : ℕ} (hk : k < D.n) (ht : D.Top k (D.raw i))
    (ho : D.owner k = none) : D.priceR ok (D.raw i) = 7/12 := by
  rw [D.priceR_eq, D.unmarked_zero 0 hk ht ho]
  have h0 : D.lossR ok (D.raw i) = 0 := by
    unfold lossR
    have : ∀ x : Mask A, miss (D.raw i) x * D.massR ok x (D.raw i) = 0 := fun x => by
      rw [D.massR_zero_of_unowned ok ht ho x, mul_zero]
    simp only [this, D.E_const, zero_div]
  rw [h0]
  ring

omit [Module F A] in
/-- Averaging `U + Σ_j F j ω` over a probability vector. -/
theorem mix_sum_affineP {Ω : Type} [Fintype Ω] (wΩ : Ω → ℝ) (hsum : ∑ ω, wΩ ω = 1) (U : ℝ)
    (Fn : J → Ω → ℝ) :
    ∑ ω, wΩ ω * (U + ∑ j, Fn j ω) = U + ∑ j, ∑ ω, wΩ ω * Fn j ω := by
  rw [Finset.sum_congr rfl (fun ω _ => mul_add (wΩ ω) U (∑ j, Fn j ω)), Finset.sum_add_distrib,
    ← Finset.sum_mul, hsum, one_mul]
  congr 1
  rw [Finset.sum_congr rfl (fun ω _ => Finset.mul_sum Finset.univ (fun j => Fn j ω) (wΩ ω)),
    Finset.sum_comm]

omit [Module F A] [Fintype J] in
/-- The price expression of the second comparison is affine in the collapse and gains. -/
theorem prices_affineP {Ω : Type} [Fintype Ω] (wΩ : Ω → ℝ) (hsum : ∑ ω, wΩ ω = 1)
    (c gT gF : Ω → ℝ) (W R T : ℝ) :
    ∑ ω, wΩ ω * (W*(7/12 - c ω/3) + R*(1/2 + (2*c ω + gT ω)/12) +
      T*(1/2 + (2*c ω + gF ω)/12)) =
    W*(7/12 - (∑ ω, wΩ ω * c ω)/3) + R*(1/2 + (2*(∑ ω, wΩ ω * c ω) + ∑ ω, wΩ ω * gT ω)/12) +
      T*(1/2 + (2*(∑ ω, wΩ ω * c ω) + ∑ ω, wΩ ω * gF ω)/12) := by
  have e : ∀ ω, wΩ ω * (W*(7/12 - c ω/3) + R*(1/2 + (2*c ω + gT ω)/12) +
      T*(1/2 + (2*c ω + gF ω)/12)) = (W*(7/12) + R/2 + T/2) * wΩ ω +
        (-W/3 + R/6 + T/6) * (wΩ ω * c ω) + R/12 * (wΩ ω * gT ω) + T/12 * (wΩ ω * gF ω) :=
    fun ω => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  ring

/-- **The second comparison with the paper's rule** (cf. `second_comparison`): for a family of
sound rules with weights `wΩ`, some functional `y` has actual score at least the price
expression with the averaged collapse and the averaged gains of both designations. -/
theorem second_comparisonP {V E : Type} [Fintype V] [Fintype E] [Fintype I]
    {G : MGraph V E} {edge : E ↪ I} (hg : Cographic G edge D.raw)
    (hh : D.Distinct) (complete : D.Coordinates)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] (wΩ : Ω → ℝ) (hw : ∀ ω, 0 ≤ wΩ ω)
    (hsum : ∑ ω, wΩ ω = 1) (rule : Ω → J → Bool → Finset I → Prop)
    (hsound : ∀ ω, D.SoundRule (rule ω)) (u : I → ℝ) (r t w : J → ℝ)
    (hu : ∀ i, u i ≠ 0 → ∃ k < D.n, D.Top k (D.raw i) ∧ D.owner k = none) :
    ∃ y : Mask A, (∑ i, u i*(7/12)) +
      (∑ j, (w j*(7/12 - (∑ ω, wΩ ω * D.collapseR (rule ω) j)/3) +
        r j*(1/2 + (2*(∑ ω, wΩ ω * D.collapseR (rule ω) j) +
          ∑ ω, wΩ ω * D.gainRb (rule ω) j true)/12) +
        t j*(1/2 + (2*(∑ ω, wΩ ω * D.collapseR (rule ω) j) +
          ∑ ω, wΩ ω * D.gainRb (rule ω) j false)/12))) ≤
      (∑ i, u i * bit (y (D.raw i))) +
      (∑ j, (w j * bit (y (D.mark j)) + r j * bit (y (D.value j true)) +
        t j * bit (y (D.value j false)))) := by
  let weight := Sum.elim (fun i => u i + collect D.p r i + collect D.v t i) w
  have eq (f : A → ℝ) :
      (∑ i, weight i * f (augmented D.raw D.p D.v i)) =
      (∑ i, u i * f (D.raw i)) +
      (∑ j, (w j * f (D.mark j) + r j * f (D.value j true) +
        t j * f (D.value j false))) := by
    simp only [weight,Fintype.sum_sum_type,augmented,Sum.elim_inl,Sum.elim_inr,add_mul,
      sum_add_distrib,collect_sum]
    simp only [mark,value,slot,↓reduceIte,Bool.false_eq_true]
    ring
  -- the price expression of one rule
  let Φ : Ω → ℝ := fun ω => ∑ τ, weight τ * D.priceR (rule ω) (augmented D.raw D.p D.v τ)
  have hΦ : ∀ ω, Φ ω = (∑ i, u i*(7/12)) +
      ∑ j, (w j*(7/12 - D.collapseR (rule ω) j/3) +
        r j*(1/2 + (2*D.collapseR (rule ω) j + D.gainRb (rule ω) j true)/12) +
        t j*(1/2 + (2*D.collapseR (rule ω) j + D.gainRb (rule ω) j false)/12)) := by
    intro ω
    show (∑ τ, weight τ * D.priceR (rule ω) (augmented D.raw D.p D.v τ)) = _
    rw [eq (D.priceR (rule ω))]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      by_cases hz : u i = 0
      · simp [hz]
      · obtain ⟨k,hk,ht,ho⟩ := hu i hz
        rw [D.prices_rawR (rule ω) hk ht ho]
    · refine sum_congr rfl fun j _ => ?_
      rw [D.prices_markR (rule ω) hh complete j, D.prices_slotR (rule ω) j true,
        D.prices_slotR (rule ω) j false]
  -- the averaged price expression is the average of the `Φ ω`
  have hmix : (∑ i, u i*(7/12)) +
      (∑ j, (w j*(7/12 - (∑ ω, wΩ ω * D.collapseR (rule ω) j)/3) +
        r j*(1/2 + (2*(∑ ω, wΩ ω * D.collapseR (rule ω) j) +
          ∑ ω, wΩ ω * D.gainRb (rule ω) j true)/12) +
        t j*(1/2 + (2*(∑ ω, wΩ ω * D.collapseR (rule ω) j) +
          ∑ ω, wΩ ω * D.gainRb (rule ω) j false)/12))) = ∑ ω, wΩ ω * Φ ω := by
    have hR : ∑ ω, wΩ ω * Φ ω = ∑ ω, wΩ ω * ((∑ i, u i*(7/12)) +
        ∑ j, (w j*(7/12 - D.collapseR (rule ω) j/3) +
          r j*(1/2 + (2*D.collapseR (rule ω) j + D.gainRb (rule ω) j true)/12) +
          t j*(1/2 + (2*D.collapseR (rule ω) j + D.gainRb (rule ω) j false)/12))) :=
      sum_congr rfl fun ω _ => by rw [hΦ ω]
    rw [hR, mix_sum_affineP wΩ hsum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    exact (prices_affineP wΩ hsum (fun ω => D.collapseR (rule ω) j)
      (fun ω => D.gainRb (rule ω) j true) (fun ω => D.gainRb (rule ω) j false) (w j) (r j)
      (t j)).symm
  -- the best rule
  obtain ⟨ω₀,-,hω₀⟩ := (univ : Finset Ω).exists_max_image Φ univ_nonempty
  have hbest : ∑ ω, wΩ ω * Φ ω ≤ Φ ω₀ := by
    calc ∑ ω, wΩ ω * Φ ω ≤ ∑ ω, wΩ ω * Φ ω₀ :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω₀ ω (mem_univ ω)) (hw ω)
      _ = Φ ω₀ := by rw [← Finset.sum_mul, hsum, one_mul]
  -- derandomize the mask and the coins for the best rule
  let rr := augmented D.raw D.p D.v
  let price (x : Mask A) (s : J → Bool) (τ : I ⊕ J) :=
    selectionPrice (D.LR (rule ω₀) x s D.n) x (rr τ)
  let g (x : Mask A) (s : J → Bool) := ∑ τ, weight τ * price x s τ
  let f (x : Mask A) := (∑ s : J → Bool, g x s) / samples J
  have hf (x : Mask A) :
      f x = ∑ τ, weight τ * ((∑ s : J → Bool, price x s τ) / samples J) := by
    unfold f g
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun τ _ => by rw [← mul_sum,mul_div_assoc]
  have he : Φ ω₀ = D.E 0 f := by
    show (∑ τ, weight τ * D.priceR (rule ω₀) (rr τ)) = _
    rw [funext hf]
    rw [D.E_sum 0 univ (fun τ x => weight τ * ((∑ s : J → Bool, price x s τ) / samples J))]
    exact sum_congr rfl (fun τ _ => by rw [priceR, D.E_mul])
  obtain ⟨x,hx⟩ := D.ev_le_some 0 (fun _ => fair) D.n f
  obtain ⟨s,_,hs⟩ := univ.exists_max_image (g x) univ_nonempty
  have hmax : f x ≤ g x s := by
    apply (div_le_iff₀ samples_pos).mpr
    have hh' := sum_le_sum (s := univ) hs
    rw [sum_const,nsmul_eq_mul,card_univ,mul_comm] at hh'
    exact hh'
  obtain ⟨y,hy⟩ := D.actual_scoreR (rule ω₀) hg (hsound ω₀) x s weight
  refine ⟨y, ?_⟩
  have hy' : g x s ≤ score rr weight y := hy
  unfold score at hy'
  rw [eq (fun a => bit (y a))] at hy'
  rw [hmix]
  have hE : D.E 0 f ≤ f x := hx
  linarith only [hbest, he, hE, hmax, hy']

/-- **Proposal**: the `loss`, `gainOne` and `gain` fields of `DrawData` for the paper's rule,
averaged over the family `Tf` (weights `w`), with the gain of each designation. With
`second_comparisonP` these replace `D.collapse` and `D.gain` in the second comparison. -/
structure DrawGainP (Z : D.Family) {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (Tf : Ω → PaperTests J A) where
  numbers : J → Totals
  loss : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    ∑ ω, w ω * D.collapseR (D.paperRule (Tf ω)) j ≤
      ((Profile.single q).rates.c:ℝ) - (numbers j).τ/(4*16384*(Signed.T:ℝ))
  gainOne : ∀ j (q : D.SinglePair j) (b : Bool), Z j = .single q → ¬ D.pairedChild j →
    ((Profile.single q).rates.g:ℝ) + (numbers j).e/(4*16384*(Signed.T:ℝ)) ≤
      ∑ ω, w ω * D.gainRb (D.paperRule (Tf ω)) j b
  gain : ∀ j (p : D.Profile j) (b : Bool), Z j = p → 200 ≤ number p.code →
    (p.rates.g:ℝ) ≤ ∑ ω, w ω * D.gainRb (D.paperRule (Tf ω)) j b

end System
end Reservations.Selection
