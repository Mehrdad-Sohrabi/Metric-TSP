import Reservations.PaperGains

/-!
# sig:gain under the paper's rule, averaged over the optional coins: the `gain` field

The optional witnesses make the paper's rule a family of rules `Tf ω` with weights `w ω`
(`mix_picked_opt`). Every quantity below is the average over this family.

* `AcceptAllP`: every slot is selected with probability at least `15/128` (sig:accept; for
  represented marks this is `acceptBound_ofP`, for unrepresented marks `accept_unrepP`).
* `HighGainOpenP`: the case `k > m` of the first inequality of Lemma sig:gain (Draft 8527–8610),
  under the paper's rule. **Open.**
* `DoubleGainCfgP`: the witnesses of the designation `true` at a double (Draft 8454–8461): two
  witnesses with disjoint memberships, or two witnesses at distinct owners plus the optional
  witness, disjoint from both, with two averaged inputs: the conditional bound
  `E[(1 - I_{k₁}) F(w₂)] ≥ 3/64` (sig:accept with the extra equation, `PaperHom*`) and
  `E[1{o ∈ W} F(o)] ≥ (5/16)(15/128)`, the independence of the optional coin.
  `opt_indepP` derives the latter from a product structure of the coins.

Results: `gain_double_mixP` (`60/256` at type 3), `gain_single_mixP` (`33/256` at types 1–2, from
`gain_single_lowP` when `k ≤ m` and `HighGainOpenP` otherwise), `drawGainP` (the `gain` field of
`DrawData` for the paper's rule), `drawGainOneP` (its `gainOne` field when the count `e` is zero).
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

/-- Rules that agree at every owner below `K` produce the same selection before `K`. -/
theorem runR_rule_agreeP (ok ok' : J → Bool → Finset I → Prop) (x : Mask A) (s : J → Bool)
    (K : ℕ) (hok : ∀ j, D.ht j < K → ∀ b P, ok j b P ↔ ok' j b P) :
    D.runR ok x s K = D.runR ok' x s K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h := ih (fun j hj => hok j (by omega))
    cases hk : D.owner K with
    | none => rw [D.runR_empty ok x s hk, D.runR_empty ok' x s hk, h]
    | some j =>
      obtain rfl := (D.owner_eq K j).mp hk
      rw [D.runR_step, D.runR_step]
      have ha : D.AllowedR ok x s j ↔ D.AllowedR ok' x s j := by
        unfold AllowedR
        rw [h, hok j (by omega)]
      by_cases hal : D.AllowedR ok x s j
      · rw [ite_eq_left hal, ite_eq_left (ha.mp hal), h]
      · rw [ite_eq_right hal, ite_eq_right (fun h' => hal (ha.mpr h')), h]

variable [Fintype J]

/-- The pick of a slot only sees the rules at owners up to its own. -/
theorem pickedR_rule_agreeP (ok ok' : J → Bool → Finset I → Prop) (k : J) (c : Bool)
    (hok : ∀ j, D.ht j ≤ D.ht k → ∀ b P, ok j b P ↔ ok' j b P) :
    D.pickedR ok k c = D.pickedR ok' k c := by
  have hb : D.Below (D.ht k + 1) (D.value k c) := (D.top k c).1
  have hkn : D.ht k + 1 ≤ D.n := D.bound k
  have hm : ∀ x, D.massR ok x (D.value k c) = D.massR ok' x (D.value k c) := by
    intro x
    refine sum_congr rfl fun s _ => ?_
    have e : D.runR ok x s (D.ht k + 1) = D.runR ok' x s (D.ht k + 1) :=
      D.runR_rule_agreeP ok ok' x s _ fun j hj => hok j (by omega)
    unfold FallsR
    rw [D.stableR ok x s hb hkn, D.stableR ok' x s hb hkn]
    simp only [LR, e]
  unfold pickedR
  simp only [hm]

/-- Acceptance of every slot, averaged over the family of rules. -/
def AcceptAllP {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A) : Prop :=
  ∀ k c, 15/128 ≤ ∑ ω, w ω * D.pickedR (D.paperRule (Tf ω)) k c

/-- **Open statement (Lemma sig:gain, first inequality, case `k > m`, Draft 8527–8610) under the
paper's rule:** the lower witness index exceeds the top of the higher owner's mark. -/
def HighGainOpenP {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A) : Prop :=
  ∀ j (q : D.SinglePair j), D.height (D.mark q.k) < D.ht q.i →
    (33/256 : ℝ) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j

/-- The witnesses of the designation `true` at a double used for its gain (Draft 8454–8461). -/
def DoubleGainCfgP {j : J} (h : D.Doubled j) {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (Tf : Ω → PaperTests J A) : Prop :=
  ∃ (k₁ k₂ : J) (c₁ c₂ : Bool), D.ht k₁ ≤ D.ht h.i ∧ D.ht k₂ ≤ D.ht h.i ∧
    (∀ ω, D.value k₁ c₁ ∈ (Tf ω).wit j true ∧ D.value k₂ c₂ ∈ (Tf ω).wit j true) ∧
    ((∀ ω x s, ¬(D.FallsR (D.paperRule (Tf ω)) x s (D.value k₁ c₁) ∧
        D.FallsR (D.paperRule (Tf ω)) x s (D.value k₂ c₂))) ∨
     (D.ht k₂ < D.ht k₁ ∧ ∃ (k₃ : J) (c₃ : Bool), D.ht k₃ ≤ D.ht h.i ∧
        (∀ ω x s, ¬(D.FallsR (D.paperRule (Tf ω)) x s (D.value k₃ c₃) ∧
          D.FallsR (D.paperRule (Tf ω)) x s (D.value k₁ c₁))) ∧
        (∀ ω x s, ¬(D.FallsR (D.paperRule (Tf ω)) x s (D.value k₃ c₃) ∧
          D.FallsR (D.paperRule (Tf ω)) x s (D.value k₂ c₂))) ∧
        3/64 ≤ ∑ ω, w ω * (D.E 0 (fun x => (1 - miss (D.mark k₁) x) *
          D.massR (D.paperRule (Tf ω)) x (D.value k₂ c₂)) / samples J) ∧
        (5/16) * (15/128) ≤ ∑ ω, w ω * (ind (D.value k₃ c₃ ∈ (Tf ω).wit j true) *
          D.pickedR (D.paperRule (Tf ω)) k₃ c₃)))

/-- **The type-3 gain (Draft 8455–8461):** `60/256 ≤ gain` at every double whose designation
`true` has the witnesses of `DoubleGainCfgP`. -/
theorem gain_double_mixP (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (acc : D.AcceptAllP w Tf) {j : J} (h : D.Doubled j) (cfg : D.DoubleGainCfgP h w Tf) :
    (60/256 : ℝ) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  obtain ⟨k₁,k₂,c₁,c₂,hk₁,hk₂,hW,hcase⟩ := cfg
  rcases hcase with hdisj|⟨hlt,k₃,c₃,hk₃,hd₁,hd₂,hhom,hopt⟩
  · have key : ∀ ω, w ω * D.pickedR (D.paperRule (Tf ω)) k₁ c₁ +
        w ω * D.pickedR (D.paperRule (Tf ω)) k₂ c₂ ≤ w ω * D.gainR (D.paperRule (Tf ω)) j := by
      intro ω
      have := mul_le_mul_of_nonneg_left (D.gain_double_disjP hh complete (Tf ω) (Δ ω) (hopp ω) h
        (hW ω).1 (hW ω).2 hk₁ hk₂ (hdisj ω)) (hw ω)
      linarith only [this]
    have hs := Finset.sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => key ω
    rw [Finset.sum_add_distrib] at hs
    linarith only [hs, acc k₁ c₁, acc k₂ c₂]
  · have key : ∀ ω, w ω * D.pickedR (D.paperRule (Tf ω)) k₁ c₁ +
        (w ω * D.pickedR (D.paperRule (Tf ω)) k₂ c₂) / 2 +
        (w ω * (D.E 0 (fun x => (1 - miss (D.mark k₁) x) *
          D.massR (D.paperRule (Tf ω)) x (D.value k₂ c₂)) / samples J)) / 2 +
        w ω * (ind (D.value k₃ c₃ ∈ (Tf ω).wit j true) * D.pickedR (D.paperRule (Tf ω)) k₃ c₃) ≤
        w ω * D.gainR (D.paperRule (Tf ω)) j := by
      intro ω
      have hS := samples_pos (J := J)
      have hper : D.pickedR (D.paperRule (Tf ω)) k₁ c₁ +
          D.pickedR (D.paperRule (Tf ω)) k₂ c₂ / 2 +
          D.E 0 (fun x => (1 - miss (D.mark k₁) x) *
            D.massR (D.paperRule (Tf ω)) x (D.value k₂ c₂)) / (2 * samples J) +
          ind (D.value k₃ c₃ ∈ (Tf ω).wit j true) * D.pickedR (D.paperRule (Tf ω)) k₃ c₃ ≤
          D.gainR (D.paperRule (Tf ω)) j := by
        by_cases ho : D.value k₃ c₃ ∈ (Tf ω).wit j true
        · rw [ind_oneP ho, one_mul]
          exact D.gain_double_threeP hh complete (Tf ω) (Δ ω) (hopp ω) h (hW ω).1 (hW ω).2 ho
            hk₁ hlt hk₃ (hd₁ ω) (hd₂ ω)
        · rw [ind_zeroP ho, zero_mul, add_zero]
          exact D.gain_double_unionP hh complete (Tf ω) (Δ ω) (hopp ω) h (hW ω).1 (hW ω).2 hk₁ hlt
      have := mul_le_mul_of_nonneg_left hper (hw ω)
      calc _ = w ω * (D.pickedR (D.paperRule (Tf ω)) k₁ c₁ +
          D.pickedR (D.paperRule (Tf ω)) k₂ c₂ / 2 +
          D.E 0 (fun x => (1 - miss (D.mark k₁) x) *
            D.massR (D.paperRule (Tf ω)) x (D.value k₂ c₂)) / (2 * samples J) +
          ind (D.value k₃ c₃ ∈ (Tf ω).wit j true) * D.pickedR (D.paperRule (Tf ω)) k₃ c₃) := by
            field_simp
        _ ≤ _ := this
    have hs := Finset.sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => key ω
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Finset.sum_div] at hs
    linarith only [hs, acc k₁ c₁, acc k₂ c₂, hhom, hopt]

/-- The independence input of the optional witness, from a product structure: the optional coin
`c` (probability `p` of inclusion) is a separate factor of the weights, the rules with the two
coin values agree at every owner below `j`, and coin `true` includes the witness `o` (a slot
below `j`). Then `E[1{o ∈ W} F(o)] ≥ p · 15/128`. -/
theorem opt_indepP {Ω' : Type} [Fintype Ω'] (w' : Ω' → ℝ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hw' : ∀ ω, 0 ≤ w' ω) (Tf : Bool × Ω' → PaperTests J A) {j k₃ : J} {c₃ : Bool}
    (hk₃ : D.ht k₃ < D.ht j)
    (hagree : ∀ ω l, D.ht l < D.ht j → ∀ b P,
      D.paperRule (Tf (true, ω)) l b P ↔ D.paperRule (Tf (false, ω)) l b P)
    (hin : ∀ ω, D.value k₃ c₃ ∈ (Tf (true, ω)).wit j true)
    (acc : 15/128 ≤ ∑ ω : Bool × Ω', (if ω.1 then p else 1 - p) * w' ω.2 *
      D.pickedR (D.paperRule (Tf ω)) k₃ c₃) :
    p * (15/128) ≤ ∑ ω : Bool × Ω', (if ω.1 then p else 1 - p) * w' ω.2 *
      (ind (D.value k₃ c₃ ∈ (Tf ω).wit j true) * D.pickedR (D.paperRule (Tf ω)) k₃ c₃) := by
  have hsame : ∀ ω, D.pickedR (D.paperRule (Tf (false, ω))) k₃ c₃ =
      D.pickedR (D.paperRule (Tf (true, ω))) k₃ c₃ := fun ω =>
    D.pickedR_rule_agreeP _ _ k₃ c₃ fun l hl b P => (hagree ω l (by omega) b P).symm
  have hpos : ∀ ω, 0 ≤ D.pickedR (D.paperRule (Tf (true, ω))) k₃ c₃ := fun ω =>
    div_nonneg (by
      rw [← D.E_const 0 0]
      exact D.ev_mono 0 (fun _ => fair) D.n fun x => sum_nonneg fun s _ => ind_nonneg _)
      samples_pos.le
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at acc ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, hsame] at acc ⊢
  have e1 : ∑ ω, p * w' ω * D.pickedR (D.paperRule (Tf (true, ω))) k₃ c₃ +
      ∑ ω, (1 - p) * w' ω * D.pickedR (D.paperRule (Tf (true, ω))) k₃ c₃ =
      ∑ ω, w' ω * D.pickedR (D.paperRule (Tf (true, ω))) k₃ c₃ := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun ω _ => by ring
  have e2 : ∑ ω, p * w' ω * (ind (D.value k₃ c₃ ∈ (Tf (true, ω)).wit j true) *
      D.pickedR (D.paperRule (Tf (true, ω))) k₃ c₃) =
      p * ∑ ω, w' ω * D.pickedR (D.paperRule (Tf (true, ω))) k₃ c₃ := by
    rw [mul_sum]
    exact sum_congr rfl fun ω _ => by rw [ind_oneP (hin ω)]; ring
  have h3 : 0 ≤ ∑ ω, (1 - p) * w' ω * (ind (D.value k₃ c₃ ∈ (Tf (false, ω)).wit j true) *
      D.pickedR (D.paperRule (Tf (true, ω))) k₃ c₃) :=
    sum_nonneg fun ω _ => mul_nonneg (mul_nonneg (by linarith only [hp1]) (hw' ω))
      (mul_nonneg (ind_nonneg _) (hpos ω))
  rw [e1] at acc
  rw [e2]
  have h4 := mul_le_mul_of_nonneg_left acc hp
  linarith only [h3, h4]

/-- **The type 1–2 gain (Draft 8478–8497):** `33/256 ≤ gain` at every single mark, from
`gain_single_lowP` when `k ≤ m` and `HighGainOpenP` when `k > m`. -/
theorem gain_single_mixP (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (acc : D.AcceptAllP w Tf) (hi : D.HighGainOpenP w Tf) {j : J} (q : D.SinglePair j)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j) :
    (33/256 : ℝ) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  by_cases hl : D.ht q.i ≤ D.height (D.mark q.k)
  · have hm : D.Top (D.height (D.mark q.k)) (D.mark q.k) := D.height_top reg (hh.nz q.k)
    have key : ∀ ω, w ω * D.pickedR (D.paperRule (Tf ω)) q.k q.c +
        (w ω * D.pickedR (D.paperRule (Tf ω)) q.i q.b) / 4 ≤
        w ω * D.gainR (D.paperRule (Tf ω)) j := by
      intro ω
      have := mul_le_mul_of_nonneg_left (D.gain_single_lowP hh reg.complete (Tf ω) (Δ ω)
        (hopp ω) q (hu ω) (hA ω) hm hl) (hw ω)
      linarith only [this]
    have hs := Finset.sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => key ω
    rw [Finset.sum_add_distrib, ← Finset.sum_div] at hs
    linarith only [hs, acc q.k q.c, acc q.i q.b]
  · exact hi j q (lt_of_not_ge hl)

/-- **The `gain` field of `DrawData` for the paper's rule** (layouts 200 and 3xx). -/
theorem drawGainP (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (acc : D.AcceptAllP w Tf) (hi : D.HighGainOpenP w Tf)
    (hu : ∀ j (q : D.SinglePair j) ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ j (q : D.SinglePair j) ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hcfg : ∀ j (h : D.Doubled j), D.DoubleGainCfgP h w Tf) (Z : D.Family) :
    ∀ j (p : D.Profile j), Z j = p → 200 ≤ number p.code →
      (p.rates.g : ℝ) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  intro j p _ h200
  cases p with
  | empty no => simp [Profile.code, number] at h200
  | single q =>
    rw [D.rates_g_single q]
    exact D.gain_single_mixP hh reg w Tf hw Δ hopp acc hi q (hu j q) (hA j q)
  | double h =>
    rw [D.rates_g_double h]
    exact D.gain_double_mixP hh reg.complete w Tf hw Δ hopp acc h (hcfg j h)

/-- **The `gainOne` field of `DrawData` for the paper's rule** when the type-one count `e`
vanishes. -/
theorem drawGainOneP (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (acc : D.AcceptAllP w Tf) (hi : D.HighGainOpenP w Tf)
    (numbers : J → Totals) (he : ∀ j, (numbers j).e = 0) :
    ∀ j (q : D.SinglePair j),
      (∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j) →
      (∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j) →
      ((Profile.single q).rates.g : ℝ) + (numbers j).e/(4*16384*Signed.T) ≤
        ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  intro j q hu hA
  rw [D.rates_g_single q, he j]
  simp only [zero_div, add_zero]
  exact D.gain_single_mixP hh reg w Tf hw Δ hopp acc hi q hu hA

end System
end Reservations.Selection
