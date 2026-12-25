import Reservations.PaperClaim3Est

/-!
# The `gainOne` field with positive counts `e_j` (Draft 7111–7120, 8488–8524, 8639–8650)

Lemma sig:gain: `E W ≥ 33/256 + e_j/(4NT)` (`N = 16384`), with `e_j` from the table of
Section donor:one. By the translation at Draft 8639–8650, the categories with `k ≤ m` (0 and 5)
need

* `75/512` for category 5 with `h_i` represented (`e = 158`),
* `87/512` when `h_i` is unrepresented (`e = 369`, categories 0 and 5),
* `155/1024` for category 0 with `h_i` represented (`e = 202`).

Proved here (averaged over the optional coins):

* `acceptUnrep_ofP`: unrepresented marks are accepted with probability at least `9/64`.
* `gain_low_mixP`: for `k ≤ m`, `Σ w gain ≥ Σ w pickedR(p) + Σ w pickedR(a)/4`.
* `gain_low75P` (`75/512`), `gain_low87P` (`87/512`, `h_i` unrepresented), `gain_low39P`
  (`39/256 ≥ 155/1024`, `h_k` unrepresented: category 0 with `¬L` follows directly, Draft 8501).
* `Cat0OpenP` (**open**, Draft 8501–8524): category 0 with `h_i, h_k` represented. Its proof
  needs `E(F(a) | I_m = 1) ≥ 5/64`, an acceptance bound with an extra **homogeneous** equation.
* `LowCountP`: the counts of the table for `k ≤ m`; `gainOne_lowP`: the `gainOne` inequality for
  every single mark with `k ≤ m` and such a count, from `Cat0OpenP`.
* `HighGainOneOpenP` (**open**, the case `k > m`, Draft 8527–8650, left with `HighGainOpenP`);
  `drawGainOne_mixP`: the `gainOne` field for the paper's rule from the two open statements.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

variable [Fintype J]

/-- Acceptance of every slot of an unrepresented mark, averaged: `9/64`. -/
def AcceptUnrepP {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A) : Prop :=
  ∀ k c, ¬D.Represented (D.mark k) → 9/64 ≤ ∑ ω, w ω * D.pickedR (D.paperRule (Tf ω)) k c

theorem acceptUnrep_ofP (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (P : ∀ ω, D.DescentA (Tf ω))
    (hunrep : ∀ j b, ¬D.Represented (D.mark j) → ∀ ω, D.UnrepShapesP (P ω) j b) :
    D.AcceptUnrepP w Tf := by
  intro k c hrep
  refine mix_lowerP w _ _ hw hsum fun ω => ?_
  obtain ⟨hwit,hexcl,hoppl,hdel⟩ := hunrep k c hrep ω
  exact D.accept_unrepP hh complete (Tf ω) (P ω).hR (P ω).toDescentM (P ω).hopp k c hrep
    hwit hexcl hoppl hdel

/-- The case `k ≤ m`, averaged (Draft 8489–8495). -/
theorem gain_low_mixP (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b) {j : J}
    (q : D.SinglePair j) (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hl : D.ht q.i ≤ D.height (D.mark q.k)) :
    (∑ ω, w ω * D.pickedR (D.paperRule (Tf ω)) q.k q.c) +
      (∑ ω, w ω * D.pickedR (D.paperRule (Tf ω)) q.i q.b) / 4 ≤
      ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  have hm : D.Top (D.height (D.mark q.k)) (D.mark q.k) := D.height_top reg (hh.nz q.k)
  have key : ∀ ω, w ω * D.pickedR (D.paperRule (Tf ω)) q.k q.c +
      (w ω * D.pickedR (D.paperRule (Tf ω)) q.i q.b) / 4 ≤
      w ω * D.gainR (D.paperRule (Tf ω)) j := by
    intro ω
    have := mul_le_mul_of_nonneg_left (D.gain_single_lowP hh reg.complete (Tf ω) (Δ ω)
      (hopp ω) q (hu ω) (hA ω) hm hl) (hw ω)
    linarith only [this]
  have hs := Finset.sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => key ω
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hs
  exact hs

/-- `k ≤ m`: `75/512` (category 5 with `h_i` represented). -/
theorem gain_low75P (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (acc : D.AcceptAllP w Tf) {j : J} (q : D.SinglePair j)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hl : D.ht q.i ≤ D.height (D.mark q.k)) :
    (75/512 : ℝ) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  have := D.gain_low_mixP hh reg w Tf hw Δ hopp q hu hA hl
  linarith only [this, acc q.k q.c, acc q.i q.b]

/-- `k ≤ m`, `h_i` unrepresented: `87/512` (Draft 8497). -/
theorem gain_low87P (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (acc : D.AcceptAllP w Tf) (accU : D.AcceptUnrepP w Tf) {j : J} (q : D.SinglePair j)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hl : D.ht q.i ≤ D.height (D.mark q.k)) (hI : ¬D.Represented (D.mark q.k)) :
    (87/512 : ℝ) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  have := D.gain_low_mixP hh reg w Tf hw Δ hopp q hu hA hl
  linarith only [this, accU q.k q.c hI, acc q.i q.b]

/-- `k ≤ m`, `h_k` unrepresented: `39/256` (Draft 8501: category 0 follows directly). -/
theorem gain_low39P (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (acc : D.AcceptAllP w Tf) (accU : D.AcceptUnrepP w Tf) {j : J} (q : D.SinglePair j)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hl : D.ht q.i ≤ D.height (D.mark q.k)) (hL : ¬D.Represented (D.mark q.i)) :
    (39/256 : ℝ) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  have := D.gain_low_mixP hh reg w Tf hw Δ hopp q hu hA hl
  linarith only [this, acc q.k q.c, accU q.i q.b hL]

/-- **Open statement (Draft 8498–8524):** the category-0 refinement `155/1024` when `k < m` and
`h_i`, `h_k` and `r = h_i + a` are represented. -/
def Cat0OpenP {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A) : Prop :=
  ∀ j (q : D.SinglePair j), D.ht q.i < D.height (D.mark q.k) → D.Represented (D.mark q.k) →
    D.Represented (D.mark q.i) → D.Represented (D.mark q.k + D.value q.i q.b) →
    (155/1024 : ℝ) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j

/-- The counts `e_j` of the table (Draft 7111–7120) in the categories with `k ≤ m`:
category 5 with `h_i` represented (`158`), `h_i` unrepresented (`369`), category 0 (`k < m`,
`r` represented) with `h_i` represented (`202`). -/
def LowCountP {j : J} (q : D.SinglePair j) (e : ℝ) : Prop :=
  e ≤ 158 ∨ (¬D.Represented (D.mark q.k) ∧ e ≤ 369) ∨
    (D.ht q.i < D.height (D.mark q.k) ∧ D.Represented (D.mark q.k + D.value q.i q.b) ∧ e ≤ 202)

omit [Fintype J] in
theorem count_shiftP {e E₀ g₀ G : ℝ} (he : e ≤ E₀)
    (hE : 33/256 + E₀/(4*16384*(Signed.T:ℝ)) ≤ g₀) (hG : g₀ ≤ G) :
    33/256 + e/(4*16384*(Signed.T:ℝ)) ≤ G := by
  have hT : (0:ℝ) < 4*16384*(Signed.T:ℝ) := by norm_num [Signed.T]
  have := div_le_div_of_nonneg_right he hT.le
  linarith only [this, hE, hG]

/-- **The `gainOne` inequality for `k ≤ m`** with the counts of the table, given `Cat0OpenP`. -/
theorem gainOne_lowP (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (acc : D.AcceptAllP w Tf) (accU : D.AcceptUnrepP w Tf) (h0 : D.Cat0OpenP w Tf)
    {j : J} (q : D.SinglePair j)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hl : D.ht q.i ≤ D.height (D.mark q.k)) {e : ℝ} (he : D.LowCountP q e) :
    33/256 + e/(4*16384*(Signed.T:ℝ)) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  rcases he with he|⟨hI,he⟩|⟨hlt,hr,he⟩
  · exact count_shiftP he (by norm_num [Signed.T])
      (D.gain_low75P hh reg w Tf hw Δ hopp acc q hu hA hl)
  · exact count_shiftP he (by norm_num [Signed.T])
      (D.gain_low87P hh reg w Tf hw Δ hopp acc accU q hu hA hl hI)
  · by_cases hI : D.Represented (D.mark q.k)
    · by_cases hL : D.Represented (D.mark q.i)
      · exact count_shiftP he (by norm_num [Signed.T]) (h0 j q hlt hI hL hr)
      · exact count_shiftP he (by norm_num [Signed.T])
          (D.gain_low39P hh reg w Tf hw Δ hopp acc accU q hu hA hl hL)
    · exact count_shiftP (le_trans he (by norm_num : (202:ℝ) ≤ 369)) (by norm_num [Signed.T])
        (D.gain_low87P hh reg w Tf hw Δ hopp acc accU q hu hA hl hI)

/-- **Open statement (the case `k > m` with counts, Draft 8527–8650):** left with
`HighGainOpenP` to the worker on the case `k > m`. -/
def HighGainOneOpenP {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A)
    (numbers : J → Totals) : Prop :=
  ∀ j (q : D.SinglePair j), D.height (D.mark q.k) < D.ht q.i →
    33/256 + (numbers j).e/(4*16384*(Signed.T:ℝ)) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j

/-- **The `gainOne` field of `DrawData` for the paper's rule**, for counts following the table
when `k ≤ m`, given `Cat0OpenP` and `HighGainOneOpenP`. -/
theorem drawGainOne_mixP (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (acc : D.AcceptAllP w Tf) (accU : D.AcceptUnrepP w Tf) (h0 : D.Cat0OpenP w Tf)
    (numbers : J → Totals) (hi : D.HighGainOneOpenP w Tf numbers)
    (hlow : ∀ j (q : D.SinglePair j), D.ht q.i ≤ D.height (D.mark q.k) →
      D.LowCountP q (numbers j).e)
    (hu : ∀ j (q : D.SinglePair j) ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ j (q : D.SinglePair j) ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j) :
    ∀ j (q : D.SinglePair j), ((Profile.single q).rates.g : ℝ) +
      (numbers j).e/(4*16384*(Signed.T:ℝ)) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  intro j q
  rw [D.rates_g_single q]
  by_cases hl : D.ht q.i ≤ D.height (D.mark q.k)
  · exact D.gainOne_lowP hh reg w Tf hw Δ hopp acc accU h0 q (hu j q) (hA j q) hl (hlow j q hl)
  · exact hi j q (lt_of_not_ge hl)

end System
end Reservations.Selection
