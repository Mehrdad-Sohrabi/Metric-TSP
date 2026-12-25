import Reservations.HighGainCanon

/-!
# sig:gain, case `k > m`: the charge of the postponed tests (Draft 8554–8557)

"A postponed test at `b` of index `t` costs at most `E[I_i D(1 − F(a)) S_{b'} F(z)]/2`,
`z = h_i + h_t`, at most `1/64` by Lemma sig:accept."

* `hg_charge`: for the canonical `D, C` (`hgD`, `hgC`) of a rule `T` whose opposite tests at
  `q.k` are lower slots, the charge `E[Σ_s I_i D C (1 − F(a))]/(2S)` is at most `g/64`, `g` the
  number of postponed tests (`high_oppR`: an opposite test above the top `m` of `h_i` has
  conditional cost `1/16`);
* `hg_charge_avg`: the same averaged over the optional-coin family (`hgCh ≤ Σ_ω w_ω g_ω/64`);
* `hg_unrep_case`: the unrepresented case of the draft (Draft 8555–8557): with `X_ω, Y_ω ≥
  9/16 + g_ω/8` the gain is at least `39/256`.
-/

noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

/-- The number of postponed opposite tests. -/
def hgG (T : PaperTests J A) (i k : J) (c : Bool) : ℕ :=
  ((T.opp i c).filter (fun c' => ¬ D.Below (D.ht k) c')).card

variable [Fintype J]

/-- **The charge of the postponed tests is at most `g/64`.** -/
theorem hg_charge (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    {j : J} (q : D.SinglePair j) {m : ℕ} (hm : D.Top m (D.mark q.k)) (hmk : m < D.ht q.i)
    (hoppl : ∀ c' ∈ T.opp q.k q.c, ∃ t e, D.ht t < D.ht q.k ∧ c' = D.value t e) :
    D.E 0 (fun x => ∑ s, miss (D.mark q.k) x * ind (D.hgD T x s q.k q.i q.c) *
      D.hgC T x s q.k q.i q.c *
      (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b)))) / (2 * samples J) ≤
      (D.hgG T q.k q.i q.c : ℝ) / 64 := by
  have hS := samples_pos (J := J)
  set P := (T.opp q.k q.c).filter (fun c' => ¬ D.Below (D.ht q.i) c') with hP
  have hki : D.ht q.i ≤ D.ht q.k := q.earlier.le
  have hmark : D.Below (D.ht q.i) (D.mark q.k) := fun l hl => hm.1 l (by omega)
  -- pointwise: the charge is at most the sum of the high opposite tests
  have hpt : ∀ x, (∑ s, miss (D.mark q.k) x * ind (D.hgD T x s q.k q.i q.c) *
      D.hgC T x s q.k q.i q.c *
      (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b)))) ≤
      ∑ c' ∈ P, miss (D.mark q.k) x * ∑ s : J → Bool,
        ind (D.mark q.k + c' ∈ D.LR (D.paperRule T) x s (D.ht q.k) ∧
          D.mark q.k ∉ D.LR (D.paperRule T) x s (D.ht q.k)) := by
    intro x
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun s _ => ?_
    have hI0 := (miss_bounds (D.mark q.k) x).1
    by_cases hD : D.hgD T x s q.k q.i q.c
    · have hnot : D.mark q.k ∉ D.LR (D.paperRule T) x s (D.ht q.k) := by
        intro hmem
        exact hD.1 ((D.stableR (D.paperRule T) x s hmark hki).mp hmem)
      rw [ind_oneP hD, mul_one]
      have hF := ind_nonneg (D.FallsR (D.paperRule T) x s (D.value q.i q.b))
      have hC0 := D.hgC_nonneg T x s q.k q.i q.c
      have h1 : miss (D.mark q.k) x * D.hgC T x s q.k q.i q.c *
          (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b))) ≤
          miss (D.mark q.k) x * D.hgC T x s q.k q.i q.c := by
        have := mul_nonneg hI0 hC0
        nlinarith
      refine h1.trans (le_of_eq ?_)
      unfold hgC
      rw [mul_sum]
      refine sum_congr rfl fun c' _ => ?_
      congr 1
      unfold ind
      congr 1
      apply propext
      constructor
      · intro h; exact ⟨h, hnot⟩
      · intro h; exact h.1
    · rw [ind_zeroP hD, mul_zero, zero_mul, zero_mul]
      exact sum_nonneg fun c' _ => mul_nonneg hI0 (ind_nonneg _)
  have he := D.ev_mono 0 (fun _ => fair) D.n hpt
  change D.E 0 _ ≤ D.E 0 _ at he
  rw [D.E_sum 0 P] at he
  -- each postponed test is above `m`: conditional cost `1/16`
  have hcost : ∀ c' ∈ P, D.E 0 (fun x => miss (D.mark q.k) x * ∑ s : J → Bool,
      ind (D.mark q.k + c' ∈ D.LR (D.paperRule T) x s (D.ht q.k) ∧
        D.mark q.k ∉ D.LR (D.paperRule T) x s (D.ht q.k))) ≤ samples J / 32 := by
    intro c' hc'
    obtain ⟨hco, hlow⟩ := mem_filter.mp hc'
    obtain ⟨t, e, htk, rfl⟩ := hoppl c' hco
    have hmt : m < D.ht t := by
      by_contra hcon
      push Not at hcon
      exact hlow fun l hl => (D.top t e).1 l (by omega)
    have := D.high_oppR (D.paperRule T) hh complete hm hmt htk e
    linarith
  have hsum : ∑ c' ∈ P, D.E 0 (fun x => miss (D.mark q.k) x * ∑ s : J → Bool,
      ind (D.mark q.k + c' ∈ D.LR (D.paperRule T) x s (D.ht q.k) ∧
        D.mark q.k ∉ D.LR (D.paperRule T) x s (D.ht q.k))) ≤ (P.card : ℝ) * (samples J / 32) := by
    have := sum_le_sum hcost
    rwa [sum_const, nsmul_eq_mul] at this
  have hG : (D.hgG T q.k q.i q.c : ℝ) = P.card := rfl
  rw [hG, div_le_iff₀ (by positivity)]
  have : (P.card : ℝ) / 64 * (2 * samples J) = (P.card : ℝ) * (samples J / 32) := by ring
  rw [this]
  linarith

/-- The charge averaged over the optional-coin family. -/
theorem hg_charge_avg (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    {j : J} (q : D.SinglePair j) {m : ℕ} (hm : D.Top m (D.mark q.k)) (hmk : m < D.ht q.i)
    (hoppl : ∀ ω, ∀ c' ∈ (Tf ω).opp q.k q.c, ∃ t e, D.ht t < D.ht q.k ∧ c' = D.value t e) :
    D.hgCh w Tf q ≤ ∑ ω, w ω * ((D.hgG (Tf ω) q.k q.i q.c : ℝ) / 64) := by
  unfold hgCh
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (D.hg_charge hh complete (Tf ω) q hm hmk (hoppl ω)) (hw ω)

/-- **The unrepresented case** (Draft 8555–8557): with `X_ω, Y_ω ≥ 9/16 + g_ω/8` at every rule
of the family, the gain is at least `39/256`. -/
theorem hg_unrep_case (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b) {j : J}
    (q : D.SinglePair j) {m : ℕ} (hm : D.Top m (D.mark q.k)) (hmk : m < D.ht q.i)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hex : ∀ ω, ∀ S ∈ (Tf ω).excl q.k, ∀ v ∈ S, D.Below (D.ht q.i) v)
    (hwit : ∀ ω, ∀ w ∈ (Tf ω).wit q.k q.c, D.Below (D.ht q.i) w)
    (hoppl : ∀ ω, ∀ c' ∈ (Tf ω).opp q.k q.c, ∃ t e, D.ht t < D.ht q.k ∧ c' = D.value t e)
    (hZ : D.HomBoundP w Tf q.i q.b (D.mark q.k))
    (hX : ∀ ω, 9/16 + (D.hgG (Tf ω) q.k q.i q.c : ℝ)/8 ≤
      2 * D.E 0 (fun x => miss (D.mark q.k) x *
        ∑ s, ind (D.hgD (Tf ω) x s q.k q.i q.c)) / samples J)
    (hY : ∀ ω, 9/16 + (D.hgG (Tf ω) q.k q.i q.c : ℝ)/8 ≤
      4 * D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) *
        ∑ s, ind (D.hgD (Tf ω) x s q.k q.i q.c)) / samples J) :
    (39:ℝ)/256 ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  have hmark : D.Below (D.ht q.i) (D.mark q.k) := fun l hl => hm.1 l (by omega)
  have havg := D.hg_avg hh complete w Tf hw Δ hopp q hu hA hmark hex hwit hZ
  have hC := D.hg_charge_avg hh complete w Tf hw q hm hmk hoppl
  set G : Ω → ℝ := fun ω => (D.hgG (Tf ω) q.k q.i q.c : ℝ)
  have hXa : ∑ ω, w ω * (9/16 + G ω/8) ≤ D.hgX w Tf q :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hX ω) (hw ω)
  have hYa : ∑ ω, w ω * (9/16 + G ω/8) ≤ D.hgY w Tf q :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hY ω) (hw ω)
  have e1 : ∑ ω, w ω * (9/16 + G ω/8) = 9/16 + (∑ ω, w ω * G ω)/8 := by
    rw [show (fun ω => w ω * (9/16 + G ω/8)) = fun ω => (9/16) * w ω + (w ω * G ω)/8 by
      funext ω; ring, sum_add_distrib, ← mul_sum, hw1, ← sum_div]
    ring
  have e2 : ∑ ω, w ω * (G ω / 64) = (∑ ω, w ω * G ω)/64 := by
    rw [sum_div]; exact sum_congr rfl fun ω _ => by ring
  have hG0 : 0 ≤ ∑ ω, w ω * G ω := sum_nonneg fun ω _ => mul_nonneg (hw ω) (Nat.cast_nonneg _)
  rw [e1] at hXa hYa
  change D.hgCh w Tf q ≤ ∑ ω, w ω * (G ω / 64) at hC
  rw [e2] at hC
  linarith

end System
end Reservations.Selection
