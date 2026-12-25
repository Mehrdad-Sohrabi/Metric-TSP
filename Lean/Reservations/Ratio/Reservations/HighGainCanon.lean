import Reservations.HighGainXYZ
import Reservations.PaperHomAll

/-!
# sig:gain, case `k > m`: the canonical weight `D`, and `HighGainOpenP` from three averages

Draft 8528–8535: "Postpone the `g ≤ 2` opposite tests for `p` at indices `t ≥ k`. Let `D`
indicate satisfaction of all other requirements, apart from designation and `I_i` ...
Thus `D` is known before the designation at `k`."

* `hgD`, `hgC`: for the owner `i = q.k` of `p`, designation `c = q.c`, and the lower owner
  `k = q.i`, `hgD` collects the requirements of `p` evaluated in the span at time `ht k`
  (before the designation at `k`): the mark `h_i ∉ L`, no exclusion set of `R_i` in `L`, no
  witness of `c` in `L`, no opposite test below `ht k` agreeing; `hgC` counts the postponed
  opposite tests (not below `ht k`) agreeing at time `ht i`.
* `hgD_flip`: `hgD` does not see the designation at `k`; `hg_acc`: `I_i · D · (1 − C) ≤ 1{p
  accepted}` when the mark, the exclusion sets and the witnesses lie below `ht k` (Draft: tops
  `≤ m < k`).
* `hg_xyz_canon`: (sig:XYZ) for the canonical `D, C`.
* `HgAvgP` (the three averages `X, Y, Ch` over the optional-coin family), `hg_avg`:
  `Σ_ω w_ω gainR_ω ≥ (2X̄ + Ȳ)/16 + Z̄ − C̄`; `hg_open_of_avg`: `HighGainOpenP` from
  `Z̄ ≥ 3/64` (`HomBoundP`, B's `homAll_descP`) and per single pair with `m < k` the canonical
  averages with `(2X̄ + Ȳ)/16 + 3/64 − C̄ ≥ 33/256`;
* `hg_unrep_arith`, `hg_rep_arith`: the draft's two numerical cases (Draft 8555–8569):
  `X̄, Ȳ ≥ 9/16 + g/8`, `C̄ ≤ g/64` gives `39/256`; `X̄ ≥ (7+g)/16`, `Ȳ ≥ (6+g)/16`,
  `C̄ ≤ (3g − 1)/256` gives `33/256`.
-/

noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

/-- The canonical `D` (Draft 8529–8533): the requirements of designation `c` at `i` that are
known before the designation at `k`, evaluated in the span at time `ht k`. -/
def hgD (T : PaperTests J A) (x : Mask A) (s : J → Bool) (i k : J) (c : Bool) : Prop :=
  D.mark i ∉ pins D.raw (D.runR (D.paperRule T) x s (D.ht k)) ∧
  (∀ S ∈ T.excl i, ¬((S : Set A) ⊆ pins D.raw (D.runR (D.paperRule T) x s (D.ht k)))) ∧
  (∀ w ∈ T.wit i c, w ∉ pins D.raw (D.runR (D.paperRule T) x s (D.ht k))) ∧
  (∀ c' ∈ T.opp i c, D.Below (D.ht k) c' →
    D.mark i + c' ∉ pins D.raw (D.runR (D.paperRule T) x s (D.ht k)))

/-- The postponed opposite tests (Draft 8528–8529), agreeing at time `ht i`. -/
def hgC (T : PaperTests J A) (x : Mask A) (s : J → Bool) (i k : J) (c : Bool) : ℝ :=
  ∑ c' ∈ (T.opp i c).filter (fun c' => ¬ D.Below (D.ht k) c'),
    ind (D.mark i + c' ∈ pins D.raw (D.runR (D.paperRule T) x s (D.ht i)))

theorem hgC_nonneg (T : PaperTests J A) (x : Mask A) (s : J → Bool) (i k : J) (c : Bool) :
    0 ≤ D.hgC T x s i k c := sum_nonneg fun _ _ => ind_nonneg _

/-- `D` does not see the designation at `k`. -/
theorem hgD_flip (T : PaperTests J A) (x : Mask A) (s : J → Bool) (i k : J) (c : Bool) :
    ind (D.hgD T x (flip k s) i k c) = ind (D.hgD T x s i k c) := by
  unfold hgD
  rw [D.flip_runR]

/-- **`I_i · D · (1 − C) ≤ 1{p accepted}`** when the mark of `i`, the exclusion sets of `R_i`
and the witnesses of `c` lie below `ht k ≤ ht i`. -/
theorem hg_acc (T : PaperTests J A) (x : Mask A) (s : J → Bool) {i k : J} (c : Bool)
    (hki : D.ht k ≤ D.ht i) (hmark : D.Below (D.ht k) (D.mark i))
    (hex : ∀ S ∈ T.excl i, ∀ v ∈ S, D.Below (D.ht k) v)
    (hwit : ∀ w ∈ T.wit i c, D.Below (D.ht k) w) :
    miss (D.mark i) x * ind (D.hgD T x s i k c) * (1 - D.hgC T x s i k c) ≤
      ind (D.AllowedAt (D.paperRule T) x s i c) := by
  have hC0 := D.hgC_nonneg T x s i k c
  have hst : ∀ v, D.Below (D.ht k) v →
      (v ∈ pins D.raw (D.runR (D.paperRule T) x s (D.ht i)) ↔
        v ∈ pins D.raw (D.runR (D.paperRule T) x s (D.ht k))) :=
    fun v hv => D.stableR (D.paperRule T) x s hv hki
  have hm0 : 0 ≤ miss (D.mark i) x * ind (D.hgD T x s i k c) :=
    mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have hm1 : miss (D.mark i) x * ind (D.hgD T x s i k c) ≤ 1 :=
    mul_le_one₀ (ind_le_one _) (ind_nonneg _) (ind_le_one _)
  by_cases hal : D.AllowedAt (D.paperRule T) x s i c
  · rw [ind_oneP hal]
    nlinarith
  · -- some requirement fails
    have hzero : miss (D.mark i) x * ind (D.hgD T x s i k c) = 0 ∨ 1 ≤ D.hgC T x s i k c := by
      unfold AllowedAt at hal
      by_cases hx : x (D.mark i) = 0
      · by_cases hD : D.hgD T x s i k c
        · right
          obtain ⟨d1, d2, d3, d4⟩ := hD
          have hrule : ¬D.paperRule T i c (D.runR (D.paperRule T) x s (D.ht i)) := by
            intro hr
            exact hal ⟨hx, fun hmem => d1 ((hst _ hmark).mp hmem), hr⟩
          unfold paperRule at hrule
          by_cases e1 : ∀ S ∈ T.excl i,
              ¬((S : Set A) ⊆ pins D.raw (D.runR (D.paperRule T) x s (D.ht i)))
          · by_cases e2 : ∀ w ∈ T.wit i c, w ∉ pins D.raw (D.runR (D.paperRule T) x s (D.ht i))
            · have e3 : ¬∀ c' ∈ T.opp i c,
                  D.mark i + c' ∉ pins D.raw (D.runR (D.paperRule T) x s (D.ht i)) :=
                fun h => hrule ⟨e1, e2, h⟩
              push Not at e3
              obtain ⟨c', hc', hmem⟩ := e3
              by_cases hlow : D.Below (D.ht k) c'
              · exact absurd ((hst _ (D.below_add hmark hlow)).mp hmem) (d4 c' hc' hlow)
              · have hin : c' ∈ (T.opp i c).filter (fun c' => ¬ D.Below (D.ht k) c') :=
                  mem_filter.mpr ⟨hc', hlow⟩
                have := single_le_sum (f := fun c' =>
                  ind (D.mark i + c' ∈ pins D.raw (D.runR (D.paperRule T) x s (D.ht i))))
                  (fun _ _ => ind_nonneg _) hin
                rw [ind_oneP hmem] at this
                exact this
            · exfalso
              push Not at e2
              obtain ⟨w, hw, hmem⟩ := e2
              exact d3 w hw ((hst _ (hwit w hw)).mp hmem)
          · exfalso
            push Not at e1
            obtain ⟨S, hS, hsub⟩ := e1
            refine d2 S hS fun v hv => ?_
            exact (hst _ (hex S hS v (by exact_mod_cast hv))).mp (hsub hv)
        · left
          rw [ind_zeroP hD, mul_zero]
      · left
        rw [show miss (D.mark i) x = 0 by simp [miss, ind, hx], zero_mul]
    rw [ind_zeroP hal]
    rcases hzero with h0 | h1
    · rw [h0, zero_mul]
    · nlinarith

variable [Fintype J]

/-- **(sig:XYZ) for the canonical `D` and `C`.** -/
theorem hg_xyz_canon (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (q : D.SinglePair j)
    (hu : ({D.value q.k q.c} : Finset A) ∈ T.excl j)
    (hA : ({D.value q.i q.b} : Finset A) ∈ T.excl j)
    (hmark : D.Below (D.ht q.i) (D.mark q.k))
    (hex : ∀ S ∈ T.excl q.k, ∀ v ∈ S, D.Below (D.ht q.i) v)
    (hwit : ∀ w ∈ T.wit q.k q.c, D.Below (D.ht q.i) w) :
    (2 * (2 * D.E 0 (fun x => miss (D.mark q.k) x *
          ∑ s, ind (D.hgD T x s q.k q.i q.c)) / samples J) +
        4 * D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) *
          ∑ s, ind (D.hgD T x s q.k q.i q.c)) / samples J) / 16 +
      D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
        D.massR (D.paperRule T) x (D.value q.i q.b)) / samples J -
      D.E 0 (fun x => ∑ s, miss (D.mark q.k) x * ind (D.hgD T x s q.k q.i q.c) *
        D.hgC T x s q.k q.i q.c *
        (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b)))) / (2 * samples J)
    ≤ D.gainR (D.paperRule T) j :=
  D.hg_xyz hh complete T Δ hopp q hu hA (fun x s => ind (D.hgD T x s q.k q.i q.c))
    (fun x s => D.hgC T x s q.k q.i q.c) (fun _ _ => ind_nonneg _)
    (fun x s => D.hgD_flip T x s q.k q.i q.c)
    (fun x s => D.hg_acc T x s q.c q.earlier.le hmark hex hwit)

/-- The three averages of the canonical decomposition over the optional-coin family. -/
def hgX {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A) {j : J}
    (q : D.SinglePair j) : ℝ :=
  ∑ ω, w ω * (2 * D.E 0 (fun x => miss (D.mark q.k) x *
    ∑ s, ind (D.hgD (Tf ω) x s q.k q.i q.c)) / samples J)

def hgY {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A) {j : J}
    (q : D.SinglePair j) : ℝ :=
  ∑ ω, w ω * (4 * D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) *
    ∑ s, ind (D.hgD (Tf ω) x s q.k q.i q.c)) / samples J)

def hgCh {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A) {j : J}
    (q : D.SinglePair j) : ℝ :=
  ∑ ω, w ω * (D.E 0 (fun x => ∑ s, miss (D.mark q.k) x * ind (D.hgD (Tf ω) x s q.k q.i q.c) *
    D.hgC (Tf ω) x s q.k q.i q.c *
    (1 - ind (D.FallsR (D.paperRule (Tf ω)) x s (D.value q.i q.b)))) / (2 * samples J))

/-- **(sig:XYZ) averaged** over the optional-coin family, with `Z̄ ≥ 3/64` (`HomBoundP`). -/
theorem hg_avg (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b) {j : J}
    (q : D.SinglePair j)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hmark : D.Below (D.ht q.i) (D.mark q.k))
    (hex : ∀ ω, ∀ S ∈ (Tf ω).excl q.k, ∀ v ∈ S, D.Below (D.ht q.i) v)
    (hwit : ∀ ω, ∀ w ∈ (Tf ω).wit q.k q.c, D.Below (D.ht q.i) w)
    (hZ : D.HomBoundP w Tf q.i q.b (D.mark q.k)) :
    (2 * D.hgX w Tf q + D.hgY w Tf q) / 16 + 3/64 - D.hgCh w Tf q ≤
      ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  have hS := samples_pos (J := J)
  have key : ∀ ω, w ω * ((2 * (2 * D.E 0 (fun x => miss (D.mark q.k) x *
          ∑ s, ind (D.hgD (Tf ω) x s q.k q.i q.c)) / samples J) +
        4 * D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) *
          ∑ s, ind (D.hgD (Tf ω) x s q.k q.i q.c)) / samples J) / 16 +
      D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) / samples J -
      D.E 0 (fun x => ∑ s, miss (D.mark q.k) x * ind (D.hgD (Tf ω) x s q.k q.i q.c) *
        D.hgC (Tf ω) x s q.k q.i q.c *
        (1 - ind (D.FallsR (D.paperRule (Tf ω)) x s (D.value q.i q.b)))) / (2 * samples J))
      ≤ w ω * D.gainR (D.paperRule (Tf ω)) j := fun ω =>
    mul_le_mul_of_nonneg_left (D.hg_xyz_canon hh complete (Tf ω) (Δ ω) (hopp ω) q (hu ω) (hA ω)
      hmark (hex ω) (hwit ω)) (hw ω)
  have hsum := sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => key ω
  -- the `Z` part: `HomBoundP` is `3 S ≤ 64 Σ w E[(1 − I_i) massR a]`
  have hZ' : (3:ℝ)/64 ≤ ∑ ω, w ω * (D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
      D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) / samples J) := by
    unfold HomBoundP at hZ
    have e : ∑ ω, w ω * (D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) / samples J) =
        (∑ ω, w ω * D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
          D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b))) / samples J := by
      rw [sum_div]
      exact sum_congr rfl fun ω _ => by ring
    rw [e, le_div_iff₀ hS]
    linarith
  have e2 : ∑ ω, w ω * ((2 * (2 * D.E 0 (fun x => miss (D.mark q.k) x *
          ∑ s, ind (D.hgD (Tf ω) x s q.k q.i q.c)) / samples J) +
        4 * D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) *
          ∑ s, ind (D.hgD (Tf ω) x s q.k q.i q.c)) / samples J) / 16 +
      D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) / samples J -
      D.E 0 (fun x => ∑ s, miss (D.mark q.k) x * ind (D.hgD (Tf ω) x s q.k q.i q.c) *
        D.hgC (Tf ω) x s q.k q.i q.c *
        (1 - ind (D.FallsR (D.paperRule (Tf ω)) x s (D.value q.i q.b)))) / (2 * samples J)) =
      (2 * D.hgX w Tf q + D.hgY w Tf q) / 16 +
        ∑ ω, w ω * (D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
          D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) / samples J) - D.hgCh w Tf q := by
    unfold hgX hgY hgCh
    rw [mul_sum, ← sum_add_distrib, sum_div, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  rw [e2] at hsum
  linarith

/-- **`HighGainOpenP` from the canonical averages**: per single pair with `m < k`, the test
shapes (mark, `R_i` sets and witnesses below `ht k`), `Z̄ ≥ 3/64` (`HomBoundP`), and
`(2X̄ + Ȳ)/16 + 3/64 − C̄ ≥ 33/256`. -/
theorem hg_open_of_avg (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (hin : ∀ j (q : D.SinglePair j), D.height (D.mark q.k) < D.ht q.i →
      (∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j) ∧
      (∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j) ∧
      D.Below (D.ht q.i) (D.mark q.k) ∧
      (∀ ω, ∀ S ∈ (Tf ω).excl q.k, ∀ v ∈ S, D.Below (D.ht q.i) v) ∧
      (∀ ω, ∀ w ∈ (Tf ω).wit q.k q.c, D.Below (D.ht q.i) w) ∧
      D.HomBoundP w Tf q.i q.b (D.mark q.k) ∧
      (33:ℝ)/256 ≤ (2 * D.hgX w Tf q + D.hgY w Tf q) / 16 + 3/64 - D.hgCh w Tf q) :
    D.HighGainOpenP w Tf := by
  intro j q hlt
  obtain ⟨hu, hA, hmark, hex, hwit, hZ, hnum⟩ := hin j q hlt
  exact hnum.trans (D.hg_avg hh complete w Tf hw Δ hopp q hu hA hmark hex hwit hZ)

/-- The draft's unrepresented case (Draft 8555–8557): `X̄, Ȳ ≥ 9/16 + g/8`, `C̄ ≤ g/64`. -/
theorem hg_unrep_arith {X Y C g : ℝ} (hg : 0 ≤ g) (hX : 9/16 + g/8 ≤ X) (hY : 9/16 + g/8 ≤ Y)
    (hC : C ≤ g/64) : (39:ℝ)/256 ≤ (2 * X + Y) / 16 + 3/64 - C := by
  linarith

/-- The draft's represented case (Draft 8559–8569): `X̄ ≥ (7+g)/16`, `Ȳ ≥ (6+g)/16` and charges
`C̄ ≤ (3g − 1)/256` after the saving of `1/256`. -/
theorem hg_rep_arith {X Y C g : ℝ} (hX : (7 + g)/16 ≤ X) (hY : (6 + g)/16 ≤ Y)
    (hC : C ≤ (3 * g - 1)/256) : (33:ℝ)/256 ≤ (2 * X + Y) / 16 + 3/64 - C := by
  linarith

end System
end Reservations.Selection
