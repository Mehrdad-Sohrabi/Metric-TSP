import Reservations.HighGainX

/-!
# sig:gain, case `k > m`: the cases `g = 0` and unrepresented `h_i` (Draft 8555–8563)

* `hg_acc_le`: acceptance implies the canonical requirements, `1{p accepted} ≤ I_i · 1{D}`;
  hence `X ≥ 4 E F(p)` and `Y ≥ 8 E[(1 − I_k) F(p)]` (`hg_X_ge`, `hg_Y_ge`).
* Averaged over the optional-coin family: `X̄ ≥ 15/32` from `AcceptAllP` (Draft 8563: "If
  `g = 0`, use `X ≥ 15/32`") and `Ȳ ≥ 3/8` from the homogeneous bound `HomBoundP` of `p` with the
  extra equation `d = h_k` (sig:hom).
* `hg_case_g0`: no postponed test in any rule of the family: `33/256 ≤ Σ_ω w_ω gainR_ω`
  (`(2·15/32 + 3/8)/16 + 3/64 = 33/256`).
* `hg_case_unrep`: unrepresented `h_i` (`UnrepShapesP`, `DescentA`): `36/256` (`X̄ ≥ 9/16 + ḡ/8`
  by `hg_X_unrep`, `Ȳ ≥ 3/8`, charges `≤ ḡ/64`).
* `HgRepOpenP`: the remaining case (represented `h_i` with a postponed test in some rule);
  `hg_open_of_cases`: `HighGainOpenP` from the test shapes, `AcceptAllP`, the two homogeneous
  bounds and `HgRepOpenP`.
-/

noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

/-- **Acceptance implies the canonical requirements.** -/
theorem hg_acc_le (T : PaperTests J A) (x : Mask A) (s : J → Bool) {i k : J} (c : Bool)
    (hki : D.ht k ≤ D.ht i) :
    ind (D.AllowedAt (D.paperRule T) x s i c) ≤ miss (D.mark i) x * ind (D.hgD T x s i k c) := by
  by_cases hal : D.AllowedAt (D.paperRule T) x s i c
  · obtain ⟨hx, hm, hr⟩ := hal
    have hmono : ∀ v, v ∈ D.LR (D.paperRule T) x s (D.ht k) →
        v ∈ D.LR (D.paperRule T) x s (D.ht i) := fun v hv => D.LR_mono _ x s hki hv
    have hD : D.hgD T x s i k c := by
      refine ⟨fun h => hm (hmono _ h), fun S hS hsub => hr.1 S hS (fun v hv => hmono _ (hsub hv)),
        fun w hw h => hr.2.1 w hw (hmono _ h), fun c' hc' _ h => hr.2.2 c' hc' (hmono _ h)⟩
    rw [ind_oneP ⟨hx, hm, hr⟩, ind_oneP hD, mul_one]
    simp [miss, ind, hx]
  · rw [ind_zeroP hal]
    exact mul_nonneg (ind_nonneg _) (ind_nonneg _)

variable [Fintype J]

/-- `Σ_s 1{p accepted} = 2 massR p`. -/
theorem hg_sum_acc (T : PaperTests J A) (x : Mask A) (i : J) (c : Bool) :
    ∑ s, ind (D.AllowedAt (D.paperRule T) x s i c) = 2 * D.massR (D.paperRule T) x (D.value i c) := by
  rw [D.mass_pairR _ x _ i]
  exact (sum_congr rfl fun s _ => D.slot_pairedR _ x s i c).symm

/-- `X ≥ 4 pickedR p`. -/
theorem hg_X_ge (T : PaperTests J A) {j : J} (q : D.SinglePair j) :
    4 * D.pickedR (D.paperRule T) q.k q.c ≤
      2 * D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, ind (D.hgD T x s q.k q.i q.c)) /
        samples J := by
  have hS := samples_pos (J := J)
  have hpt : ∀ x, 2 * D.massR (D.paperRule T) x (D.value q.k q.c) ≤
      miss (D.mark q.k) x * ∑ s, ind (D.hgD T x s q.k q.i q.c) := by
    intro x
    rw [← D.hg_sum_acc T x q.k q.c, mul_sum]
    exact sum_le_sum fun s _ => D.hg_acc_le T x s q.c q.earlier.le
  have he := D.ev_mono 0 (fun _ => fair) D.n hpt
  change D.E 0 _ ≤ D.E 0 _ at he
  rw [D.E_mul] at he
  unfold pickedR
  rw [show 4 * (D.E 0 (fun x => D.massR (D.paperRule T) x (D.value q.k q.c)) / samples J) =
    2 * (2 * D.E 0 (fun x => D.massR (D.paperRule T) x (D.value q.k q.c))) / samples J by ring]
  exact div_le_div_of_nonneg_right (by linarith) hS.le

/-- `Y ≥ 8 E[(1 − I_k) massR p]/S`. -/
theorem hg_Y_ge (T : PaperTests J A) {j : J} (q : D.SinglePair j) :
    8 * D.E 0 (fun x => (1 - miss (D.mark q.i) x) * D.massR (D.paperRule T) x (D.value q.k q.c)) /
        samples J ≤
      4 * D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) *
        ∑ s, ind (D.hgD T x s q.k q.i q.c)) / samples J := by
  have hS := samples_pos (J := J)
  have hpt : ∀ x, 2 * ((1 - miss (D.mark q.i) x) *
      D.massR (D.paperRule T) x (D.value q.k q.c)) ≤
      miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) * ∑ s, ind (D.hgD T x s q.k q.i q.c) := by
    intro x
    have h1 : 0 ≤ 1 - miss (D.mark q.i) x := by linarith [(miss_bounds (D.mark q.i) x).2]
    have h2 : 2 * D.massR (D.paperRule T) x (D.value q.k q.c) ≤
        miss (D.mark q.k) x * ∑ s, ind (D.hgD T x s q.k q.i q.c) := by
      rw [← D.hg_sum_acc T x q.k q.c, mul_sum]
      exact sum_le_sum fun s _ => D.hg_acc_le T x s q.c q.earlier.le
    have := mul_le_mul_of_nonneg_left h2 h1
    nlinarith
  have he := D.ev_mono 0 (fun _ => fair) D.n hpt
  change D.E 0 _ ≤ D.E 0 _ at he
  rw [D.E_mul] at he
  rw [div_le_div_iff_of_pos_right hS]
  linarith

/-- The averaged `X̄ ≥ 15/32` and `Ȳ ≥ 3/8`. -/
theorem hg_XY_avg {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A)
    (hw : ∀ ω, 0 ≤ w ω) {j : J} (q : D.SinglePair j) (acc : D.AcceptAllP w Tf)
    (hY : D.HomBoundP w Tf q.k q.c (D.mark q.i)) :
    (15:ℝ)/32 ≤ D.hgX w Tf q ∧ (3:ℝ)/8 ≤ D.hgY w Tf q := by
  have hS := samples_pos (J := J)
  constructor
  · have h := acc q.k q.c
    have : ∑ ω, w ω * (4 * D.pickedR (D.paperRule (Tf ω)) q.k q.c) ≤ D.hgX w Tf q :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (D.hg_X_ge (Tf ω) q) (hw ω)
    have e : ∑ ω, w ω * (4 * D.pickedR (D.paperRule (Tf ω)) q.k q.c) =
        4 * ∑ ω, w ω * D.pickedR (D.paperRule (Tf ω)) q.k q.c := by
      rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring
    rw [e] at this
    linarith
  · unfold HomBoundP at hY
    have : ∑ ω, w ω * (8 * D.E 0 (fun x => (1 - miss (D.mark q.i) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value q.k q.c)) / samples J) ≤ D.hgY w Tf q :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (D.hg_Y_ge (Tf ω) q) (hw ω)
    have e : ∑ ω, w ω * (8 * D.E 0 (fun x => (1 - miss (D.mark q.i) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value q.k q.c)) / samples J) =
        8 * (∑ ω, w ω * D.E 0 (fun x => (1 - miss (D.mark q.i) x) *
          D.massR (D.paperRule (Tf ω)) x (D.value q.k q.c))) / samples J := by
      rw [mul_sum, sum_div]; exact sum_congr rfl fun ω _ => by ring
    rw [e] at this
    have h3 : (3:ℝ)/8 ≤ 8 * (∑ ω, w ω * D.E 0 (fun x => (1 - miss (D.mark q.i) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value q.k q.c))) / samples J := by
      rw [le_div_iff₀ hS]; linarith
    linarith

/-- **No postponed test** (`g = 0` in every rule): `33/256 ≤ Σ_ω w_ω gainR_ω`. -/
theorem hg_case_g0 (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b) {j : J}
    (q : D.SinglePair j) {m : ℕ} (hm : D.Top m (D.mark q.k)) (hmk : m < D.ht q.i)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hex : ∀ ω, ∀ S ∈ (Tf ω).excl q.k, ∀ v ∈ S, D.Below (D.ht q.i) v)
    (hwit : ∀ ω, ∀ w ∈ (Tf ω).wit q.k q.c, D.Below (D.ht q.i) w)
    (hoppl : ∀ ω, ∀ c' ∈ (Tf ω).opp q.k q.c, ∃ t e, D.ht t < D.ht q.k ∧ c' = D.value t e)
    (hg0 : ∀ ω, D.hgG (Tf ω) q.k q.i q.c = 0)
    (acc : D.AcceptAllP w Tf) (hZ : D.HomBoundP w Tf q.i q.b (D.mark q.k))
    (hY : D.HomBoundP w Tf q.k q.c (D.mark q.i)) :
    (33:ℝ)/256 ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  have hmark : D.Below (D.ht q.i) (D.mark q.k) := fun l hl => hm.1 l (by omega)
  have havg := D.hg_avg hh complete w Tf hw Δ hopp q hu hA hmark hex hwit hZ
  have hC := D.hg_charge_avg hh complete w Tf hw q hm hmk hoppl
  simp only [hg0, Nat.cast_zero, zero_div, mul_zero, sum_const_zero] at hC
  obtain ⟨hX, hY'⟩ := D.hg_XY_avg w Tf hw q acc hY
  linarith

/-- **Unrepresented `h_i`**: `36/256 ≤ Σ_ω w_ω gainR_ω`. -/
theorem hg_case_unrep (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (P : ∀ ω, D.DescentA (Tf ω)) {j : J} (q : D.SinglePair j) {m : ℕ}
    (hm : D.Top m (D.mark q.k)) (hmk : m < D.ht q.i) (hrep : ¬D.Represented (D.mark q.k))
    (hsh : ∀ ω, D.UnrepShapesP (P ω) q.k q.c)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hex : ∀ ω, ∀ S ∈ (Tf ω).excl q.k, ∀ v ∈ S, D.Below (D.ht q.i) v)
    (hZ : D.HomBoundP w Tf q.i q.b (D.mark q.k))
    (hY : D.HomBoundP w Tf q.k q.c (D.mark q.i)) :
    (36:ℝ)/256 ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  have hmark : D.Below (D.ht q.i) (D.mark q.k) := fun l hl => hm.1 l (by omega)
  have hwit : ∀ ω, ∀ w ∈ (Tf ω).wit q.k q.c, D.Below (D.ht q.i) w := by
    intro ω w hw'
    rw [(hsh ω).1] at hw'
    exact absurd hw' (notMem_empty _)
  have hoppl : ∀ ω, ∀ c' ∈ (Tf ω).opp q.k q.c, ∃ t e, D.ht t < D.ht q.k ∧ c' = D.value t e :=
    fun ω => (hsh ω).2.2.1
  have havg := D.hg_avg hh complete w Tf hw (fun ω => (P ω).toDescentM) (fun ω => (P ω).hopp) q
    hu hA hmark hex hwit hZ
  have hC := D.hg_charge_avg hh complete w Tf hw q hm hmk hoppl
  -- `X̄ ≥ 9/16 + ḡ/8`
  set G : Ω → ℝ := fun ω => (D.hgG (Tf ω) q.k q.i q.c : ℝ)
  have hXω : ∀ ω, 9/16 + G ω/8 ≤ 2 * D.E 0 (fun x => miss (D.mark q.k) x *
      ∑ s, ind (D.hgD (Tf ω) x s q.k q.i q.c)) / samples J := by
    intro ω
    obtain ⟨hw0, hexcl, hopl, hdel⟩ := hsh ω
    exact D.hg_X_unrep hh complete (Tf ω) (P ω).hR (P ω).toDescentM (P ω).hopp q hm hmk hrep
      hw0 hexcl hopl hdel
  have hXa : ∑ ω, w ω * (9/16 + G ω/8) ≤ D.hgX w Tf q :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hXω ω) (hw ω)
  have e1 : ∑ ω, w ω * (9/16 + G ω/8) = 9/16 + (∑ ω, w ω * G ω)/8 := by
    rw [show (fun ω => w ω * (9/16 + G ω/8)) = fun ω => (9/16) * w ω + (w ω * G ω)/8 by
      funext ω; ring, sum_add_distrib, ← mul_sum, hw1, ← sum_div]
    ring
  have e2 : ∑ ω, w ω * (G ω / 64) = (∑ ω, w ω * G ω)/64 := by
    rw [sum_div]; exact sum_congr rfl fun ω _ => by ring
  rw [e1] at hXa
  change D.hgCh w Tf q ≤ ∑ ω, w ω * (G ω / 64) at hC
  rw [e2] at hC
  -- `Ȳ ≥ 3/8` from the homogeneous bound of `p`
  have hYa : (3:ℝ)/8 ≤ D.hgY w Tf q := by
    have hS := samples_pos (J := J)
    unfold HomBoundP at hY
    have : ∑ ω, w ω * (8 * D.E 0 (fun x => (1 - miss (D.mark q.i) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value q.k q.c)) / samples J) ≤ D.hgY w Tf q :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (D.hg_Y_ge (Tf ω) q) (hw ω)
    have e : ∑ ω, w ω * (8 * D.E 0 (fun x => (1 - miss (D.mark q.i) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value q.k q.c)) / samples J) =
        8 * (∑ ω, w ω * D.E 0 (fun x => (1 - miss (D.mark q.i) x) *
          D.massR (D.paperRule (Tf ω)) x (D.value q.k q.c))) / samples J := by
      rw [mul_sum, sum_div]; exact sum_congr rfl fun ω _ => by ring
    rw [e] at this
    have h3 : (3:ℝ)/8 ≤ 8 * (∑ ω, w ω * D.E 0 (fun x => (1 - miss (D.mark q.i) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value q.k q.c))) / samples J := by
      rw [le_div_iff₀ hS]; linarith
    linarith
  have hG0 : 0 ≤ ∑ ω, w ω * G ω := sum_nonneg fun ω _ => mul_nonneg (hw ω) (Nat.cast_nonneg _)
  linarith

/-- **The remaining case of `HighGainOpenP`**: `h_i` represented and some rule of the family
postpones an opposite test (Draft 8559–8610: the refined charges `3/256` and the saving
`1/256`). -/
def HgRepOpenP {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A) : Prop :=
  ∀ j (q : D.SinglePair j), D.height (D.mark q.k) < D.ht q.i → D.Represented (D.mark q.k) →
    ¬(∀ ω, D.hgG (Tf ω) q.k q.i q.c = 0) →
    (33/256 : ℝ) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j

/-- **`HighGainOpenP` from the test shapes, sig:accept, (sig:hom) and the remaining case.** -/
theorem hg_open_of_cases (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (P : ∀ ω, D.DescentA (Tf ω)) (acc : D.AcceptAllP w Tf)
    (hsh : ∀ j (q : D.SinglePair j), D.height (D.mark q.k) < D.ht q.i →
      (∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j) ∧
      (∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j) ∧
      (∀ ω, ∀ S ∈ (Tf ω).excl q.k, ∀ v ∈ S, D.Below (D.ht q.i) v) ∧
      (∀ ω, ∀ w ∈ (Tf ω).wit q.k q.c, D.Below (D.ht q.i) w) ∧
      (∀ ω, ∀ c' ∈ (Tf ω).opp q.k q.c, ∃ t e, D.ht t < D.ht q.k ∧ c' = D.value t e) ∧
      (¬D.Represented (D.mark q.k) → ∀ ω, D.UnrepShapesP (P ω) q.k q.c) ∧
      D.HomBoundP w Tf q.i q.b (D.mark q.k) ∧ D.HomBoundP w Tf q.k q.c (D.mark q.i))
    (hrest : D.HgRepOpenP w Tf) :
    D.HighGainOpenP w Tf := by
  intro j q hlt
  obtain ⟨hu, hA, hex, hwit, hoppl, hun, hZ, hY⟩ := hsh j q hlt
  have hm := D.height_top reg (hh.nz q.k)
  by_cases hrep : D.Represented (D.mark q.k)
  · by_cases hg : ∀ ω, D.hgG (Tf ω) q.k q.i q.c = 0
    · exact D.hg_case_g0 hh reg.complete w Tf hw (fun ω => (P ω).toDescentM)
        (fun ω => (P ω).hopp) q hm hlt hu hA hex hwit hoppl hg acc hZ hY
    · exact hrest j q hlt hrep hg
  · have h36 := D.hg_case_unrep hh reg.complete w Tf hw hw1 P q hm hlt hrep (hun hrep) hu hA hex hZ hY
    linarith

end System
end Reservations.Selection
