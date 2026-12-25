import Reservations.PaperBridge

/-!
# The gains for either designation (`gainRb j ds`)

The paper's tests depend on the designation, so the second comparison (`second_comparisonP`)
uses the gain `gainRb j ds = 1 - 2 collapseR j - 4 pickedR j ds` of **each** designation `ds`.
`PaperLosses`, `PaperGains` and `PaperGainMix` treat `ds = true` (`gainR = gainRb · true`); the
proofs do not use the value of the designation. This file repeats them for an arbitrary `ds`
(suffix `E`): `witness_gainRE`, the double gains (`gain_double_exclPE` … `gain_double_threePE`,
`DoubleGainCfgPE`, `gain_double_mixPE`), the single gain for `k ≤ m` (`gain_single_lowPE`,
`gain_single_mixPE` with `HighGainOpenPE`), and the `gain` field for the designation `ds`
(`drawGainPE`). With `ds = true` and `false` these supply the `gain` field of `DrawGainP`.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

variable [Fintype J]

omit [Fintype J] in
/-- Acceptance of the designation `ds` at a single `j` excludes both witnesses (the test
`R_j` of Draft 8207–8208); a collapsed pair of witnesses collapses the mark. -/
theorem witness_sRE (T : PaperTests J A) (ds : Bool) (x : Mask A) (s : J → Bool) {j i l : J} {b d : Bool}
    (hij : D.ht i < D.ht j) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b + D.value l d)
    (hu : ({D.value i b} : Finset A) ∈ T.excl j) (hA : ({D.value l d} : Finset A) ∈ T.excl j) :
    ind (D.AllowedAt (D.paperRule T) x s j ds) ≤ miss (D.mark j) x *
      (1 - ind (D.FallsR (D.paperRule T) x s (D.value i b))
        - ind (D.FallsR (D.paperRule T) x s (D.value l d))
        + ind (D.FallsR (D.paperRule T) x s (D.mark j))) := by
  have hbu : D.Below (D.ht j) (D.value i b) := fun t ht => (D.top i b).1 t (by omega)
  have hbA : D.Below (D.ht j) (D.value l d) := fun t ht => (D.top l d).1 t (by omega)
  have hFu := D.stableR (D.paperRule T) x s hbu (D.bound j).le
  have hFA := D.stableR (D.paperRule T) x s hbA (D.bound j).le
  have hboth : D.FallsR (D.paperRule T) x s (D.value i b) →
      D.FallsR (D.paperRule T) x s (D.value l d) → D.FallsR (D.paperRule T) x s (D.mark j) := by
    intro h1 h2
    unfold FallsR at h1 h2 ⊢
    rw [ha]
    exact (D.LR (D.paperRule T) x s D.n).add_mem h1 h2
  by_cases hal : D.AllowedAt (D.paperRule T) x s j ds
  · have hx := hal.1
    have hrule := hal.2.2
    have hnu : ¬D.FallsR (D.paperRule T) x s (D.value i b) := fun h =>
      hrule.1 _ hu (by rw [Finset.coe_singleton,Set.singleton_subset_iff]; exact hFu.mp h)
    have hnA : ¬D.FallsR (D.paperRule T) x s (D.value l d) := fun h =>
      hrule.1 _ hA (by rw [Finset.coe_singleton,Set.singleton_subset_iff]; exact hFA.mp h)
    have h1 : ind (D.AllowedAt (D.paperRule T) x s j ds) = 1 := by simp [ind,hal]
    have h2 : miss (D.mark j) x = 1 := by simp [miss,ind,hx]
    have h3 : ind (D.FallsR (D.paperRule T) x s (D.value i b)) = 0 := by simp [ind,hnu]
    have h4 : ind (D.FallsR (D.paperRule T) x s (D.value l d)) = 0 := by simp [ind,hnA]
    rw [h1,h2,h3,h4]
    linarith only [ind_nonneg (D.FallsR (D.paperRule T) x s (D.mark j))]
  · rw [show ind (D.AllowedAt (D.paperRule T) x s j ds) = 0 by simp [ind,hal]]
    apply mul_nonneg (miss_bounds _ x).1
    unfold ind
    split_ifs with h1 h2 h3 <;> first | exact absurd (hboth h1 h2) h3 | norm_num
omit [Fintype J] in
theorem witness_pairRE (T : PaperTests J A) (ds : Bool) (x : Mask A) (s : J → Bool) {j i l : J} {b d : Bool}
    (hij : D.ht i < D.ht j) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b + D.value l d)
    (hu : ({D.value i b} : Finset A) ∈ T.excl j) (hA : ({D.value l d} : Finset A) ∈ T.excl j) :
    ind (D.FallsR (D.paperRule T) x s (D.value j ds)) +
      ind (D.FallsR (D.paperRule T) x (flip j s) (D.value j ds)) ≤
      miss (D.mark j) x - miss (D.mark j) x * ind (D.FallsR (D.paperRule T) x s (D.value i b))
        - miss (D.mark j) x * ind (D.FallsR (D.paperRule T) x s (D.value l d))
        + miss (D.mark j) x * ind (D.FallsR (D.paperRule T) x s (D.mark j)) := by
  rw [D.slot_pairedR]
  have h := D.witness_sRE T ds x s hij hlt ha hu hA
  linarith only [h]
theorem witness_massRE (T : PaperTests J A) (ds : Bool) (x : Mask A) {j i l : J} {b d : Bool}
    (hij : D.ht i < D.ht j) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b + D.value l d)
    (hu : ({D.value i b} : Finset A) ∈ T.excl j) (hA : ({D.value l d} : Finset A) ∈ T.excl j) :
    2*D.massR (D.paperRule T) x (D.value j ds) ≤
      miss (D.mark j) x * samples J
        - miss (D.mark j) x * D.massR (D.paperRule T) x (D.value i b)
        - miss (D.mark j) x * D.massR (D.paperRule T) x (D.value l d)
        + miss (D.mark j) x * D.massR (D.paperRule T) x (D.mark j) := by
  rw [D.mass_pairR _ x _ j]
  refine (sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) =>
    D.witness_pairRE T ds x s hij hlt ha hu hA).trans (le_of_eq ?_)
  simp only [massR,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    samples]
  ring
/-- The analogue of `witness_gain` for the paper's pass: with both witnesses of a single
representation among the exclusions of `R_j`, the gain at `j` is at least the two witness picks
minus three times the mark collapse. -/
theorem witness_gainRE (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (ds : Bool)
    {j i l : J} {b d : Bool} (hlt : D.ht l < D.ht i) (ha : D.mark j = D.value i b + D.value l d)
    (hu : ({D.value i b} : Finset A) ∈ T.excl j) (hA : ({D.value l d} : Finset A) ∈ T.excl j) :
    D.pickedR (D.paperRule T) i b + D.pickedR (D.paperRule T) l d
      - 3*D.collapseR (D.paperRule T) j ≤ D.gainRb (D.paperRule T) j ds := by
  have hbA : D.Below (D.ht i) (D.value l d) := fun t ht => (D.top l d).1 t (by omega)
  have htop : D.Top (D.ht i) (D.mark j) := by
    rw [ha]
    constructor
    · intro t htt
      rw [map_add,(D.top i b).1 t htt,hbA t (by omega),zero_add]
    · rw [map_add,(D.top i b).2,hbA _ le_rfl,add_zero]
  have hij : D.ht i < D.ht j := D.lower_top htop (D.mark_lower j)
  have hk : D.ht i < D.n := lt_trans hij (D.bound j)
  have he : D.E 0 (fun x => 2*D.massR (D.paperRule T) x (D.value j ds)) ≤
      D.E 0 (fun x => miss (D.mark j) x * samples J
        - miss (D.mark j) x * D.massR (D.paperRule T) x (D.value i b)
        - miss (D.mark j) x * D.massR (D.paperRule T) x (D.value l d)
        + miss (D.mark j) x * D.massR (D.paperRule T) x (D.mark j)) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    exact D.witness_massRE T ds x hij hlt ha hu hA
  rw [D.E_mul,D.E_add,D.E_sub,D.E_sub,D.E_mul',D.miss_mean,D.fair_mark hh complete j,
    D.fair_draw htop hk (D.earlier_massR _ i (D.top i b)),
    D.fair_draw htop hk (D.earlier_mono (D.earlier_massR _ l (D.top l d)) hlt.le)] at he
  have hS := samples_pos (J := J)
  unfold gainRb
  unfold collapseR lossR pickedR
  set S := samples J
  set Ev := D.E 0 (fun x => D.massR (D.paperRule T) x (D.value j ds))
  set Eu := D.E 0 (fun x => D.massR (D.paperRule T) x (D.value i b))
  set EA := D.E 0 (fun x => D.massR (D.paperRule T) x (D.value l d))
  set Eh := D.E 0 (fun x => miss (D.mark j) x * D.massR (D.paperRule T) x (D.mark j))
  have key : 4*Ev ≤ S - Eu - EA + 2*Eh := by linarith only [he]
  have key' := div_le_div_of_nonneg_right key hS.le
  rw [add_div,sub_div,sub_div,div_self hS.ne',mul_div_assoc,mul_div_assoc] at key'
  have e1 : Eu/S + EA/S - 3*(2*(Eh/S)) ≤ 1 - 2*(2*(Eh/S)) - 4*(Ev/S) := by
    linarith only [key']
  exact e1


/-- The gain of a double in exclusion form. -/
theorem gain_double_exclPE (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (h : D.Doubled j) (ds : Bool) :
    D.gainRb (D.paperRule T) j ds = 2 * D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j ds)) / samples J := by
  rw [gainRb, D.double_collapseM Δ T hopp h.lt h.lt' h.left h.right,
    D.picked_exclR _ hh complete j ds]
  have hS := samples_pos (J := J)
  field_simp
  ring

/-- Two witnesses of the designation `ds` of a double: the gain is at least the two picks
minus the intersection. -/
theorem gain_double_twoPE (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (h : D.Doubled j) (ds : Bool)
    {k₁ k₂ : J} {c₁ c₂ : Bool} (hw₁ : D.value k₁ c₁ ∈ T.wit j ds)
    (hw₂ : D.value k₂ c₂ ∈ T.wit j ds) (hk₁ : D.ht k₁ ≤ D.ht h.i) (hk₂ : D.ht k₂ ≤ D.ht h.i) :
    D.pickedR (D.paperRule T) k₁ c₁ + D.pickedR (D.paperRule T) k₂ c₂ -
      2 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
        ind (D.FallsR (D.paperRule T) x s (D.value k₁ c₁) ∧
          D.FallsR (D.paperRule T) x s (D.value k₂ c₂))) / samples J ≤
      D.gainRb (D.paperRule T) j ds := by
  have hS := samples_pos (J := J)
  have htop : D.Top (D.ht h.i) (D.mark j) := D.repr_top h.d h.b h.lt h.left
  have hin : D.ht h.i < D.n := lt_trans h.top (D.bound j)
  have hk₁j : D.ht k₁ < D.ht j := lt_of_le_of_lt hk₁ h.top
  have hk₂j : D.ht k₂ < D.ht j := lt_of_le_of_lt hk₂ h.top
  have hpt : ∀ x : Mask A, miss (D.mark j) x * D.massR (D.paperRule T) x (D.value k₁ c₁) +
      miss (D.mark j) x * D.massR (D.paperRule T) x (D.value k₂ c₂) -
      miss (D.mark j) x * ∑ s : J → Bool,
        ind (D.FallsR (D.paperRule T) x s (D.value k₁ c₁) ∧
          D.FallsR (D.paperRule T) x s (D.value k₂ c₂)) ≤
      miss (D.mark j) x * ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j ds) := by
    intro x
    have h1 : D.massR (D.paperRule T) x (D.value k₁ c₁) +
        D.massR (D.paperRule T) x (D.value k₂ c₂) - ∑ s : J → Bool,
          ind (D.FallsR (D.paperRule T) x s (D.value k₁ c₁) ∧
            D.FallsR (D.paperRule T) x s (D.value k₂ c₂)) ≤
        ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j ds) := by
      rw [massR, massR, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_le_sum fun s _ => ind_union_leP (D.excl_of_witP T x s hk₁j hw₁)
        (D.excl_of_witP T x s hk₂j hw₂)
    have h2 := mul_le_mul_of_nonneg_left h1 (miss_bounds (D.mark j) x).1
    linarith only [h2]
  have he := D.ev_mono 0 (fun _ => fair) D.n hpt
  change D.E 0 _ ≤ D.E 0 _ at he
  rw [D.E_sub, D.E_add,
    D.fair_draw htop hin (D.earlier_mono (D.earlier_massR _ k₁ (D.top k₁ c₁)) hk₁),
    D.fair_draw htop hin (D.earlier_mono (D.earlier_massR _ k₂ (D.top k₂ c₂)) hk₂)] at he
  rw [D.gain_double_exclPE hh complete T Δ hopp h ds]
  unfold pickedR
  exact div_comb_leP hS he

/-- Disjoint witnesses: the gain is at least the sum of the two picks. -/
theorem gain_double_disjPE (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (h : D.Doubled j) (ds : Bool)
    {k₁ k₂ : J} {c₁ c₂ : Bool} (hw₁ : D.value k₁ c₁ ∈ T.wit j ds)
    (hw₂ : D.value k₂ c₂ ∈ T.wit j ds) (hk₁ : D.ht k₁ ≤ D.ht h.i) (hk₂ : D.ht k₂ ≤ D.ht h.i)
    (hdisj : ∀ x s, ¬(D.FallsR (D.paperRule T) x s (D.value k₁ c₁) ∧
      D.FallsR (D.paperRule T) x s (D.value k₂ c₂))) :
    D.pickedR (D.paperRule T) k₁ c₁ + D.pickedR (D.paperRule T) k₂ c₂ ≤
      D.gainRb (D.paperRule T) j ds := by
  have h0 : ∀ x : Mask A, miss (D.mark j) x * ∑ s : J → Bool,
      ind (D.FallsR (D.paperRule T) x s (D.value k₁ c₁) ∧
        D.FallsR (D.paperRule T) x s (D.value k₂ c₂)) = 0 := fun x => by
    rw [sum_eq_zero fun s _ => ind_zeroP (hdisj x s), mul_zero]
  have := D.gain_double_twoPE hh complete T Δ hopp h ds hw₁ hw₂ hk₁ hk₂
  simp only [h0, D.E_const, mul_zero, zero_div, sub_zero] at this
  exact this

/-- (sig:union) for two witnesses at distinct owners `k₂` below `k₁`. -/
theorem gain_double_unionPE (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (h : D.Doubled j) (ds : Bool)
    {k₁ k₂ : J} {c₁ c₂ : Bool} (hw₁ : D.value k₁ c₁ ∈ T.wit j ds)
    (hw₂ : D.value k₂ c₂ ∈ T.wit j ds) (hk₁ : D.ht k₁ ≤ D.ht h.i) (hlt : D.ht k₂ < D.ht k₁) :
    D.pickedR (D.paperRule T) k₁ c₁ + D.pickedR (D.paperRule T) k₂ c₂ / 2 +
      D.E 0 (fun x => (1 - miss (D.mark k₁) x) * D.massR (D.paperRule T) x (D.value k₂ c₂)) /
        (2 * samples J) ≤ D.gainRb (D.paperRule T) j ds := by
  have hS := samples_pos (J := J)
  have htop : D.Top (D.ht h.i) (D.mark j) := D.repr_top h.d h.b h.lt h.left
  have hin : D.ht h.i < D.n := lt_trans h.top (D.bound j)
  have hg := D.gain_double_twoPE hh complete T Δ hopp h ds hw₁ hw₂ hk₁ (le_of_lt (lt_of_lt_of_le hlt hk₁))
  have hpt : ∀ x : Mask A, miss (D.mark j) x * ∑ s : J → Bool,
      ind (D.FallsR (D.paperRule T) x s (D.value k₁ c₁) ∧
        D.FallsR (D.paperRule T) x s (D.value k₂ c₂)) ≤
      miss (D.mark j) x * (miss (D.mark k₁) x * D.massR (D.paperRule T) x (D.value k₂ c₂)) / 2 := by
    intro x
    have h1 := D.inter_pairR (D.paperRule T) x c₁ c₂ hlt
    have h2 := mul_le_mul_of_nonneg_left h1 (miss_bounds (D.mark j) x).1
    linarith only [h2]
  have he := D.ev_mono 0 (fun _ => fair) D.n hpt
  change D.E 0 _ ≤ D.E 0 _ at he
  have hE : D.Earlier (D.ht h.i) (fun x => miss (D.mark k₁) x *
      D.massR (D.paperRule T) x (D.value k₂ c₂)) := by
    intro l hl x
    have e1 := D.earlier_miss (D.mark_lower k₁) l (le_trans hk₁ hl) x
    have e2 := D.earlier_mono (D.earlier_massR (D.paperRule T) k₂ (D.top k₂ c₂))
      (le_of_lt (lt_of_lt_of_le hlt hk₁)) l hl x
    simp only [e1, e2]
  rw [show (fun x => miss (D.mark j) x * (miss (D.mark k₁) x *
      D.massR (D.paperRule T) x (D.value k₂ c₂)) / 2) = fun x => (1/2) * (miss (D.mark j) x *
      (miss (D.mark k₁) x * D.massR (D.paperRule T) x (D.value k₂ c₂))) by funext x; ring,
    D.E_mul, D.fair_draw htop hin hE] at he
  have hsplit : D.E 0 (fun x => (1 - miss (D.mark k₁) x) *
      D.massR (D.paperRule T) x (D.value k₂ c₂)) =
      D.E 0 (fun x => D.massR (D.paperRule T) x (D.value k₂ c₂)) -
        D.E 0 (fun x => miss (D.mark k₁) x * D.massR (D.paperRule T) x (D.value k₂ c₂)) := by
    rw [← D.E_sub]
    congr 1
    funext x
    ring
  rw [hsplit]
  unfold pickedR at hg ⊢
  have key : 2 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind (D.FallsR (D.paperRule T) x s (D.value k₁ c₁) ∧
        D.FallsR (D.paperRule T) x s (D.value k₂ c₂))) / samples J ≤
      D.E 0 (fun x => miss (D.mark k₁) x * D.massR (D.paperRule T) x (D.value k₂ c₂)) /
        (2 * samples J) := by
    rw [div_le_div_iff₀ hS (by positivity)]
    nlinarith only [he, hS]
  have e3 : D.E 0 (fun x => D.massR (D.paperRule T) x (D.value k₂ c₂)) / samples J / 2 +
      (D.E 0 (fun x => D.massR (D.paperRule T) x (D.value k₂ c₂)) -
        D.E 0 (fun x => miss (D.mark k₁) x * D.massR (D.paperRule T) x (D.value k₂ c₂))) /
          (2 * samples J) =
      D.E 0 (fun x => D.massR (D.paperRule T) x (D.value k₂ c₂)) / samples J -
        D.E 0 (fun x => miss (D.mark k₁) x * D.massR (D.paperRule T) x (D.value k₂ c₂)) /
          (2 * samples J) := by
    field_simp
    ring
  linarith only [hg, key, e3]

/-- (sig:union) with a third witness `o` of the designation `ds` whose membership is disjoint
from both others (the optional witness, Draft 8458–8461). -/
theorem gain_double_threePE (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (h : D.Doubled j) (ds : Bool)
    {k₁ k₂ k₃ : J} {c₁ c₂ c₃ : Bool} (hw₁ : D.value k₁ c₁ ∈ T.wit j ds)
    (hw₂ : D.value k₂ c₂ ∈ T.wit j ds) (hw₃ : D.value k₃ c₃ ∈ T.wit j ds)
    (hk₁ : D.ht k₁ ≤ D.ht h.i) (hlt : D.ht k₂ < D.ht k₁) (hk₃ : D.ht k₃ ≤ D.ht h.i)
    (hd₁ : ∀ x s, ¬(D.FallsR (D.paperRule T) x s (D.value k₃ c₃) ∧
      D.FallsR (D.paperRule T) x s (D.value k₁ c₁)))
    (hd₂ : ∀ x s, ¬(D.FallsR (D.paperRule T) x s (D.value k₃ c₃) ∧
      D.FallsR (D.paperRule T) x s (D.value k₂ c₂))) :
    D.pickedR (D.paperRule T) k₁ c₁ + D.pickedR (D.paperRule T) k₂ c₂ / 2 +
      D.E 0 (fun x => (1 - miss (D.mark k₁) x) * D.massR (D.paperRule T) x (D.value k₂ c₂)) /
        (2 * samples J) + D.pickedR (D.paperRule T) k₃ c₃ ≤ D.gainRb (D.paperRule T) j ds := by
  have hS := samples_pos (J := J)
  have htop : D.Top (D.ht h.i) (D.mark j) := D.repr_top h.d h.b h.lt h.left
  have hin : D.ht h.i < D.n := lt_trans h.top (D.bound j)
  have hk₂ : D.ht k₂ ≤ D.ht h.i := le_of_lt (lt_of_lt_of_le hlt hk₁)
  have hk₁j : D.ht k₁ < D.ht j := lt_of_le_of_lt hk₁ h.top
  have hk₂j : D.ht k₂ < D.ht j := lt_of_le_of_lt hk₂ h.top
  have hk₃j : D.ht k₃ < D.ht j := lt_of_le_of_lt hk₃ h.top
  have hpt : ∀ x : Mask A, miss (D.mark j) x * D.massR (D.paperRule T) x (D.value k₁ c₁) +
      miss (D.mark j) x * D.massR (D.paperRule T) x (D.value k₂ c₂) +
      miss (D.mark j) x * D.massR (D.paperRule T) x (D.value k₃ c₃) -
      miss (D.mark j) x * (miss (D.mark k₁) x * D.massR (D.paperRule T) x (D.value k₂ c₂)) / 2 ≤
      miss (D.mark j) x * ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j ds) := by
    intro x
    have h1 : D.massR (D.paperRule T) x (D.value k₁ c₁) +
        D.massR (D.paperRule T) x (D.value k₂ c₂) - ∑ s : J → Bool,
          ind (D.FallsR (D.paperRule T) x s (D.value k₁ c₁) ∧
            D.FallsR (D.paperRule T) x s (D.value k₂ c₂)) +
        D.massR (D.paperRule T) x (D.value k₃ c₃) ≤
        ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j ds) := by
      rw [massR, massR, massR, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_le_sum fun s _ => ind_union3_leP (D.excl_of_witP T x s hk₁j hw₁)
        (D.excl_of_witP T x s hk₂j hw₂) (D.excl_of_witP T x s hk₃j hw₃) (hd₁ x s) (hd₂ x s)
    have h2 := D.inter_pairR (D.paperRule T) x c₁ c₂ hlt
    have h3 : D.massR (D.paperRule T) x (D.value k₁ c₁) +
        D.massR (D.paperRule T) x (D.value k₂ c₂) + D.massR (D.paperRule T) x (D.value k₃ c₃) -
        miss (D.mark k₁) x * D.massR (D.paperRule T) x (D.value k₂ c₂) / 2 ≤
        ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j ds) := by
      linarith only [h1, h2]
    have h4 := mul_le_mul_of_nonneg_left h3 (miss_bounds (D.mark j) x).1
    linarith only [h4]
  have he := D.ev_mono 0 (fun _ => fair) D.n hpt
  change D.E 0 _ ≤ D.E 0 _ at he
  have hE : D.Earlier (D.ht h.i) (fun x => miss (D.mark k₁) x *
      D.massR (D.paperRule T) x (D.value k₂ c₂)) := by
    intro l hl x
    have e1 := D.earlier_miss (D.mark_lower k₁) l (le_trans hk₁ hl) x
    have e2 := D.earlier_mono (D.earlier_massR (D.paperRule T) k₂ (D.top k₂ c₂)) hk₂ l hl x
    simp only [e1, e2]
  rw [D.E_sub, D.E_add, D.E_add,
    D.fair_draw htop hin (D.earlier_mono (D.earlier_massR _ k₁ (D.top k₁ c₁)) hk₁),
    D.fair_draw htop hin (D.earlier_mono (D.earlier_massR _ k₂ (D.top k₂ c₂)) hk₂),
    D.fair_draw htop hin (D.earlier_mono (D.earlier_massR _ k₃ (D.top k₃ c₃)) hk₃),
    show (fun x => miss (D.mark j) x * (miss (D.mark k₁) x *
      D.massR (D.paperRule T) x (D.value k₂ c₂)) / 2) = fun x => (1/2) * (miss (D.mark j) x *
      (miss (D.mark k₁) x * D.massR (D.paperRule T) x (D.value k₂ c₂))) by funext x; ring,
    D.E_mul, D.fair_draw htop hin hE] at he
  have hsplit : D.E 0 (fun x => (1 - miss (D.mark k₁) x) *
      D.massR (D.paperRule T) x (D.value k₂ c₂)) =
      D.E 0 (fun x => D.massR (D.paperRule T) x (D.value k₂ c₂)) -
        D.E 0 (fun x => miss (D.mark k₁) x * D.massR (D.paperRule T) x (D.value k₂ c₂)) := by
    rw [← D.E_sub]
    congr 1
    funext x
    ring
  rw [hsplit, D.gain_double_exclPE hh complete T Δ hopp h ds]
  unfold pickedR
  have hfin : (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₁ c₁)) / samples J +
      (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₂ c₂)) / samples J +
      (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₃ c₃)) / samples J -
      2 * ((D.E 0 fun x => miss (D.mark k₁) x * D.massR (D.paperRule T) x (D.value k₂ c₂)) / 4)
        / samples J ≤
      2 * (D.E 0 fun x => miss (D.mark j) x *
        ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j ds)) / samples J := by
    have h5 : (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₁ c₁)) +
        (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₂ c₂)) +
        (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₃ c₃)) -
        2 * ((D.E 0 fun x => miss (D.mark k₁) x *
          D.massR (D.paperRule T) x (D.value k₂ c₂)) / 4) ≤
        2 * (D.E 0 fun x => miss (D.mark j) x *
          ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j ds)) := by
      linarith only [he]
    calc _ = ((D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₁ c₁)) +
        (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₂ c₂)) +
        (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₃ c₃)) -
        2 * ((D.E 0 fun x => miss (D.mark k₁) x *
          D.massR (D.paperRule T) x (D.value k₂ c₂)) / 4)) / samples J := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h5 hS.le
  exact union3_algP hS hfin (le_of_eq (by ring))

/-- sig:gain, first inequality, case `k ≤ m` (Draft 8489–8497): with the witness exclusions
`{u}, {A}` of `R_j`, `pickedR p + pickedR a / 4 ≤ gainR j`. -/
theorem gain_single_lowPE (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (q : D.SinglePair j) (ds : Bool)
    (hu : ({D.value q.k q.c} : Finset A) ∈ T.excl j)
    (hA : ({D.value q.i q.b} : Finset A) ∈ T.excl j)
    {m : ℕ} (hm : D.Top m (D.mark q.k)) (hl : D.ht q.i ≤ m) :
    D.pickedR (D.paperRule T) q.k q.c + D.pickedR (D.paperRule T) q.i q.b / 4 ≤
      D.gainRb (D.paperRule T) j ds := by
  have h1 := D.witness_gainRE hh complete T ds q.earlier (q.pair.trans (add_comm _ _)) hu hA
  have h2 := D.collapse_lowP T Δ hopp q hm hl
  linarith only [h1, h2]

/-- **Open statement (Lemma sig:gain, first inequality, case `k > m`, Draft 8527–8610) under the
paper's rule:** the lower witness index exceeds the top of the higher owner's mark. -/
def HighGainOpenPE {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (ds : Bool) :
    Prop :=
  ∀ j (q : D.SinglePair j), D.height (D.mark q.k) < D.ht q.i →
    (33/256 : ℝ) ≤ ∑ ω, w ω * D.gainRb (D.paperRule (Tf ω)) j ds

/-- The witnesses of the designation `ds` at a double used for its gain (Draft 8454–8461). -/
def DoubleGainCfgPE {j : J} (h : D.Doubled j) (ds : Bool) {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (Tf : Ω → PaperTests J A) : Prop :=
  ∃ (k₁ k₂ : J) (c₁ c₂ : Bool), D.ht k₁ ≤ D.ht h.i ∧ D.ht k₂ ≤ D.ht h.i ∧
    (∀ ω, D.value k₁ c₁ ∈ (Tf ω).wit j ds ∧ D.value k₂ c₂ ∈ (Tf ω).wit j ds) ∧
    ((∀ ω x s, ¬(D.FallsR (D.paperRule (Tf ω)) x s (D.value k₁ c₁) ∧
        D.FallsR (D.paperRule (Tf ω)) x s (D.value k₂ c₂))) ∨
     (D.ht k₂ < D.ht k₁ ∧ ∃ (k₃ : J) (c₃ : Bool), D.ht k₃ ≤ D.ht h.i ∧
        (∀ ω x s, ¬(D.FallsR (D.paperRule (Tf ω)) x s (D.value k₃ c₃) ∧
          D.FallsR (D.paperRule (Tf ω)) x s (D.value k₁ c₁))) ∧
        (∀ ω x s, ¬(D.FallsR (D.paperRule (Tf ω)) x s (D.value k₃ c₃) ∧
          D.FallsR (D.paperRule (Tf ω)) x s (D.value k₂ c₂))) ∧
        3/64 ≤ ∑ ω, w ω * (D.E 0 (fun x => (1 - miss (D.mark k₁) x) *
          D.massR (D.paperRule (Tf ω)) x (D.value k₂ c₂)) / samples J) ∧
        (5/16) * (15/128) ≤ ∑ ω, w ω * (ind (D.value k₃ c₃ ∈ (Tf ω).wit j ds) *
          D.pickedR (D.paperRule (Tf ω)) k₃ c₃)))

/-- **The type-3 gain (Draft 8455–8461):** `60/256 ≤ gain` at every double whose designation
`ds` has the witnesses of `DoubleGainCfgPE`. -/
theorem gain_double_mixPE (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (acc : D.AcceptAllP w Tf) {j : J} (h : D.Doubled j) (ds : Bool) (cfg : D.DoubleGainCfgPE h ds w Tf) :
    (60/256 : ℝ) ≤ ∑ ω, w ω * D.gainRb (D.paperRule (Tf ω)) j ds := by
  obtain ⟨k₁,k₂,c₁,c₂,hk₁,hk₂,hW,hcase⟩ := cfg
  rcases hcase with hdisj|⟨hlt,k₃,c₃,hk₃,hd₁,hd₂,hhom,hopt⟩
  · have key : ∀ ω, w ω * D.pickedR (D.paperRule (Tf ω)) k₁ c₁ +
        w ω * D.pickedR (D.paperRule (Tf ω)) k₂ c₂ ≤ w ω * D.gainRb (D.paperRule (Tf ω)) j ds := by
      intro ω
      have := mul_le_mul_of_nonneg_left (D.gain_double_disjPE hh complete (Tf ω) (Δ ω) (hopp ω) h ds
        (hW ω).1 (hW ω).2 hk₁ hk₂ (hdisj ω)) (hw ω)
      linarith only [this]
    have hs := Finset.sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => key ω
    rw [Finset.sum_add_distrib] at hs
    linarith only [hs, acc k₁ c₁, acc k₂ c₂]
  · have key : ∀ ω, w ω * D.pickedR (D.paperRule (Tf ω)) k₁ c₁ +
        (w ω * D.pickedR (D.paperRule (Tf ω)) k₂ c₂) / 2 +
        (w ω * (D.E 0 (fun x => (1 - miss (D.mark k₁) x) *
          D.massR (D.paperRule (Tf ω)) x (D.value k₂ c₂)) / samples J)) / 2 +
        w ω * (ind (D.value k₃ c₃ ∈ (Tf ω).wit j ds) * D.pickedR (D.paperRule (Tf ω)) k₃ c₃) ≤
        w ω * D.gainRb (D.paperRule (Tf ω)) j ds := by
      intro ω
      have hS := samples_pos (J := J)
      have hper : D.pickedR (D.paperRule (Tf ω)) k₁ c₁ +
          D.pickedR (D.paperRule (Tf ω)) k₂ c₂ / 2 +
          D.E 0 (fun x => (1 - miss (D.mark k₁) x) *
            D.massR (D.paperRule (Tf ω)) x (D.value k₂ c₂)) / (2 * samples J) +
          ind (D.value k₃ c₃ ∈ (Tf ω).wit j ds) * D.pickedR (D.paperRule (Tf ω)) k₃ c₃ ≤
          D.gainRb (D.paperRule (Tf ω)) j ds := by
        by_cases ho : D.value k₃ c₃ ∈ (Tf ω).wit j ds
        · rw [ind_oneP ho, one_mul]
          exact D.gain_double_threePE hh complete (Tf ω) (Δ ω) (hopp ω) h ds (hW ω).1 (hW ω).2 ho
            hk₁ hlt hk₃ (hd₁ ω) (hd₂ ω)
        · rw [ind_zeroP ho, zero_mul, add_zero]
          exact D.gain_double_unionPE hh complete (Tf ω) (Δ ω) (hopp ω) h ds (hW ω).1 (hW ω).2 hk₁ hlt
      have := mul_le_mul_of_nonneg_left hper (hw ω)
      calc _ = w ω * (D.pickedR (D.paperRule (Tf ω)) k₁ c₁ +
          D.pickedR (D.paperRule (Tf ω)) k₂ c₂ / 2 +
          D.E 0 (fun x => (1 - miss (D.mark k₁) x) *
            D.massR (D.paperRule (Tf ω)) x (D.value k₂ c₂)) / (2 * samples J) +
          ind (D.value k₃ c₃ ∈ (Tf ω).wit j ds) * D.pickedR (D.paperRule (Tf ω)) k₃ c₃) := by
            field_simp
        _ ≤ _ := this
    have hs := Finset.sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => key ω
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Finset.sum_div] at hs
    linarith only [hs, acc k₁ c₁, acc k₂ c₂, hhom, hopt]

/-- **The type 1–2 gain (Draft 8478–8497):** `33/256 ≤ gain` at every single mark, from
`gain_single_lowP` when `k ≤ m` and `HighGainOpenP` when `k > m`. -/
theorem gain_single_mixPE (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (acc : D.AcceptAllP w Tf) (ds : Bool) (hi : D.HighGainOpenPE w Tf ds) {j : J} (q : D.SinglePair j)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j) :
    (33/256 : ℝ) ≤ ∑ ω, w ω * D.gainRb (D.paperRule (Tf ω)) j ds := by
  by_cases hl : D.ht q.i ≤ D.height (D.mark q.k)
  · have hm : D.Top (D.height (D.mark q.k)) (D.mark q.k) := D.height_top reg (hh.nz q.k)
    have key : ∀ ω, w ω * D.pickedR (D.paperRule (Tf ω)) q.k q.c +
        (w ω * D.pickedR (D.paperRule (Tf ω)) q.i q.b) / 4 ≤
        w ω * D.gainRb (D.paperRule (Tf ω)) j ds := by
      intro ω
      have := mul_le_mul_of_nonneg_left (D.gain_single_lowPE hh reg.complete (Tf ω) (Δ ω)
        (hopp ω) q ds (hu ω) (hA ω) hm hl) (hw ω)
      linarith only [this]
    have hs := Finset.sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => key ω
    rw [Finset.sum_add_distrib, ← Finset.sum_div] at hs
    linarith only [hs, acc q.k q.c, acc q.i q.b]
  · exact hi j q (lt_of_not_ge hl)

/-- **The `gain` field of `DrawData` for the paper's rule** (layouts 200 and 3xx). -/
theorem drawGainPE (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (acc : D.AcceptAllP w Tf) (ds : Bool) (hi : D.HighGainOpenPE w Tf ds)
    (hu : ∀ j (q : D.SinglePair j) ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ j (q : D.SinglePair j) ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hcfg : ∀ j (h : D.Doubled j), D.DoubleGainCfgPE h ds w Tf) (Z : D.Family) :
    ∀ j (p : D.Profile j), Z j = p → 200 ≤ number p.code →
      (p.rates.g : ℝ) ≤ ∑ ω, w ω * D.gainRb (D.paperRule (Tf ω)) j ds := by
  intro j p _ h200
  cases p with
  | empty no => simp [Profile.code, number] at h200
  | single q =>
    rw [D.rates_g_single q]
    exact D.gain_single_mixPE hh reg w Tf hw Δ hopp acc ds hi q (hu j q) (hA j q)
  | double h =>
    rw [D.rates_g_double h]
    exact D.gain_double_mixPE hh reg.complete w Tf hw Δ hopp acc h ds (hcfg j h)

end System
end Reservations.Selection
