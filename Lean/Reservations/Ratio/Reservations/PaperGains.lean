import Reservations.PaperDispatch

/-!
# sig:gain under the paper's rule: the double gain, (sig:union), and the case `k ≤ m`

Lean's gain is `gainR j = 1 - 2 collapseR j - 4 pickedR j true`. By the acceptance identity
(`picked_exclR`) it is the exclusion probability of the designation `true` given `I_j = 1`, minus
twice the collapse of the mark.

**Doubles (type 3, Draft 8446–8461).** A double mark never collapses, so
`gainR j = 2 E[I_j Σ_s 1{Excl}] / S` (`gain_double_exclP`). A witness of the designation `true`
in `L` excludes (`excl_of_witP`), and the mark bit `I_j` is fresh for the witnesses. Hence for
two witnesses `w₁, w₂` (`gain_double_twoP`)
`gainR j ≥ E F(w₁) + E F(w₂) - 2 E[I_j Σ_s 1{F(w₁) F(w₂)}] / S`,
so disjoint memberships give `gainR j ≥ E F(w₁) + E F(w₂)` (`gain_double_disjP`), and in general
the intersection costs `E[I_{i₁} F(w₂)]/2` by pairing the designation at the higher owner `i₁`
(`inter_pairR`), which is (sig:union) (`gain_double_unionP`):
`gainR j ≥ E F(w₁) + E F(w₂)/2 + E[(1 - I_{i₁}) F(w₂)]/2`.
Disjoint pairs (Draft 8454–8460): a representation of `h_j` (`disj_repP`, (sig:product) and
`double_survivesM`), partners (`disj_partnersP`), `A, B` when `h_m` is double (`disj_markP`), and a
slot at `k` against a lower slot `w` that `R_k` tests (`disj_exclP`, e.g. `u` against `A, B` when
`h_m = A + B` is single).

**Singles with `k ≤ m` (Draft 8489–8497).** `collapse_lowP`: `4 collapseR j ≤ pickedR a` when the
lower witness index is at most `m = top(h_i)` (fresh bit `m`), so with the witness exclusions of
`R_j`, `gain_single_lowP`: `pickedR p + pickedR a / 4 ≤ gainR j`, i.e. `≥ 75/512` from
`AcceptBound`.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

theorem ind_union_leP {P Q R : Prop} (hP : P → R) (hQ : Q → R) :
    ind P + ind Q - ind (P ∧ Q) ≤ ind R := by
  by_cases p : P <;> by_cases q : Q
  · rw [ind_oneP p, ind_oneP q, ind_oneP ⟨p, q⟩, ind_oneP (hP p)]; norm_num
  · rw [ind_oneP p, ind_zeroP q, ind_zeroP (fun h => q h.2), ind_oneP (hP p)]; norm_num
  · rw [ind_zeroP p, ind_oneP q, ind_zeroP (fun h => p h.1), ind_oneP (hQ q)]; norm_num
  · rw [ind_zeroP p, ind_zeroP q, ind_zeroP (fun h => p h.1)]; linarith [ind_nonneg R]

/-- A witness of designation `b` that has collapsed before `j` excludes `j`. -/
theorem excl_of_witP (T : PaperTests J A) (x : Mask A) (s : J → Bool) {j k : J} {b c : Bool}
    (hkj : D.ht k < D.ht j) (hw : D.value k c ∈ T.wit j b)
    (hF : D.FallsR (D.paperRule T) x s (D.value k c)) : D.ExclAt (D.paperRule T) x s j b := by
  right
  intro hrule
  have hb : D.Below (D.ht j) (D.value k c) := fun t ht => (D.top k c).1 t (by omega)
  have hL := (D.stableR _ x s hb (D.bound j).le).mp hF
  exact hrule.2.1 _ hw hL

/-- Disjoint witnesses: the two slots of a representation of a double mark. -/
theorem disj_repP (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    (x : Mask A) (s : J → Bool) {j : J} (h : D.Doubled j) :
    ¬(D.FallsR (D.paperRule T) x s (D.value h.i h.d) ∧
      D.FallsR (D.paperRule T) x s (D.value h.k h.b)) := by
  rintro ⟨h1,h2⟩
  have hr : D.value h.i h.d + D.value h.k h.b ∈ Δ.H := h.left ▸ Δ.marks j
  exact D.double_survivesM x s Δ T hopp h.d h.b h.c h.lt h.lt' hr (h.left.symm.trans h.right)
    ((D.LR (D.paperRule T) x s D.n).add_mem h1 h2)

/-- The mirror representation `u' + B`. -/
theorem disj_rep'P (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    (x : Mask A) (s : J → Bool) {j : J} (h : D.Doubled j) :
    ¬(D.FallsR (D.paperRule T) x s (D.value h.i (!h.d)) ∧
      D.FallsR (D.paperRule T) x s (D.value h.l h.c)) := by
  rintro ⟨h1,h2⟩
  have hr : D.value h.i (!h.d) + D.value h.l h.c ∈ Δ.H := h.right ▸ Δ.marks j
  have e : D.value h.i (!h.d) + D.value h.l h.c = D.value h.i (!!h.d) + D.value h.k h.b := by
    rw [Bool.not_not]; exact h.right.symm.trans h.left
  exact D.double_survivesM x s Δ T hopp (!h.d) h.c h.b h.lt' h.lt hr e
    ((D.LR (D.paperRule T) x s D.n).add_mem h1 h2)

/-- Partners never both collapse. -/
theorem disj_partnersP (x : Mask A) (s : J → Bool) (k : J) (c : Bool) :
    ¬(D.FallsR ok x s (D.value k c) ∧ D.FallsR ok x s (D.value k (!c))) := by
  rintro ⟨h1,h2⟩
  rw [D.slotR_iff] at h1 h2
  rw [h1.2] at h2
  cases c <;> simp at h2

/-- `A, B` never both collapse when `h_m = A + B` is doubly represented. -/
theorem disj_markP (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    (x : Mask A) (s : J → Bool) {m qa qb : J} {ba bb : Bool}
    (hm : D.mark m = D.value qa ba + D.value qb bb) (hd : D.Double m) :
    ¬(D.FallsR (D.paperRule T) x s (D.value qa ba) ∧
      D.FallsR (D.paperRule T) x s (D.value qb bb)) := by
  rintro ⟨h1,h2⟩
  obtain ⟨i,k,l,b,d,e,hk,hl,e1,e2⟩ := hd
  have hr : D.value i b + D.value k d ∈ Δ.H := e1 ▸ Δ.marks m
  have hF : D.FallsR (D.paperRule T) x s (D.value i b + D.value k d) := by
    rw [← e1, hm]
    exact (D.LR (D.paperRule T) x s D.n).add_mem h1 h2
  exact D.double_survivesM x s Δ T hopp b d e hk hl hr (e1.symm.trans e2) hF

/-- A slot at `k` and a lower slot `w` tested by `R_k` (`{w} ∈ T.excl k`) never both collapse. -/
theorem disj_exclP (T : PaperTests J A) (x : Mask A) (s : J → Bool) {k l : J} {c e : Bool}
    (hlk : D.ht l < D.ht k) (hw : ({D.value l e} : Finset A) ∈ T.excl k) :
    ¬(D.FallsR (D.paperRule T) x s (D.value k c) ∧
      D.FallsR (D.paperRule T) x s (D.value l e)) := by
  rintro ⟨h1,h2⟩
  have hb : D.Below (D.ht k) (D.value l e) := fun t ht => (D.top l e).1 t (by omega)
  have hL := (D.stableR _ x s hb (D.bound k).le).mp h2
  rw [D.slotR_iff] at h1
  exact h1.1.2.2.1 _ hw (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hL)

theorem div_comb_leP {a b c d S : ℝ} (hS : 0 < S) (h : a/2 + b/2 - c ≤ d) :
    a/S + b/S - 2*c/S ≤ 2*d/S := by
  have h1 : a + b - 2*c ≤ 2*d := by linarith only [h]
  calc a/S + b/S - 2*c/S = (a + b - 2*c)/S := by ring
    _ ≤ 2*d/S := div_le_div_of_nonneg_right h1 hS.le

variable [Fintype J]

/-- (sig:union), the intersection: both slots collapse only if the higher one is selected after
the lower one collapsed; pairing the designation at the higher owner halves the count. -/
theorem inter_pairR (x : Mask A) {k₁ k₂ : J} (c₁ c₂ : Bool) (hlt : D.ht k₂ < D.ht k₁) :
    2 * ∑ s : J → Bool, ind (D.FallsR ok x s (D.value k₁ c₁) ∧ D.FallsR ok x s (D.value k₂ c₂)) ≤
      miss (D.mark k₁) x * D.massR ok x (D.value k₂ c₂) := by
  have hb : D.Below (D.ht k₁) (D.value k₂ c₂) := fun t ht => (D.top k₂ c₂).1 t (by omega)
  have h := (flipEquiv k₁).sum_comp (fun s =>
    ind (D.FallsR ok x s (D.value k₁ c₁) ∧ D.FallsR ok x s (D.value k₂ c₂)))
  change (∑ s, ind (D.FallsR ok x (flip k₁ s) (D.value k₁ c₁) ∧
    D.FallsR ok x (flip k₁ s) (D.value k₂ c₂))) = _ at h
  have e : 2 * ∑ s : J → Bool, ind (D.FallsR ok x s (D.value k₁ c₁) ∧
      D.FallsR ok x s (D.value k₂ c₂)) = ∑ s : J → Bool,
      (ind (D.FallsR ok x s (D.value k₁ c₁) ∧ D.FallsR ok x s (D.value k₂ c₂)) +
        ind (D.FallsR ok x (flip k₁ s) (D.value k₁ c₁) ∧
          D.FallsR ok x (flip k₁ s) (D.value k₂ c₂))) := by
    rw [sum_add_distrib, h, two_mul]
  rw [e, massR, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [D.flip_lowerR ok x s k₁ hb, ind_and, ind_and, ← add_mul]
  exact mul_le_mul_of_nonneg_right (D.pair_capR ok x s k₁ (D.top k₁ c₁)) (ind_nonneg _)

/-- The gain of a double in exclusion form. -/
theorem gain_double_exclP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (h : D.Doubled j) :
    D.gainR (D.paperRule T) j = 2 * D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j true)) / samples J := by
  rw [D.gainR_eq, D.double_collapseM Δ T hopp h.lt h.lt' h.left h.right,
    D.picked_exclR _ hh complete j true]
  have hS := samples_pos (J := J)
  field_simp
  ring

/-- Two witnesses of the designation `true` of a double: the gain is at least the two picks
minus the intersection. -/
theorem gain_double_twoP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (h : D.Doubled j)
    {k₁ k₂ : J} {c₁ c₂ : Bool} (hw₁ : D.value k₁ c₁ ∈ T.wit j true)
    (hw₂ : D.value k₂ c₂ ∈ T.wit j true) (hk₁ : D.ht k₁ ≤ D.ht h.i) (hk₂ : D.ht k₂ ≤ D.ht h.i) :
    D.pickedR (D.paperRule T) k₁ c₁ + D.pickedR (D.paperRule T) k₂ c₂ -
      2 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
        ind (D.FallsR (D.paperRule T) x s (D.value k₁ c₁) ∧
          D.FallsR (D.paperRule T) x s (D.value k₂ c₂))) / samples J ≤
      D.gainR (D.paperRule T) j := by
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
      miss (D.mark j) x * ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j true) := by
    intro x
    have h1 : D.massR (D.paperRule T) x (D.value k₁ c₁) +
        D.massR (D.paperRule T) x (D.value k₂ c₂) - ∑ s : J → Bool,
          ind (D.FallsR (D.paperRule T) x s (D.value k₁ c₁) ∧
            D.FallsR (D.paperRule T) x s (D.value k₂ c₂)) ≤
        ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j true) := by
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
  rw [D.gain_double_exclP hh complete T Δ hopp h]
  unfold pickedR
  exact div_comb_leP hS he

/-- Disjoint witnesses: the gain is at least the sum of the two picks. -/
theorem gain_double_disjP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (h : D.Doubled j)
    {k₁ k₂ : J} {c₁ c₂ : Bool} (hw₁ : D.value k₁ c₁ ∈ T.wit j true)
    (hw₂ : D.value k₂ c₂ ∈ T.wit j true) (hk₁ : D.ht k₁ ≤ D.ht h.i) (hk₂ : D.ht k₂ ≤ D.ht h.i)
    (hdisj : ∀ x s, ¬(D.FallsR (D.paperRule T) x s (D.value k₁ c₁) ∧
      D.FallsR (D.paperRule T) x s (D.value k₂ c₂))) :
    D.pickedR (D.paperRule T) k₁ c₁ + D.pickedR (D.paperRule T) k₂ c₂ ≤
      D.gainR (D.paperRule T) j := by
  have h0 : ∀ x : Mask A, miss (D.mark j) x * ∑ s : J → Bool,
      ind (D.FallsR (D.paperRule T) x s (D.value k₁ c₁) ∧
        D.FallsR (D.paperRule T) x s (D.value k₂ c₂)) = 0 := fun x => by
    rw [sum_eq_zero fun s _ => ind_zeroP (hdisj x s), mul_zero]
  have := D.gain_double_twoP hh complete T Δ hopp h hw₁ hw₂ hk₁ hk₂
  simp only [h0, D.E_const, mul_zero, zero_div, sub_zero] at this
  exact this

/-- (sig:union) for two witnesses at distinct owners `k₂` below `k₁`. -/
theorem gain_double_unionP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (h : D.Doubled j)
    {k₁ k₂ : J} {c₁ c₂ : Bool} (hw₁ : D.value k₁ c₁ ∈ T.wit j true)
    (hw₂ : D.value k₂ c₂ ∈ T.wit j true) (hk₁ : D.ht k₁ ≤ D.ht h.i) (hlt : D.ht k₂ < D.ht k₁) :
    D.pickedR (D.paperRule T) k₁ c₁ + D.pickedR (D.paperRule T) k₂ c₂ / 2 +
      D.E 0 (fun x => (1 - miss (D.mark k₁) x) * D.massR (D.paperRule T) x (D.value k₂ c₂)) /
        (2 * samples J) ≤ D.gainR (D.paperRule T) j := by
  have hS := samples_pos (J := J)
  have htop : D.Top (D.ht h.i) (D.mark j) := D.repr_top h.d h.b h.lt h.left
  have hin : D.ht h.i < D.n := lt_trans h.top (D.bound j)
  have hg := D.gain_double_twoP hh complete T Δ hopp h hw₁ hw₂ hk₁ (le_of_lt (lt_of_lt_of_le hlt hk₁))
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

theorem ind_union3_leP {P Q O R : Prop} (hP : P → R) (hQ : Q → R) (hO : O → R)
    (hOP : ¬(O ∧ P)) (hOQ : ¬(O ∧ Q)) :
    ind P + ind Q - ind (P ∧ Q) + ind O ≤ ind R := by
  by_cases o : O
  · have np : ¬P := fun p => hOP ⟨o,p⟩
    have nq : ¬Q := fun q => hOQ ⟨o,q⟩
    rw [ind_zeroP np, ind_zeroP nq, ind_zeroP (fun h => np h.1), ind_oneP o, ind_oneP (hO o)]
    norm_num
  · rw [ind_zeroP o, add_zero]
    exact ind_union_leP hP hQ

theorem union3_algP {a b c m o g S : ℝ} (hS : 0 < S) (h1 : a/S + b/S + o/S - 2*c/S ≤ g)
    (h2 : 4*c ≤ m) : a/S + b/S/2 + (b - m)/(2*S) + o/S ≤ g := by
  have e : a/S + b/S/2 + (b - m)/(2*S) + o/S = (a + b + o - m/2)/S := by field_simp; ring
  have e2 : a/S + b/S + o/S - 2*c/S = (a + b + o - 2*c)/S := by ring
  rw [e]
  rw [e2] at h1
  have h3 : (a + b + o - m/2)/S ≤ (a + b + o - 2*c)/S :=
    div_le_div_of_nonneg_right (by linarith only [h2]) hS.le
  linarith only [h1, h3]

/-- (sig:union) with a third witness `o` of the designation `true` whose membership is disjoint
from both others (the optional witness, Draft 8458–8461). -/
theorem gain_double_threeP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (h : D.Doubled j)
    {k₁ k₂ k₃ : J} {c₁ c₂ c₃ : Bool} (hw₁ : D.value k₁ c₁ ∈ T.wit j true)
    (hw₂ : D.value k₂ c₂ ∈ T.wit j true) (hw₃ : D.value k₃ c₃ ∈ T.wit j true)
    (hk₁ : D.ht k₁ ≤ D.ht h.i) (hlt : D.ht k₂ < D.ht k₁) (hk₃ : D.ht k₃ ≤ D.ht h.i)
    (hd₁ : ∀ x s, ¬(D.FallsR (D.paperRule T) x s (D.value k₃ c₃) ∧
      D.FallsR (D.paperRule T) x s (D.value k₁ c₁)))
    (hd₂ : ∀ x s, ¬(D.FallsR (D.paperRule T) x s (D.value k₃ c₃) ∧
      D.FallsR (D.paperRule T) x s (D.value k₂ c₂))) :
    D.pickedR (D.paperRule T) k₁ c₁ + D.pickedR (D.paperRule T) k₂ c₂ / 2 +
      D.E 0 (fun x => (1 - miss (D.mark k₁) x) * D.massR (D.paperRule T) x (D.value k₂ c₂)) /
        (2 * samples J) + D.pickedR (D.paperRule T) k₃ c₃ ≤ D.gainR (D.paperRule T) j := by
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
      miss (D.mark j) x * ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j true) := by
    intro x
    have h1 : D.massR (D.paperRule T) x (D.value k₁ c₁) +
        D.massR (D.paperRule T) x (D.value k₂ c₂) - ∑ s : J → Bool,
          ind (D.FallsR (D.paperRule T) x s (D.value k₁ c₁) ∧
            D.FallsR (D.paperRule T) x s (D.value k₂ c₂)) +
        D.massR (D.paperRule T) x (D.value k₃ c₃) ≤
        ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j true) := by
      rw [massR, massR, massR, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_le_sum fun s _ => ind_union3_leP (D.excl_of_witP T x s hk₁j hw₁)
        (D.excl_of_witP T x s hk₂j hw₂) (D.excl_of_witP T x s hk₃j hw₃) (hd₁ x s) (hd₂ x s)
    have h2 := D.inter_pairR (D.paperRule T) x c₁ c₂ hlt
    have h3 : D.massR (D.paperRule T) x (D.value k₁ c₁) +
        D.massR (D.paperRule T) x (D.value k₂ c₂) + D.massR (D.paperRule T) x (D.value k₃ c₃) -
        miss (D.mark k₁) x * D.massR (D.paperRule T) x (D.value k₂ c₂) / 2 ≤
        ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j true) := by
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
  rw [hsplit, D.gain_double_exclP hh complete T Δ hopp h]
  unfold pickedR
  have hfin : (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₁ c₁)) / samples J +
      (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₂ c₂)) / samples J +
      (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₃ c₃)) / samples J -
      2 * ((D.E 0 fun x => miss (D.mark k₁) x * D.massR (D.paperRule T) x (D.value k₂ c₂)) / 4)
        / samples J ≤
      2 * (D.E 0 fun x => miss (D.mark j) x *
        ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j true)) / samples J := by
    have h5 : (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₁ c₁)) +
        (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₂ c₂)) +
        (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₃ c₃)) -
        2 * ((D.E 0 fun x => miss (D.mark k₁) x *
          D.massR (D.paperRule T) x (D.value k₂ c₂)) / 4) ≤
        2 * (D.E 0 fun x => miss (D.mark j) x *
          ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j true)) := by
      linarith only [he]
    calc _ = ((D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₁ c₁)) +
        (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₂ c₂)) +
        (D.E 0 fun x => D.massR (D.paperRule T) x (D.value k₃ c₃)) -
        2 * ((D.E 0 fun x => miss (D.mark k₁) x *
          D.massR (D.paperRule T) x (D.value k₂ c₂)) / 4)) / samples J := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h5 hS.le
  exact union3_algP hS hfin (le_of_eq (by ring))

/-- Collapse of a single mark when the lower witness index is at most `m = top(h_i)`
(Draft 8489–8492): `E[S_p F(a)] = E F(a)/4` by the fresh bit `m`. -/
theorem collapse_lowP (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (q : D.SinglePair j)
    {m : ℕ} (hm : D.Top m (D.mark q.k)) (hl : D.ht q.i ≤ m) :
    4 * D.collapseR (D.paperRule T) j ≤ D.pickedR (D.paperRule T) q.i q.b := by
  have hS := samples_pos (J := J)
  have ha : D.mark j = D.value q.k q.c + D.value q.i q.b := q.pair.trans (add_comm _ _)
  have hr : D.value q.k q.c + D.value q.i q.b ∈ Δ.H := ha ▸ Δ.marks j
  have htop : D.Top (D.ht q.k) (D.mark j) := D.repr_top q.c q.b q.earlier ha
  have hkn : D.ht q.k < D.n := lt_trans q.below (D.bound j)
  have hmn : m < D.n := lt_trans (D.lower_top hm (D.mark_lower q.k)) (D.bound q.k)
  have hpt : ∀ x : Mask A, 2 * D.massR (D.paperRule T) x (D.mark j) ≤
      miss (D.mark q.k) x * D.massR (D.paperRule T) x (D.value q.i q.b) := by
    intro x
    rw [ha]
    exact D.mass_productM x Δ T hopp q.c q.b q.earlier hr
  have he := D.ev_mono 0 (fun _ => fair) D.n hpt
  change D.E 0 _ ≤ D.E 0 _ at he
  rw [D.E_mul, D.fair_draw hm hmn (D.earlier_mono (D.earlier_massR _ q.i (D.top q.i q.b)) hl)] at he
  unfold collapseR lossR pickedR
  rw [D.fair_draw htop hkn (D.earlier_massR _ q.k htop)]
  rw [show 4 * (2 * ((D.E 0 fun x => D.massR (D.paperRule T) x (D.mark j)) / 2 / samples J)) =
      4 * (D.E 0 fun x => D.massR (D.paperRule T) x (D.mark j)) / samples J by ring,
    div_le_div_iff_of_pos_right hS]
  linarith only [he]

/-- sig:gain, first inequality, case `k ≤ m` (Draft 8489–8497): with the witness exclusions
`{u}, {A}` of `R_j`, `pickedR p + pickedR a / 4 ≤ gainR j`. -/
theorem gain_single_lowP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (q : D.SinglePair j)
    (hu : ({D.value q.k q.c} : Finset A) ∈ T.excl j)
    (hA : ({D.value q.i q.b} : Finset A) ∈ T.excl j)
    {m : ℕ} (hm : D.Top m (D.mark q.k)) (hl : D.ht q.i ≤ m) :
    D.pickedR (D.paperRule T) q.k q.c + D.pickedR (D.paperRule T) q.i q.b / 4 ≤
      D.gainR (D.paperRule T) j := by
  have h1 := D.witness_gainR hh complete T q.earlier (q.pair.trans (add_comm _ _)) hu hA
  have h2 := D.collapse_lowP T Δ hopp q hm hl
  linarith only [h1, h2]

end System
end Reservations.Selection
