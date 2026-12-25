import Reservations.PaperGainMix

/-!
# Claim 3 in estimate form (interface) and the partner `u'` case of (sig:hom)

Draft 8231–8239: every collapse estimate is, at a fixed mask and averaged over the coins, a
nonnegative sum of products of homogeneous mask indicators of bits below the row's top
(`HomEstP`). Draft 8314–8319: imposing the inhomogeneous equation `[d]_x = 1` cannot increase
the mean of such a product, and the mark bit `I_j` of a higher mark is fresh for it. So
(`hom_est_condP`)

  `4 E[(1 - I_d) I_j G] ≤ E G`   for every homogeneous estimate `G` below `top(h_j)`.

`Claim3EstOpen` is claim 3 of Lemma sig:collapse (Draft 8281–8303) in this form: the collapse of
an unrepresented nonslot of marked top is bounded at each mask by `samples · G` for a homogeneous
estimate `G` of mean at most `1/16`. **Open** (PaperCollapse/PaperExposure prove the bound only in
expectation). From it (`claim3_condP`):

  `64 E[(1 - I_d) I_j F(r)] ≤ samples`,   i.e. `E(F(r) | I_j = 1, [d]_x = 1) ≤ 1/16`.

This closes the partner test `c = u'` at `t = m` with `h_m + A` unrepresented under the extra
equation (`partner_unrep_homP`, Draft 8377–8380), the case left open in `PaperHom2.lean`, and
gives (sig:hom) `E(F(p) | [d]_x = 1) ≥ 3/32` for **every** single mark with the test shapes of
Draft 8366–8389 (`accept_single_hom_allP`).
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

/-- A homogeneous estimate below `K` (Draft 8231–8239): a nonnegative combination of products of
the mask indicators `miss v` of vectors `v` below `K`. -/
structure HomEstP (K : ℕ) where
  supp : Finset (Finset A)
  coef : Finset A → ℝ
  nonneg : ∀ S ∈ supp, 0 ≤ coef S
  below : ∀ S ∈ supp, ∀ v ∈ S, D.Below K v

variable {D} in
/-- The value of a homogeneous estimate at a mask. -/
def HomEstP.val {K : ℕ} (G : D.HomEstP K) (x : Mask A) : ℝ :=
  ∑ S ∈ G.supp, G.coef S * ∏ v ∈ S, miss v x

theorem prod_miss_earlierP {S : Finset A} {m : ℕ} (hS : ∀ v ∈ S, D.Below m v) :
    D.Earlier m (fun x => ∏ v ∈ S, miss v x) := by
  intro l hl x
  exact Finset.prod_congr rfl fun v hv => D.earlier_miss (hS v hv) l hl x

/-- **Homogeneous halving with a fresh mark** (Draft 8314–8319): for a homogeneous estimate `G`
below `top(h_j)` and any `d`, `4 E[(1 - I_d) I_j G] ≤ E G`. -/
theorem hom_est_condP (complete : D.Coordinates) {K m : ℕ} (G : D.HomEstP K) {j : J}
    (hm : D.Top m (D.mark j)) (hKm : K ≤ m) {d : A} (hd : D.Below D.n d) :
    4 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * G.val x)) ≤ D.E 0 G.val := by
  have hmn : m < D.n := D.lower_top hm (D.mark_below j)
  have hterm : ∀ S ∈ G.supp, 4 * D.E 0 (fun x => (1 - miss d x) *
      (miss (D.mark j) x * ∏ v ∈ S, miss v x)) ≤ D.E 0 (fun x => ∏ v ∈ S, miss v x) := by
    intro S hS
    have hSm : ∀ v ∈ S, D.Below m v := fun v hv l hl => G.below S hS v hv l (le_trans hKm hl)
    have hjS : D.mark j ∉ S := fun hj => by
      have h0 := hSm _ hj m le_rfl
      rw [hm.2] at h0
      exact one_ne_zero h0
    have hfresh := D.fair_draw hm hmn (D.prod_miss_earlierP hSm)
    have hhalf := D.E_halving complete (insert (D.mark j) S) id
      (fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl|hv'
        · exact D.mark_below j
        · exact fun l hl => hSm v hv' l (by omega)) d hd
    simp only [Finset.prod_insert hjS, id] at hhalf
    have e : (fun x => (1 - miss d x) * (miss (D.mark j) x * ∏ v ∈ S, miss v x)) =
        fun x => miss (D.mark j) x * ∏ v ∈ S, miss v x -
          miss d x * (miss (D.mark j) x * ∏ v ∈ S, miss v x) := by
      funext x; ring
    rw [e, D.E_sub]
    linarith only [hfresh, hhalf]
  have e2 : (fun x => (1 - miss d x) * (miss (D.mark j) x * G.val x)) =
      fun x => ∑ S ∈ G.supp, G.coef S * ((1 - miss d x) *
        (miss (D.mark j) x * ∏ v ∈ S, miss v x)) := by
    funext x
    unfold HomEstP.val
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun S _ => by ring
  have e3 : D.E 0 G.val = ∑ S ∈ G.supp, G.coef S * D.E 0 (fun x => ∏ v ∈ S, miss v x) := by
    unfold HomEstP.val
    rw [D.E_sum]
    exact sum_congr rfl fun S _ => D.E_mul 0 _ _
  rw [e2, D.E_sum, e3, mul_sum]
  refine sum_le_sum fun S hS => ?_
  rw [D.E_mul]
  have := mul_le_mul_of_nonneg_left (hterm S hS) (G.nonneg S hS)
  linarith only [this]

variable [Fintype J]

/-- **Open statement: claim 3 of Lemma sig:collapse in estimate form** (Draft 8231–8239,
8281–8303). An unrepresented nonslot `r` of marked top `ht i` collapses, at each mask and averaged
over the coins, at most as often as a homogeneous estimate below `ht i` of mean at most `1/16`. -/
def Claim3EstOpen (T : PaperTests J A) : Prop :=
  ∀ (i : J) (r : A), D.Top (D.ht i) r → D.Nonslot r → ¬D.Represented r →
    ∃ G : D.HomEstP (D.ht i), (∀ x, D.massR (D.paperRule T) x r ≤ samples J * G.val x) ∧
      16 * D.E 0 G.val ≤ 1

/-- Claim 3 with the extra equation: `E(F(r) | I_j = 1, [d]_x = 1) ≤ 1/16` for an unrepresented
nonslot `r` below `top(h_j)`. -/
theorem claim3_condP (complete : D.Coordinates) (T : PaperTests J A) (h3 : D.Claim3EstOpen T)
    {j : J} {m : ℕ} (hm : D.Top m (D.mark j)) {r : A} (hr0 : r ≠ 0) (hrb : D.Below m r)
    (hs : D.Nonslot r) (hu : ¬D.Represented r) {d : A} (hd : D.Below D.n d) :
    64 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * D.massR (D.paperRule T) x r)) ≤
      samples J := by
  have hS := samples_pos (J := J)
  obtain ⟨t,ht⟩ := complete r hr0
  have htm : t < m := D.lower_top ht hrb
  cases ho : D.owner t with
  | none =>
    have h0 : ∀ x, (1 - miss d x) * (miss (D.mark j) x * D.massR (D.paperRule T) x r) = 0 :=
      fun x => by rw [D.massR_zero_of_unowned _ ht ho x, mul_zero, mul_zero]
    simp only [h0, D.E_const]
    linarith only [hS]
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp ho
    obtain ⟨G,hle,hE⟩ := h3 i r ht hs hu
    have hcond := D.hom_est_condP complete G hm htm.le hd
    have hmono : D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
        D.massR (D.paperRule T) x r)) ≤ D.E 0 (fun x => samples J *
          ((1 - miss d x) * (miss (D.mark j) x * G.val x))) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      have h1 : 0 ≤ (1 - miss d x) * miss (D.mark j) x :=
        mul_nonneg (by linarith only [(miss_bounds d x).2]) (miss_bounds _ x).1
      have h2 := mul_le_mul_of_nonneg_left (hle x) h1
      calc (1 - miss d x) * (miss (D.mark j) x * D.massR (D.paperRule T) x r)
          = (1 - miss d x) * miss (D.mark j) x * D.massR (D.paperRule T) x r := by ring
        _ ≤ (1 - miss d x) * miss (D.mark j) x * (samples J * G.val x) := h2
        _ = samples J * ((1 - miss d x) * (miss (D.mark j) x * G.val x)) := by ring
    rw [D.E_mul] at hmono
    have h1 := mul_le_mul_of_nonneg_left hcond hS.le
    have h2 := mul_le_mul_of_nonneg_left hE hS.le
    nlinarith [hmono, h1, h2]

/-- **The partner test `c = u'` at `t = m` with `h_m + A` unrepresented, with the extra equation**
(Draft 8377–8380): conditional cost at most `1/16`, from claim 3 in estimate form. -/
theorem partner_unrep_homP (complete : D.Coordinates) (hh : D.Distinct) (T : PaperTests J A)
    (h3 : D.Claim3EstOpen T) {j mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark j = D.value mo bu + D.value qo ba) (hsingle : ¬D.Double j)
    (hun : ¬D.Represented (D.mark mo + D.value qo ba)) {d : A} (hd : D.Below D.n d) :
    64 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value mo (!bu) ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))))) ≤
      samples J := by
  have hbq : D.Below (D.ht mo) (D.value qo ba) := fun l hl => (D.top qo ba).1 l (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := D.repr_top bu ba hqm hrep
  have hmj : D.ht mo < D.ht j := D.lower_top htop (D.mark_lower j)
  have hww : D.mark j + D.value mo (!bu) = D.mark mo + D.value qo ba := by
    rw [hrep, ← D.partner mo bu]
    abel
  have hrb : D.Below (D.ht mo) (D.mark mo + D.value qo ba) := D.below_add (D.mark_lower mo) hbq
  have hr0 : D.mark mo + D.value qo ba ≠ 0 := fun h0 =>
    hh.sep mo qo ba (eq_of_sum_zeroP h0).symm
  have hs := D.single_nonslot hqm hrep hsingle
  have hc := D.claim3_condP complete T h3 htop hr0 hrb hs hun hd
  have hmono : D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value mo (!bu) ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))))) ≤
      D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
        D.massR (D.paperRule T) x (D.mark mo + D.value qo ba))) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have h1 : 0 ≤ (1 - miss d x) * miss (D.mark j) x :=
      mul_nonneg (by linarith only [(miss_bounds d x).2]) (miss_bounds _ x).1
    have h2 : ∑ s : J → Bool,
        ind ((D.mark j + D.value mo (!bu) ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
        D.massR (D.paperRule T) x (D.mark mo + D.value qo ba) := by
      unfold massR
      refine sum_le_sum fun s _ => ind_imp fun hev => ?_
      have hL := hev.1.1
      rw [hww] at hL
      exact (D.stableR _ x s (fun l hl => hrb l (by omega)) (D.bound j).le).mpr hL
    have h3' := mul_le_mul_of_nonneg_left h2 h1
    calc (1 - miss d x) * (miss (D.mark j) x * _) = (1 - miss d x) * miss (D.mark j) x * _ := by
          ring
      _ ≤ _ := h3'
      _ = _ := by ring
  linarith only [hmono, hc]

/-- **(sig:hom) for every single mark** (Draft 8322–8330, 8366–8389): `E(F(p) | [d]_x = 1) ≥ 3/32`,
in the form `3 S ≤ 64 E[(1 - miss_d) massR(p)]`, for opposite tests above `m`, forcing a witness,
below `m`, or the partner `u'` (with `h_m + A` represented and adjoined to `H⁺`, or unrepresented
and claim 3 in estimate form). -/
theorem accept_single_hom_allP (hh : D.Distinct) (complete : D.Coordinates)
    (T : PaperTests J A) (h3 : D.Claim3EstOpen T) (Δ : D.DescentM)
    (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qo : J} {bu ba : Bool}
    (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hsingle : ¬D.Double j) (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    (hadj : D.value mo (!bu) ∈ T.opp j b →
      D.Represented (D.mark mo + D.value qo ba) → D.mark mo + D.value qo ba ∈ Δ.H)
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j)
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qo ba) ∨
      c = D.value mo (!bu) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e)) :
    3 * samples J ≤
      64 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
  have htop : D.Top (D.ht mo) (D.mark j) := D.repr_top bu ba hqm hrep
  have hww : D.mark j + D.value mo (!bu) = D.mark mo + D.value qo ba := by
    rw [hrep, ← D.partner mo bu]
    abel
  refine D.accept_single_homP hh complete T Δ hopp j b hqm hrep hwit hexcl hd hd0 hdj
    fun c hc => ?_
  rcases hcases c hc with ⟨t,e,hmt,htj,rfl⟩|hw|rfl|⟨t,e,htm,rfl⟩
  · exact D.high_opp_homR _ hh complete htop hmt htj e hd _
  · have hzero : ∀ x, (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) = 0 := by
      intro x
      rw [sum_eq_zero (fun s _ => ind_zeroP (D.opp_witness_zeroR _ x s hw)), mul_zero, mul_zero]
    simp only [hzero, D.E_const]
    linarith only [samples_pos (J := J)]
  · by_cases hrp : D.Represented (D.mark mo + D.value qo ba)
    · have hH := hadj hc hrp
      obtain ⟨o1,o2,c1,c2,h12,hwr⟩ := hrp
      rw [hwr] at hH
      exact D.partner_rep_homR hh complete T Δ hopp hqm hrep h12 (hww.trans hwr) hH hd
    · exact D.partner_unrep_homP complete hh T h3 hqm hrep hsingle hrp hd
  · exact D.low_opp_homR _ hh complete hqm hrep htm
      (D.single_Z_ne_zero hqm hrep hsingle htm) hd

end System
end Reservations.Selection
