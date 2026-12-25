import Reservations.PaperExposure

/-!
# sig:accept, part 1: the acceptance identity, cost lemmas, and unrepresented marks

Draft 8344–8370. For an owner `j` and a designation `b`, write `ExclAt` for the exclusion at
`j` (the mark is already in `L`, or a test of the rule fails). Then exactly

  `pickedR j b = 1/4 - E[miss_j * Σ_s 1{ExclAt}] / (2 * samples)`   (`picked_exclR`),

so acceptance `≥ 15/128` is the conditional exclusion budget `17/32` given `I_j = 1`. Every
exclusion bound is stated as `E[miss_j * f]` with `f` a coin sum of memberships:

* `fresh_costR`: a test vector of top at most `m = top(h_j)` is averaged over the fresh bit `m`.
  This is the form that gives the (sig:hom) variants with an extra equation.
* `high_oppR`: an opposite test at an index `t > m` costs `1/16` (conditionally). It needs the
  designation of the partner at `t` and the collapse of `z = h_j + h_t` (Draft 8359–8363).
* `rep_sixteenthM`: a represented row of `H⁺` collapses with mean `1/16` (sig:product).

`accept_unrepP`: an **unrepresented** mark is accepted with probability at least `9/64`
(Draft 8350, 8365–8370). The two agreements of `R_j` cost `1/16 + 1/8`, and each of the at
most two opposite tests costs `1/8`, for a total of `7/16`. The test shapes are hypotheses
matching Draft 8204–8230.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

/-- Exclusion at `j` for designation `b`: the mark is in `L` or the rule rejects. -/
def ExclAt (x : Mask A) (s : J → Bool) (j : J) (b : Bool) : Prop :=
  D.mark j ∈ D.LR ok x s (D.ht j) ∨ ¬ok j b (D.runR ok x s (D.ht j))

theorem ind_allowedAt (x : Mask A) (s : J → Bool) (j : J) (b : Bool) :
    ind (D.AllowedAt ok x s j b) = miss (D.mark j) x - miss (D.mark j) x * ind (D.ExclAt ok x s j b) := by
  unfold AllowedAt ExclAt LR
  by_cases hx : x (D.mark j) = 0 <;>
    by_cases hm : D.mark j ∈ pins D.raw (D.runR ok x s (D.ht j)) <;>
    by_cases ho : ok j b (D.runR ok x s (D.ht j)) <;> simp [ind,miss,hx,hm,ho]

variable [Fintype J]

/-- The acceptance identity. -/
theorem picked_exclR (hh : D.Distinct) (complete : D.Coordinates) (j : J) (b : Bool) :
    D.pickedR ok j b = 1/4 - D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt ok x s j b)) / (2 * samples J) := by
  have hpt : ∀ x, 2 * D.massR ok x (D.value j b) = miss (D.mark j) x * samples J -
      miss (D.mark j) x * ∑ s : J → Bool, ind (D.ExclAt ok x s j b) := by
    intro x
    rw [D.mass_pairR ok x _ j]
    rw [sum_congr rfl (fun s _ => by rw [D.slot_pairedR ok x s j b,D.ind_allowedAt ok x s j b])]
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,samples]
    ring
  have he : D.E 0 (fun x => 2 * D.massR ok x (D.value j b)) = D.E 0 (fun x =>
      miss (D.mark j) x * samples J -
        miss (D.mark j) x * ∑ s : J → Bool, ind (D.ExclAt ok x s j b)) := by
    congr 1
    exact funext hpt
  rw [D.E_mul,D.E_sub,D.E_mul',D.miss_mean,D.fair_mark hh complete j] at he
  have hS := samples_pos (J := J)
  unfold pickedR
  have key : D.E 0 (fun x => D.massR ok x (D.value j b)) = samples J / 4 -
      D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool, ind (D.ExclAt ok x s j b)) / 2 := by
    linarith only [he]
  rw [key]
  field_simp

/-- Fresh-bit cost: a test vector of top at most `m = top(h_j)`, weighted by the mark bit of
`j`, is averaged over bit `m`. -/
theorem fresh_costR (complete : D.Coordinates) {j : J} {m : ℕ} (hm : D.Top m (D.mark j))
    {w : A} (hw0 : w ≠ 0) (hw : D.Below (m + 1) w) {B : ℝ}
    (hB : ∀ o, D.Top (D.ht o) w → D.E 0 (fun x => D.massR ok x w) ≤ B) (hB0 : 0 ≤ B) :
    D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind (w ∈ D.LR ok x s (D.ht j))) ≤ B / 2 := by
  have hmj : m < D.ht j := D.lower_top hm (D.mark_lower j)
  have hmn : m < D.n := D.lower_top hm (D.mark_below j)
  obtain ⟨t,ht⟩ := complete w hw0
  have htm : t ≤ m := by have := D.lower_top ht hw; omega
  have hbw : D.Below (D.ht j) w := fun l hl => hw l (by omega)
  have hsum : ∀ x, ∑ s : J → Bool, ind (w ∈ D.LR ok x s (D.ht j)) = D.massR ok x w := by
    intro x
    unfold massR
    refine sum_congr rfl fun s _ => ?_
    unfold FallsR
    rw [D.stableR ok x s hbw (D.bound j).le]
  simp only [hsum]
  cases ho : D.owner t with
  | none =>
    simp only [D.massR_zero_of_unowned ok ht ho,mul_zero,D.E_const]
    linarith only [hB0]
  | some o =>
    obtain rfl := (D.owner_eq _ _).mp ho
    rw [D.fair_draw hm hmn (D.earlier_mono (D.earlier_massR ok o ht) htm)]
    linarith only [hB o ht]

/-- An opposite test at an index `t > m = top(h_j)` (Draft 8359–8363): it needs the
designation of the partner at `t` and the collapse of `z = h_j + h_t`, whose top mark is
independent of `h_j, h_t`. Conditional cost `1/16`. -/
theorem high_oppR (hh : D.Distinct) (complete : D.Coordinates) {j t : J} {m : ℕ}
    (hm : D.Top m (D.mark j)) (hmt : m < D.ht t) (htj : D.ht t < D.ht j) (e : Bool) :
    32 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
        D.mark j ∉ D.LR ok x s (D.ht j))) ≤ samples J := by
  have hbj : D.Below (D.ht t) (D.mark j) := fun l hl => hm.1 l (by omega)
  have hw : D.Top (D.ht t) (D.mark j + D.value t e) := by
    constructor
    · intro l hl
      rw [map_add,hbj l (by omega),(D.top t e).1 l hl,add_zero]
    · rw [map_add,hbj _ le_rfl,(D.top t e).2,zero_add]
  have hjt : j ≠ t := fun h => by rw [h] at htj; exact lt_irrefl _ htj
  have hz0 : D.mark j + D.mark t ≠ 0 :=
    fun e' => hjt (hh.inj (add_right_cancel (e'.trans (double_zero _).symm)))
  have hzb : D.Below (D.ht t) (D.mark j + D.mark t) := D.below_add hbj (D.mark_lower t)
  have hwe : D.mark j + D.value t e + D.value t e = D.mark j := by
    rw [add_assoc,double_zero,add_zero]
  have hwz : D.mark j + D.value t e + D.value t (!e) = D.mark j + D.mark t := by
    rw [add_assoc,D.partner]
  -- pointwise in the coins
  have hs : ∀ x s, ind (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ≤ miss (D.mark t) x * ind (s t = !e) *
        ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) := by
    intro x s
    by_cases h1 : D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧ D.mark j ∉ D.LR ok x s (D.ht j)
    · obtain ⟨hw1,hw2⟩ := h1
      obtain ⟨hal,hmem⟩ := (D.entryR ok x s t hw).mp (D.LR_mono ok x s (D.bound j).le hw1)
      have hst : s t = !e := by
        by_contra hne
        have h' : s t = e := by cases h : s t <;> cases e <;> simp_all
        rw [h',hwe] at hmem
        exact hw2 (D.LR_mono ok x s htj.le hmem)
      rw [hst,hwz] at hmem
      simp [ind,miss,hal.1,hst,hmem,hw1,hw2]
    · rw [show ind (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) = 0 by simp [ind,h1]]
      exact mul_nonneg (mul_nonneg (miss_bounds _ x).1 (ind_nonneg _)) (ind_nonneg _)
  -- average over the designation at `t`
  have hhalf : ∀ x, ∑ s : J → Bool, ind (s t = !e) *
      ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) =
        D.massR ok x (D.mark j + D.mark t) / 2 := by
    intro x
    have hG : ∀ s, ind (D.mark j + D.mark t ∈ D.LR ok x (flip t s) (D.ht t)) =
        ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) := fun s => by
      rw [D.LR_flip_le ok x s t le_rfl]
    have hflip := (flipEquiv t).sum_comp (fun s => ind (s t = !e) *
      ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)))
    change (∑ s, ind ((flip t s) t = !e) *
      ind (D.mark j + D.mark t ∈ D.LR ok x (flip t s) (D.ht t))) = _ at hflip
    have hft : ∀ s, (flip t s) t = !(s t) := fun s => by simp [flip]
    simp only [hG,hft] at hflip
    have hm2 : D.massR ok x (D.mark j + D.mark t) =
        ∑ s : J → Bool, ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) := by
      unfold massR
      refine sum_congr rfl fun s _ => ?_
      unfold FallsR
      rw [D.stableR ok x s hzb (D.bound t).le]
    have hone : ∀ s : J → Bool, ind (s t = !e) + ind ((!s t) = !e) = 1 := fun s => by
      cases s t <;> cases e <;> simp [ind]
    have h2 : 2 * ∑ s : J → Bool, ind (s t = !e) *
        ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) =
        ∑ s : J → Bool, ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) := by
      rw [two_mul]
      nth_rewrite 2 [← hflip]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [← add_mul,hone s,one_mul]
    rw [hm2]
    linarith only [h2]
  obtain ⟨l,hl⟩ := complete _ hz0
  have hlt : l < D.ht t := D.lower_top hl hzb
  cases ho : D.owner l with
  | none =>
    have h0 : ∀ x, D.massR ok x (D.mark j + D.mark t) = 0 := D.massR_zero_of_unowned ok hl ho
    have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
        ind (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ≤ 0 := by
      intro x
      have hsum := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hs x s
      have hrw : ∑ s : J → Bool, miss (D.mark t) x * ind (s t = !e) *
          ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) =
          miss (D.mark t) x * (D.massR ok x (D.mark j + D.mark t) / 2) := by
        rw [← hhalf x,mul_sum]
        exact sum_congr rfl fun s _ => by ring
      rw [hrw,h0 x] at hsum
      have := mul_le_mul_of_nonneg_left hsum (miss_bounds (D.mark j) x).1
      linarith only [this]
    have hE : D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
        ind (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j))) ≤ D.E 0 (fun _ => (0 : ℝ)) :=
      D.ev_mono 0 (fun _ => fair) D.n hzero
    rw [D.E_const] at hE
    linarith only [hE,samples_pos (J := J)]
  | some ll =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hjl : j ≠ ll := fun h => by rw [h] at htj; omega
    have htl : t ≠ ll := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hx : D.mark ll ≠ D.mark j + D.mark t := by
      intro h
      have h1 := hl.2
      rw [← h,D.mark_lower ll _ le_rfl] at h1
      exact zero_ne_one h1
    have he : D.E 0 (fun x => 4 * (miss (D.mark j) x * ∑ s : J → Bool,
        ind (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)))) ≤
        D.E 0 (fun x => miss (D.mark j) x * miss (D.mark t) x * miss (D.mark ll) x *
          samples J) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      have hsum := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hs x s
      have hrw : ∑ s : J → Bool, miss (D.mark t) x * ind (s t = !e) *
          ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) =
          miss (D.mark t) x * (D.massR ok x (D.mark j + D.mark t) / 2) := by
        rw [← hhalf x,mul_sum]
        exact sum_congr rfl fun s _ => by ring
      rw [hrw] at hsum
      have hc := D.mass_capR ok x ll hl
      have mj := (miss_bounds (D.mark j) x).1
      have mt := (miss_bounds (D.mark t) x).1
      have h3 := mul_le_mul_of_nonneg_left hsum mj
      have h4 := mul_le_mul_of_nonneg_left hc (mul_nonneg mj mt)
      nlinarith
    rw [D.E_mul,D.E_mul',D.fair_three hh complete hjt hjl htl hx] at he
    linarith only [he]

/-- A represented row of `H⁺` collapses with mean at most `1/16` (sig:product). -/
theorem rep_sixteenthM (hh : D.Distinct) (complete : D.Coordinates) (Δ : D.DescentM)
    (T : PaperTests J A) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {i k : J} {b c : Bool}
    (hlt : D.ht k < D.ht i) (hr : D.value i b + D.value k c ∈ Δ.H) :
    16 * D.E 0 (fun x => D.massR (D.paperRule T) x (D.value i b + D.value k c)) ≤ samples J := by
  have he : D.E 0 (fun x => 4 * D.massR (D.paperRule T) x (D.value i b + D.value k c)) ≤
      D.E 0 (fun x => miss (D.mark i) x * miss (D.mark k) x * samples J) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have h1 := D.mass_productM x Δ T hopp b c hlt hr
    have h2 := mul_le_mul_of_nonneg_left (D.mass_capR (D.paperRule T) x k (D.top k c))
      (miss_bounds (D.mark i) x).1
    linarith only [h1,h2]
  rw [D.E_mul,D.E_mul',D.fair_two hh complete (fun e => hlt.ne (congrArg D.ht e.symm))] at he
  linarith only [he]

/-- sig:accept for an **unrepresented** mark (Draft 8350, 8365–8370): the slot is selected
with probability at least `9/64 ≥ 15/128`. Hypotheses on the tests of `j` follow Draft
8204–8230: there are no witnesses, every exclusion set of `R_j` contains an agreement
`h_j + v_m(e)` at the marked top `m`, and the opposite tests are lower slots. `hdel`: one
agreement translate at `m` is the row that the descending pass adjoins to `H⁺` when it is
represented (Draft 8096–8098). -/
theorem accept_unrepP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (hR : ∀ i mm : J, D.Top (D.ht mm) (D.mark i) →
      ({D.mark mm, D.mark i + D.value mm true} : Finset A) ∈ T.excl i)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    (j : J) (b : Bool) (hu : ¬D.Represented (D.mark j)) (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, ∃ mm e, D.Top (D.ht mm) (D.mark j) ∧ D.mark j + D.value mm e ∈ S)
    (hoppl : ∀ c ∈ T.opp j b, ∃ t e, D.ht t < D.ht j ∧ c = D.value t e)
    (hdel : ∀ mm, D.Top (D.ht mm) (D.mark j) → ∃ e,
      D.Represented (D.mark j + D.value mm e) → D.mark j + D.value mm e ∈ Δ.H) :
    9/64 ≤ D.pickedR (D.paperRule T) j b := by
  have hS := samples_pos (J := J)
  obtain ⟨m,hm⟩ := complete _ (hh.nz j)
  have hmj : m < D.ht j := D.lower_top hm (D.mark_lower j)
  -- translates of the mark by lower slots are nonslots
  have hns : ∀ (t : J) (e : Bool), D.ht t < D.ht j → D.Nonslot (D.mark j + D.value t e) := by
    intro t e htj k c h
    have hmk : D.mark j = D.value t e + D.value k c := by
      calc D.mark j = D.mark j + D.value t e + D.value t e := by
            rw [add_assoc,double_zero,add_zero]
        _ = D.value k c + D.value t e := by rw [h]
        _ = D.value t e + D.value k c := add_comm _ _
    rcases lt_trichotomy (D.ht k) (D.ht t) with hkt|hkt|hkt
    · exact hu ⟨t,k,e,c,hkt,hmk⟩
    · obtain rfl := D.inj hkt
      by_cases hec : e = c
      · subst hec
        rw [double_zero] at hmk
        exact hh.nz j hmk
      · have hc : c = !e := by cases e <;> cases c <;> simp_all
        rw [hc,D.partner] at hmk
        have := hh.inj hmk
        subst this
        exact lt_irrefl _ htj
    · exact hu ⟨k,t,c,e,hkt,hmk.trans (add_comm _ _)⟩
  have hne : ∀ (t : J) (e : Bool), D.mark j + D.value t e ≠ 0 := fun t e =>
    D.translate_ne (hh.sep j) t e
  -- cost of an opposite test
  have hoppc : ∀ c ∈ T.opp j b, 16 * D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j))) ≤ samples J := by
    intro c hc
    obtain ⟨t,e,htj,rfl⟩ := hoppl c hc
    by_cases hmt : m < D.ht t
    · have := D.high_oppR (D.paperRule T) hh complete hm hmt htj e
      linarith only [this,hS]
    · have hwb : D.Below (m + 1) (D.mark j + D.value t e) := D.below_add hm.1
        (fun l hl => (D.top t e).1 l (by omega))
      have hfc := D.fresh_costR (D.paperRule T) complete hm (hne t e) hwb
        (B := samples J / 8) (fun o ho => by
          have := D.nonslot_eighthR (D.paperRule T) hh complete o ho (hns t e htj)
          linarith only [this]) (by linarith only [hS])
      have hmono : D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
          ind (D.mark j + D.value t e ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j))) ≤
          D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
            ind (D.mark j + D.value t e ∈ D.LR (D.paperRule T) x s (D.ht j))) := by
        apply D.ev_mono 0 (fun _ => fair)
        intro x
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ind_imp fun h => h.1)
          (miss_bounds _ x).1
      linarith only [hfc,hmono]
  have hsumopp : ∑ c ∈ T.opp j b, D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j))) ≤ samples J / 8 := by
    have h1 : ∑ c ∈ T.opp j b, D.E 0 (fun x => miss (D.mark j) x *
        ∑ s : J → Bool, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j))) ≤
        ∑ c ∈ T.opp j b, samples J / 16 :=
      Finset.sum_le_sum (fun c hc => by have := hoppc c hc; linarith only [this])
    rw [Finset.sum_const,nsmul_eq_mul] at h1
    have h3 : ((T.opp j b).card : ℝ) ≤ 2 := by exact_mod_cast T.opp_two j b
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ samples J / 16)
    linarith only [h1,h4]
  -- the exclusion mass
  have hX : D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) ≤ 7/32 * samples J := by
    cases ho : D.owner m with
    | none =>
      have hunion : ∀ x s, ind (D.ExclAt (D.paperRule T) x s j b) ≤
          ∑ c ∈ T.opp j b, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) := by
        intro x s
        have hmj' : D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j) := fun h =>
          D.outsideR _ x s hm ho (D.LR_mono _ x s (D.bound j).le h)
        by_cases hE : D.ExclAt (D.paperRule T) x s j b
        · obtain ⟨c,hc,hO⟩ : ∃ c ∈ T.opp j b, D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
              D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j) := by
            rcases hE with h|h
            · exact absurd h hmj'
            · simp only [paperRule,not_and_or,not_forall,not_not] at h
              rcases h with ⟨S,hS',_⟩|⟨w,hw,_⟩|⟨c,hc,hcm⟩
              · obtain ⟨mm',e,hmm',_⟩ := hexcl S hS'
                have := D.unique_top hmm' hm
                rw [← this,(D.owner_eq _ _).mpr rfl] at ho
                exact absurd ho (by simp)
              · rw [hwit] at hw
                exact absurd hw (Finset.notMem_empty _)
              · exact ⟨c,hc,hcm,hmj'⟩
          have h2 := Finset.single_le_sum (f := fun c => ind (D.mark j + c ∈
            D.LR (D.paperRule T) x s (D.ht j) ∧ D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))
            (fun c _ => ind_nonneg _) hc
          have h3 : ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
              D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) = 1 := by simp [ind,hO]
          have h1 := ind_le_one (D.ExclAt (D.paperRule T) x s j b)
          linarith only [h1,h2,h3]
        · rw [show ind (D.ExclAt (D.paperRule T) x s j b) = 0 by simp [ind,hE]]
          exact sum_nonneg fun c _ => ind_nonneg _
      have he : D.E 0 (fun x => miss (D.mark j) x *
          ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) ≤
          D.E 0 (fun x => ∑ c ∈ T.opp j b, miss (D.mark j) x * ∑ s : J → Bool,
            ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
              D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j))) := by
        apply D.ev_mono 0 (fun _ => fair)
        intro x
        rw [← mul_sum,sum_comm]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hunion x s) (miss_bounds _ x).1
      rw [D.E_sum] at he
      linarith only [he,hsumopp,hS]
    | some mm =>
      obtain rfl := (D.owner_eq _ _).mp ho
      have hunion : ∀ x s, ind (D.ExclAt (D.paperRule T) x s j b) ≤
          ind (D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j)) +
          ind (D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j)) +
          ∑ c ∈ T.opp j b, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) := by
        intro x s
        have hnn : 0 ≤ ∑ c ∈ T.opp j b, ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) := sum_nonneg fun c _ => ind_nonneg _
        have a1 := ind_nonneg (D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j))
        have a2 := ind_nonneg (D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j))
        have h1 := ind_le_one (D.ExclAt (D.paperRule T) x s j b)
        by_cases hA : D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j) ∨
            D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j)
        · rcases hA with h|h
          · have : ind (D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j)) = 1 := by
              simp [ind,h]
            linarith only [this,a2,hnn,h1]
          · have : ind (D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j)) = 1 := by
              simp [ind,h]
            linarith only [this,a1,hnn,h1]
        · rw [not_or] at hA
          have hAe : ∀ e, D.mark j + D.value mm e ∉ D.LR (D.paperRule T) x s (D.ht j) := by
            intro e
            cases e
            · exact hA.2
            · exact hA.1
          have hmj' : D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j) := by
            intro h
            obtain ⟨-,hmem⟩ := (D.entryR _ x s mm hm).mp (D.LR_mono _ x s (D.bound j).le h)
            exact hAe (s mm) (D.LR_mono _ x s hmj.le hmem)
          by_cases hE : D.ExclAt (D.paperRule T) x s j b
          · obtain ⟨c,hc,hO⟩ : ∃ c ∈ T.opp j b, D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
                D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j) := by
              rcases hE with h|h
              · exact absurd h hmj'
              · simp only [paperRule,not_and_or,not_forall,not_not] at h
                rcases h with ⟨S,hS',hsub⟩|⟨w,hw,_⟩|⟨c,hc,hcm⟩
                · obtain ⟨mm',e,hmm',hmem⟩ := hexcl S hS'
                  obtain rfl := D.inj (D.unique_top hmm' hm)
                  exact absurd (hsub (Finset.mem_coe.mpr hmem)) (hAe e)
                · rw [hwit] at hw
                  exact absurd hw (Finset.notMem_empty _)
                · exact ⟨c,hc,hcm,hmj'⟩
            have h2 := Finset.single_le_sum (f := fun c => ind (D.mark j + c ∈
              D.LR (D.paperRule T) x s (D.ht j) ∧ D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)))
              (fun c _ => ind_nonneg _) hc
            have h3 : ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
                D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) = 1 := by simp [ind,hO]
            linarith only [h1,h2,h3,a1,a2]
          · rw [show ind (D.ExclAt (D.paperRule T) x s j b) = 0 by simp [ind,hE]]
            linarith only [a1,a2,hnn]
      have he : D.E 0 (fun x => miss (D.mark j) x *
          ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) ≤
          D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
              ind (D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j)) +
            miss (D.mark j) x * ∑ s : J → Bool,
              ind (D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j)) +
            ∑ c ∈ T.opp j b, miss (D.mark j) x * ∑ s : J → Bool,
              ind (D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
                D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j))) := by
        apply D.ev_mono 0 (fun _ => fair)
        intro x
        rw [← mul_sum,sum_comm,← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hunion x s) (miss_bounds _ x).1
      rw [D.E_add,D.E_add,D.E_sum] at he
      -- agreement costs
      have hagr : ∀ e, D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
          ind (D.mark j + D.value mm e ∈ D.LR (D.paperRule T) x s (D.ht j))) ≤ samples J / 16 := by
        intro e
        have hfc := D.fresh_costR (D.paperRule T) complete hm (hne mm e)
          (fun l hl => D.translate mm hm e l (by omega)) (B := samples J / 8) (fun o ho => by
            have := D.nonslot_eighthR (D.paperRule T) hh complete o ho (hns mm e hmj)
            linarith only [this]) (by linarith only [hS])
        linarith only [hfc]
      obtain ⟨ed,hed⟩ := hdel mm hm
      have hagr_del : D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
          ind (D.mark j + D.value mm ed ∈ D.LR (D.paperRule T) x s (D.ht j))) ≤ samples J / 32 := by
        have hfc := D.fresh_costR (D.paperRule T) complete hm (hne mm ed)
          (fun l hl => D.translate mm hm ed l (by omega)) (B := samples J / 16) (fun o ho => by
            by_cases hrep : D.Represented (D.mark j + D.value mm ed)
            · have hH := hed hrep
              obtain ⟨i',k',b',c',hlt',hw'⟩ := hrep
              rw [hw'] at hH ⊢
              have := D.rep_sixteenthM hh complete Δ T hopp hlt' hH
              linarith only [this]
            · have := D.unrep_sixteenthP hh complete T hR o ho (hns mm ed hmj) hrep
              linarith only [this]) (by linarith only [hS])
        linarith only [hfc]
      have hboth : D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
            ind (D.mark j + D.value mm true ∈ D.LR (D.paperRule T) x s (D.ht j))) +
          D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
            ind (D.mark j + D.value mm false ∈ D.LR (D.paperRule T) x s (D.ht j))) ≤
          3 * samples J / 32 := by
        cases ed
        · have := hagr true
          linarith only [this,hagr_del]
        · have := hagr false
          linarith only [this,hagr_del]
      linarith only [he,hboth,hsumopp]
  rw [D.picked_exclR _ hh complete j b]
  have hdiv : D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) / (2 * samples J) ≤ 7/64 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hX]
  linarith only [hdiv]

end System
end Reservations.Selection
