import Reservations.PaperDoubleRep

/-!
# sig:hom, part 1: acceptance with the extra equation `[d]_x = 1` (Lemma sig:accept)

For `d` independent of `h_j` (nonzero, below `n`, `d ≠ h_j`) the conditional acceptance
given `[d]_x = 1` is `E[(1 - miss_d) massR(p)] / (S/2)`, and since `E[(1 - miss_d) miss_j] = 1/4`,

  `2 E[(1 - miss_d) massR(p)] = S/4 - E[(1 - miss_d) miss_j Σ_s 1{ExclAt}]`   (`picked_homR`).

So `E(F(p) | [d]_x = 1) ≥ 3/32` is the conditional exclusion budget `10/16` (Draft 8345–8353).

* `fair_pairP`: `E[miss_a miss_b] = 1/4` for independent `a, b`.
* `witness_design_homR`: the witness designations cost at most `1/2` with the extra equation
  (homogeneous halving of `E[miss_j miss_m miss_d]`; Draft 8373–8374).
* `high_opp_homR`: an opposite test above `m` costs at most `1/16` with the extra equation,
  outside any event (Draft 8359–8363: `E[I_j I_t I_l (1 - I_d)] ≤ 1/16`).
* `accept_single_homP`: single marks, `E(F(p) | [d]_x = 1) ≥ 3/32` once each opposite test costs
  at most `1/16` outside the witness designations with the extra equation (`1/2 + 2/16`).
* `accept_single_hom_highP`: unconditionally when every opposite test lies above `m` or forces
  a witness.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

theorem fair_pairP (complete : D.Coordinates) {a b : A} (ha : D.Below D.n a)
    (hb : D.Below D.n b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    D.E 0 (fun x => miss a x * miss b x) = 1/4 := by
  have h (x : Mask A) : miss a x * miss b x =
      (1 + char a x + char b x + char (a + b) x)/4 := by
    rw [miss_char,miss_char,char_add]
    ring
  have he : a + b ≠ 0 := fun e => hab (add_right_cancel (e.trans (double_zero _).symm))
  have h₁ := D.fair_nonzero complete (D.below_add ha hb) he
  have h₂ := D.fair_nonzero complete ha ha0
  have h₃ := D.fair_nonzero complete hb hb0
  unfold coeff at h₁ h₂ h₃
  rw [funext h,D.E_div]
  simp only [D.E_add,D.E_const,h₁,h₂,h₃,add_zero]

variable [Fintype J]

/-- The acceptance identity with the extra equation. -/
theorem picked_homR (hh : D.Distinct) (complete : D.Coordinates) (j : J) (b : Bool) {d : A}
    (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j) :
    2 * D.E 0 (fun x => (1 - miss d x) * D.massR ok x (D.value j b)) =
      samples J / 4 - D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
        ∑ s : J → Bool, ind (D.ExclAt ok x s j b))) := by
  have hpt : ∀ x, 2 * D.massR ok x (D.value j b) = miss (D.mark j) x * samples J -
      miss (D.mark j) x * ∑ s : J → Bool, ind (D.ExclAt ok x s j b) := by
    intro x
    rw [D.mass_pairR ok x _ j]
    rw [sum_congr rfl (fun s _ => by rw [D.slot_pairedR ok x s j b,D.ind_allowedAt ok x s j b])]
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,samples]
    ring
  have hfun : (fun x => 2 * ((1 - miss d x) * D.massR ok x (D.value j b))) =
      fun x => samples J * (miss (D.mark j) x - miss d x * miss (D.mark j) x) -
        (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool, ind (D.ExclAt ok x s j b)) := by
    funext x
    have := hpt x
    linear_combination (1 - miss d x) * this
  have hE := congrArg (D.E 0) hfun
  rw [D.E_mul,D.E_sub,D.E_mul,D.E_sub,D.miss_mean,D.fair_mark hh complete j,
    D.fair_pairP complete hd (D.mark_below j) hd0 (hh.nz j) hdj] at hE
  rw [hE]
  ring

/-- The witness designations with the extra equation: conditional cost at most `1/2`. -/
theorem witness_design_homR (hh : D.Distinct) (complete : D.Coordinates) {i mo qo : J}
    (bu ba : Bool) (hmq : mo ≠ qo) (him : i ≠ mo) (hiq : i ≠ qo) {d : A} (hd : D.Below D.n d) :
    8 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark i) x * ∑ s : J → Bool,
      ind ((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) ≤
        samples J := by
  have hpt : ∀ x, (1 - miss d x) * (miss (D.mark i) x * ∑ s : J → Bool,
      ind ((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
      samples J / 2 * (miss (D.mark i) x * miss (D.mark mo) x) -
        samples J / 2 * (miss (D.mark i) x * miss (D.mark mo) x * miss d x) +
      (samples J / 2 * (miss (D.mark i) x * miss (D.mark qo) x) -
        samples J / 2 * (miss (D.mark i) x * miss (D.mark qo) x * miss d x)) := by
    intro x
    have hs : ∀ s : J → Bool,
        ind ((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)) =
        miss (D.mark mo) x * ind (s mo = bu) + miss (D.mark qo) x * ind (s qo = ba) -
          miss (D.mark mo) x * miss (D.mark qo) x * (ind (s mo = bu) * ind (s qo = ba)) := by
      intro s
      by_cases h1 : x (D.mark mo) = 0 <;> by_cases h2 : s mo = bu <;>
        by_cases h3 : x (D.mark qo) = 0 <;> by_cases h4 : s qo = ba <;>
        simp [ind,miss,h1,h2,h3,h4]
    rw [sum_congr rfl (fun s _ => hs s),sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
      ← mul_sum,coin_halfP,coin_halfP,coin_quarterP hmq]
    have md := miss_bounds d x
    have mi := (miss_bounds (D.mark i) x).1
    have h0 : 0 ≤ (1 - miss d x) * miss (D.mark i) x *
        (miss (D.mark mo) x * miss (D.mark qo) x * (samples J / 4)) :=
      mul_nonneg (mul_nonneg (by linarith only [md.2]) mi) (mul_nonneg (mul_nonneg
        (miss_bounds _ x).1 (miss_bounds _ x).1) (by linarith only [samples_pos (J := J)]))
    nlinarith
  have he := D.ev_mono 0 (fun _ => fair) D.n hpt
  change D.E 0 _ ≤ D.E 0 (fun x => samples J / 2 * (miss (D.mark i) x * miss (D.mark mo) x) -
      samples J / 2 * (miss (D.mark i) x * miss (D.mark mo) x * miss d x) +
    (samples J / 2 * (miss (D.mark i) x * miss (D.mark qo) x) -
      samples J / 2 * (miss (D.mark i) x * miss (D.mark qo) x * miss d x))) at he
  rw [D.E_add,D.E_sub,D.E_sub,D.E_mul,D.E_mul,D.E_mul,D.E_mul,D.fair_two hh complete him,
    D.fair_two hh complete hiq] at he
  have h1 := D.E_halving_two complete (D.mark_below i) (D.mark_below mo) hd
  have h2 := D.E_halving_two complete (D.mark_below i) (D.mark_below qo) hd
  rw [D.fair_two hh complete him] at h1
  rw [D.fair_two hh complete hiq] at h2
  have hS := samples_pos (J := J)
  nlinarith

/-- An opposite test above `m = top(h_j)` with the extra equation: conditional cost at most
`1/16`, outside any event `V`. -/
theorem high_opp_homR (hh : D.Distinct) (complete : D.Coordinates) {j t : J} {m : ℕ}
    (hm : D.Top m (D.mark j)) (hmt : m < D.ht t) (htj : D.ht t < D.ht j) (e : Bool)
    {d : A} (hd : D.Below D.n d) (V : Mask A → (J → Bool) → Prop) :
    64 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
        D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬V x s))) ≤ samples J := by
  have hS := samples_pos (J := J)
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
  have hs : ∀ x s, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬V x s) ≤
      miss (D.mark t) x * (ind (s t = !e) * ind (D.FallsR ok x s (D.mark j + D.mark t))) := by
    intro x s
    by_cases h : (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬V x s
    · obtain ⟨⟨hw1,hw2⟩,-⟩ := h
      obtain ⟨hal,hmem⟩ := (D.entryR ok x s t hw).mp (D.LR_mono ok x s (D.bound j).le hw1)
      have hst : s t = !e := bool_neP fun h' => by
        rw [h',hwe] at hmem
        exact hw2 (D.LR_mono ok x s htj.le hmem)
      rw [hst,hwz] at hmem
      have hF : D.FallsR ok x s (D.mark j + D.mark t) :=
        (D.stableR ok x s hzb (D.bound t).le).mpr hmem
      exact (ind_le_one _).trans (le_of_eq (by simp [ind,miss,hal.1,hst,hF]))
    · rw [ind_zeroP h]
      exact mul_nonneg (miss_bounds _ x).1 (mul_nonneg (ind_nonneg _) (ind_nonneg _))
  have h1 : ∀ x, ∑ s : J → Bool, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬V x s) ≤
      miss (D.mark t) x * (D.massR ok x (D.mark j + D.mark t) / 2) := by
    intro x
    refine (sum_le_sum fun s _ => hs x s).trans (le_of_eq ?_)
    rw [← mul_sum,coin_avgP t (!e) (fun s => ind (D.FallsR ok x s (D.mark j + D.mark t)))
      (fun s => by simp only [D.flip_lowerR ok x s t hzb])]
    rfl
  obtain ⟨l,hl⟩ := complete _ hz0
  have hlt : l < D.ht t := D.lower_top hl hzb
  cases ho : D.owner l with
  | none =>
    have hzero : ∀ x, (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬V x s)) ≤ 0 := by
      intro x
      have h2 := h1 x
      rw [D.massR_zero_of_unowned ok hl ho x,zero_div,mul_zero] at h2
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [(miss_bounds d x).2])
        (mul_nonpos_of_nonneg_of_nonpos (miss_bounds _ x).1 h2)
    have he := D.ev_mono 0 (fun _ => fair) D.n hzero
    change D.E 0 _ ≤ D.E 0 (fun _ => (0:ℝ)) at he
    rw [D.E_const] at he
    linarith only [he,hS]
  | some ll =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hjl : j ≠ ll := fun h => by rw [h] at htj; omega
    have htl : t ≠ ll := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hx : D.mark ll ≠ D.mark j + D.mark t := by
      intro h
      have h1 := hl.2
      rw [← h,D.mark_lower ll _ le_rfl] at h1
      exact zero_ne_one h1
    have hpt : ∀ x, (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬V x s)) ≤
        samples J / 4 * (miss (D.mark j) x * miss (D.mark t) x * miss (D.mark ll) x) -
          samples J / 4 * (miss (D.mark j) x * miss (D.mark t) x * miss (D.mark ll) x *
            miss d x) := by
      intro x
      have h2 := D.mass_capR ok x ll hl
      have md := miss_bounds d x
      have mj := (miss_bounds (D.mark j) x).1
      have mt := (miss_bounds (D.mark t) x).1
      have h3 : ∑ s : J → Bool, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬V x s) ≤
          miss (D.mark t) x * (miss (D.mark ll) x * samples J / 4) := by
        refine (h1 x).trans ?_
        apply mul_le_mul_of_nonneg_left _ mt
        linarith only [h2]
      have h4 := mul_le_mul_of_nonneg_left h3
        (mul_nonneg (by linarith only [md.2] : (0:ℝ) ≤ 1 - miss d x) mj)
      linarith only [h4]
    have he := D.ev_mono 0 (fun _ => fair) D.n hpt
    change D.E 0 _ ≤ D.E 0 (fun x => samples J / 4 * (miss (D.mark j) x * miss (D.mark t) x *
      miss (D.mark ll) x) - samples J / 4 * (miss (D.mark j) x * miss (D.mark t) x *
        miss (D.mark ll) x * miss d x)) at he
    rw [D.E_sub,D.E_mul,D.E_mul,D.fair_three hh complete hjt hjl htl hx] at he
    have hh4 := D.E_halving_three complete (D.mark_below j) (D.mark_below t)
      (D.mark_below ll) hd
    rw [D.fair_three hh complete hjt hjl htl hx] at hh4
    nlinarith

/-- (sig:hom) for single marks: `E(F(p) | [d]_x = 1) ≥ 3/32`, in the form
`3 S ≤ 64 E[(1 - miss_d) massR(p)]`, once each opposite test costs at most `1/16` outside the
witness designations with the extra equation (Draft 8345–8353, 8371–8374, 8435–8437). -/
theorem accept_single_homP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qo : J}
    {bu ba : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j)
    (hcost : ∀ c ∈ T.opp j b, 64 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
      ∑ s : J → Bool, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))))) ≤
          samples J) :
    3 * samples J ≤
      64 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
  have hS := samples_pos (J := J)
  have hbq : D.Below (D.ht mo) (D.value qo ba) := fun t ht => (D.top qo ba).1 t (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hrep]
    constructor
    · intro t ht
      rw [map_add,(D.top mo bu).1 t ht,hbq t (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hmj : D.ht mo < D.ht j := D.lower_top htop (D.mark_lower j)
  have hmq : mo ≠ qo := fun h => by rw [h] at hqm; exact lt_irrefl _ hqm
  have hjm : j ≠ mo := fun h => by rw [h] at hmj; exact lt_irrefl _ hmj
  have hjq : j ≠ qo := fun h => by rw [h] at hmj; omega
  have he : D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b))) ≤
      D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
        ind ((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) +
        ∑ c ∈ T.opp j b, (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))))) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have hdx : 0 ≤ (1 - miss d x) * miss (D.mark j) x :=
      mul_nonneg (by linarith only [(miss_bounds d x).2]) (miss_bounds _ x).1
    have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) =>
      D.excl_designP T Δ hopp j b hqm hrep hwit hexcl
        (fun x s => (x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))
        (fun _ _ h => h) x s
    rw [sum_add_distrib,sum_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hdx
    have e1 : ∑ c ∈ T.opp j b, (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) =
        (1 - miss d x) * miss (D.mark j) x * ∑ c ∈ T.opp j b, ∑ s : J → Bool,
          ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) := by
      rw [mul_sum]
      exact sum_congr rfl fun c _ => by ring
    rw [e1]
    linarith only [h2]
  rw [D.E_add,D.E_sum] at he
  have hW := D.witness_design_homR hh complete bu ba hmq hjm hjq hd
  have hsumopp : ∑ c ∈ T.opp j b, D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
      ∑ s : J → Bool, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))))) ≤
      samples J / 32 := by
    have h1 : ∑ c ∈ T.opp j b, D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
        ∑ s : J → Bool, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))))) ≤
        ∑ c ∈ T.opp j b, samples J / 64 :=
      Finset.sum_le_sum (fun c hc => by have := hcost c hc; linarith only [this])
    rw [Finset.sum_const,nsmul_eq_mul] at h1
    have h3 : ((T.opp j b).card : ℝ) ≤ 2 := by exact_mod_cast T.opp_two j b
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ samples J / 64)
    linarith only [h1,h4]
  have hid := D.picked_homR (D.paperRule T) hh complete j b hd hd0 hdj
  linarith only [he,hW,hsumopp,hid]

/-- (sig:hom) for single marks whose opposite tests all lie above `m` or force a witness. -/
theorem accept_single_hom_highP (hh : D.Distinct) (complete : D.Coordinates)
    (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J)
    (b : Bool) {mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark j = D.value mo bu + D.value qo ba) (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j)
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qo ba)) :
    3 * samples J ≤
      64 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
  have hbq : D.Below (D.ht mo) (D.value qo ba) := fun t ht => (D.top qo ba).1 t (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hrep]
    constructor
    · intro t ht
      rw [map_add,(D.top mo bu).1 t ht,hbq t (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  refine D.accept_single_homP hh complete T Δ hopp j b hqm hrep hwit hexcl hd hd0 hdj
    fun c hc => ?_
  rcases hcases c hc with ⟨t,e,hmt,htj,rfl⟩|hw
  · exact D.high_opp_homR _ hh complete htop hmt htj e hd _
  · have hzero : ∀ x, (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) = 0 := by
      intro x
      rw [sum_eq_zero (fun s _ => ind_zeroP (D.opp_witness_zeroR _ x s hw)),mul_zero,mul_zero]
    simp only [hzero,D.E_const]
    linarith only [samples_pos (J := J)]

end System
end Reservations.Selection
