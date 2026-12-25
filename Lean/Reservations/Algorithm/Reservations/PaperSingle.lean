import Reservations.PaperAccept

/-!
# sig:accept, part 2: homogeneous halving, optional coins, and singly represented marks

* `E_char_prod_nonneg`, `E_halving`: under the uniform mask, a further homogeneous condition at
  least halves any product of homogeneous indicators (Draft 8337–8342: "an additional
  independent homogeneous condition can at most double the estimates"). Character expansion,
  by induction on the product.
* `coin_halfP`, `coin_quarterP`: designation coins are fair and independent.
* `mix_picked`: the optional witness of probability `5/16` (Draft 8220–8221, 8766–8769) is a
  coin independent of masks and designations. A rule chosen by such coins is a weighted mixture
  of fixed rules, and every bound proved for fixed rules averages over the mixture.
* `witness_designR`: the union of the two witness designation events costs `7/16`, conditional
  on `I_j = 1` (Draft 8372–8375).
* `high_opp_saveR`: an opposite test above `m` costs `3/64` outside the designation event of a
  witness whose index differs from `top(z)` (Draft 8395–8400).
* `accept_singleP`: a **singly represented** mark is accepted with probability at least
  `15/128` once each opposite test costs at most `3/64` outside the witness designation events
  (Draft 8389–8437, budget `7/16 + 2 * 3/64 = 17/32`). `accept_single_highP`: this holds
  unconditionally when every opposite test lies above `m`.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

theorem char_zero_one (x : Mask A) : char (0 : A) x = 1 := by simp [char]

/-- Characters against homogeneous products have nonnegative mean. -/
theorem E_char_prod_nonneg (complete : D.Coordinates) {ι : Type} (s : Finset ι) (a : ι → A)
    (ha : ∀ k ∈ s, D.Below D.n (a k)) (v : A) (hv : D.Below D.n v) :
    0 ≤ D.E 0 (fun x => char v x * ∏ k ∈ s, miss (a k) x) := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simp only [Finset.prod_empty,mul_one]
    by_cases h0 : v = 0
    · subst h0
      simp only [char_zero_one,D.E_const]
      norm_num
    · have h1 := D.fair_nonzero complete hv h0
      unfold coeff at h1
      have h2 : D.E 0 (fun x => char v x) = 0 := h1
      rw [h2]
  | insert k0 s hk0 ih =>
    have hsplit : ∀ x, char v x * ∏ k ∈ insert k0 s, miss (a k) x =
        (1/2) * (char v x * ∏ k ∈ s, miss (a k) x) +
          (1/2) * (char (v + a k0) x * ∏ k ∈ s, miss (a k) x) := by
      intro x
      rw [Finset.prod_insert hk0,miss_char,char_add]
      ring
    rw [funext hsplit,D.E_add,D.E_mul,D.E_mul]
    have h1 := ih (fun k hk => ha k (Finset.mem_insert_of_mem hk)) v hv
    have h2 := ih (fun k hk => ha k (Finset.mem_insert_of_mem hk)) (v + a k0)
      (D.below_add hv (ha k0 (Finset.mem_insert_self k0 s)))
    linarith only [h1,h2]

/-- Homogeneous halving: one more homogeneous indicator keeps at least half of the mean. -/
theorem E_halving (complete : D.Coordinates) {ι : Type} (s : Finset ι) (a : ι → A)
    (ha : ∀ k ∈ s, D.Below D.n (a k)) (b : A) (hb : D.Below D.n b) :
    D.E 0 (fun x => ∏ k ∈ s, miss (a k) x) / 2 ≤
      D.E 0 (fun x => miss b x * ∏ k ∈ s, miss (a k) x) := by
  have hsplit : ∀ x, miss b x * ∏ k ∈ s, miss (a k) x =
      (1/2) * (∏ k ∈ s, miss (a k) x) + (1/2) * (char b x * ∏ k ∈ s, miss (a k) x) := by
    intro x
    rw [miss_char]
    ring
  rw [funext hsplit,D.E_add,D.E_mul,D.E_mul]
  have := D.E_char_prod_nonneg complete s a ha b hb
  linarith only [this]

theorem E_halving_two (complete : D.Coordinates) {a b c : A} (ha : D.Below D.n a)
    (hb : D.Below D.n b) (hc : D.Below D.n c) :
    D.E 0 (fun x => miss a x * miss b x) / 2 ≤ D.E 0 (fun x => miss a x * miss b x * miss c x) := by
  have h := D.E_halving complete (Finset.univ : Finset Bool) (fun t => if t then a else b)
    (fun k _ => by cases k <;> simpa) c hc
  simp only [Fintype.prod_bool,Bool.false_eq_true,↓reduceIte] at h
  have e1 : (fun x => miss c x * (miss a x * miss b x)) = fun x => miss a x * miss b x * miss c x := by
    funext x; ring
  rw [e1] at h
  exact h

theorem E_halving_three (complete : D.Coordinates) {a b c d : A} (ha : D.Below D.n a)
    (hb : D.Below D.n b) (hc : D.Below D.n c) (hd : D.Below D.n d) :
    D.E 0 (fun x => miss a x * miss b x * miss c x) / 2 ≤
      D.E 0 (fun x => miss a x * miss b x * miss c x * miss d x) := by
  have h := D.E_halving complete (Finset.univ : Finset (Fin 3)) ![a, b, c]
    (fun k _ => by fin_cases k <;> simpa) d hd
  simp only [Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at h
  have e1 : (fun x => miss d x * (miss a x * miss b x * miss c x)) =
      fun x => miss a x * miss b x * miss c x * miss d x := by
    funext x; ring
  rw [e1] at h
  exact h

variable [Fintype J]

theorem coin_halfP (j : J) (b : Bool) : ∑ s : J → Bool, ind (s j = b) = samples J / 2 := by
  have h := (flipEquiv j).sum_comp (fun s => ind (s j = b))
  change ∑ s, ind ((flip j s) j = b) = _ at h
  have hf : ∀ s : J → Bool, (flip j s) j = !(s j) := fun s => by simp [flip]
  simp only [hf] at h
  have hone : ∀ s : J → Bool, ind (s j = b) + ind ((!s j) = b) = 1 := fun s => by
    cases h : s j <;> cases b <;> simp [ind]
  have hs : ∑ s : J → Bool, (ind (s j = b) + ind ((!s j) = b)) = samples J := by
    simp only [hone,sum_const,card_univ,nsmul_eq_mul,mul_one,samples]
  rw [sum_add_distrib,h] at hs
  linarith only [hs]

theorem coin_quarterP {j k : J} (hjk : j ≠ k) (b c : Bool) :
    ∑ s : J → Bool, ind (s j = b) * ind (s k = c) = samples J / 4 := by
  have h := (flipEquiv k).sum_comp (fun s => ind (s j = b) * ind (s k = c))
  change ∑ s, ind ((flip k s) j = b) * ind ((flip k s) k = c) = _ at h
  have hf1 : ∀ s : J → Bool, (flip k s) j = s j := fun s => by simp [flip,hjk]
  have hf2 : ∀ s : J → Bool, (flip k s) k = !(s k) := fun s => by simp [flip]
  simp only [hf1,hf2] at h
  have hone : ∀ s : J → Bool, ind (s k = c) + ind ((!s k) = c) = 1 := fun s => by
    cases h : s k <;> cases c <;> simp [ind]
  have hs : ∑ s : J → Bool, (ind (s j = b) * ind (s k = c) + ind (s j = b) * ind ((!s k) = c)) =
      samples J / 2 := by
    rw [← coin_halfP j b]
    exact sum_congr rfl fun s _ => by rw [← mul_add,hone,mul_one]
  rw [sum_add_distrib,h] at hs
  linarith only [hs]

/-- The witness designation union, conditional cost `7/16` (Draft 8372–8375). -/
theorem witness_designR (hh : D.Distinct) (complete : D.Coordinates) {i mo qo : J}
    (bu ba : Bool) (hmq : mo ≠ qo) (him : i ≠ mo) (hiq : i ≠ qo) :
    32 * D.E 0 (fun x => miss (D.mark i) x * ∑ s : J → Bool,
      ind ((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
        7 * samples J := by
  have hpt : ∀ x, miss (D.mark i) x * ∑ s : J → Bool,
      ind ((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)) =
      samples J / 2 * (miss (D.mark i) x * miss (D.mark mo) x) +
      samples J / 2 * (miss (D.mark i) x * miss (D.mark qo) x) -
      samples J / 4 * (miss (D.mark i) x * miss (D.mark mo) x * miss (D.mark qo) x) := by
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
    ring
  rw [funext hpt,D.E_sub,D.E_add,D.E_mul,D.E_mul,D.E_mul,
    D.fair_two hh complete him,D.fair_two hh complete hiq]
  have h3 := D.E_halving_two complete (D.mark_below i) (D.mark_below mo) (D.mark_below qo)
  rw [D.fair_two hh complete him] at h3
  have hS := samples_pos (J := J)
  nlinarith

/-- An opposite test above `m = top(h_j)`, outside the designation event of a witness `so`
whose index differs from those of `t` and of `top(z)`, costs `3/64` conditionally
(Draft 8395–8400). -/
theorem high_opp_saveR (hh : D.Distinct) (complete : D.Coordinates) {j t so : J} {m : ℕ}
    (hm : D.Top m (D.mark j)) (hmt : m < D.ht t) (htj : D.ht t < D.ht j) (e bs : Bool)
    (hst : so ≠ t) (hsl : ∀ l, D.Top (D.ht l) (D.mark j + D.mark t) → so ≠ l) :
    128 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
        D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬(x (D.mark so) = 0 ∧ s so = bs))) ≤
          3 * samples J := by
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
  -- the save factor
  set K : Mask A → (J → Bool) → ℝ := fun x s => 1 - miss (D.mark so) x * ind (s so = bs)
    with hK
  have hK0 : ∀ x s, 0 ≤ K x s := fun x s => by
    simp only [hK]
    nlinarith [miss_bounds (D.mark so) x,ind_nonneg (s so = bs),ind_le_one (s so = bs)]
  have hKind : ∀ x s, ind (¬(x (D.mark so) = 0 ∧ s so = bs)) = K x s := fun x s => by
    simp only [hK]
    by_cases h1 : x (D.mark so) = 0 <;> by_cases h2 : s so = bs <;> simp [ind,miss,h1,h2]
  -- pointwise in the coins
  have hs : ∀ x s, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬(x (D.mark so) = 0 ∧ s so = bs)) ≤
      miss (D.mark t) x * ind (s t = !e) *
        ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s := by
    intro x s
    rw [ind_and,hKind]
    have hK1 := hK0 x s
    by_cases h1 : D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧ D.mark j ∉ D.LR ok x s (D.ht j)
    · obtain ⟨hw1,hw2⟩ := h1
      obtain ⟨hal,hmem⟩ := (D.entryR ok x s t hw).mp (D.LR_mono ok x s (D.bound j).le hw1)
      have hst' : s t = !e := by
        by_contra hne
        have h' : s t = e := by cases h : s t <;> cases e <;> simp_all
        rw [h',hwe] at hmem
        exact hw2 (D.LR_mono ok x s htj.le hmem)
      rw [hst',hwz] at hmem
      have : ind (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) = 1 := by simp [ind,hw1,hw2]
      rw [this]
      simp [ind,miss,hal.1,hst',hmem]
    · rw [show ind (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) = 0 by simp [ind,h1],zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg (miss_bounds _ x).1 (ind_nonneg _))
        (ind_nonneg _)) hK1
  -- average over the designation at `t`
  have hhalf : ∀ x, ∑ s : J → Bool, ind (s t = !e) *
      (ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s) =
        (∑ s : J → Bool, ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s) / 2 := by
    intro x
    have hG : ∀ s, ind (D.mark j + D.mark t ∈ D.LR ok x (flip t s) (D.ht t)) * K x (flip t s) =
        ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s := fun s => by
      rw [D.LR_flip_le ok x s t le_rfl]
      simp only [hK,flip,hst,↓reduceIte]
    have hflip := (flipEquiv t).sum_comp (fun s => ind (s t = !e) *
      (ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s))
    change (∑ s, ind ((flip t s) t = !e) *
      (ind (D.mark j + D.mark t ∈ D.LR ok x (flip t s) (D.ht t)) * K x (flip t s))) = _ at hflip
    have hft : ∀ s, (flip t s) t = !(s t) := fun s => by simp [flip]
    simp only [hG,hft] at hflip
    have hone : ∀ s : J → Bool, ind (s t = !e) + ind ((!s t) = !e) = 1 := fun s => by
      cases h : s t <;> cases e <;> simp [ind]
    have h2 : 2 * ∑ s : J → Bool, ind (s t = !e) *
        (ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s) =
        ∑ s : J → Bool, ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s := by
      rw [two_mul]
      nth_rewrite 2 [← hflip]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [← add_mul,hone s,one_mul]
    linarith only [h2]
  obtain ⟨l,hl⟩ := complete _ hz0
  have hlt : l < D.ht t := D.lower_top hl hzb
  have hFz : ∀ x s, (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) ↔
      D.FallsR ok x s (D.mark j + D.mark t) := fun x s =>
    (D.stableR ok x s hzb (D.bound t).le).symm
  cases ho : D.owner l with
  | none =>
    have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬(x (D.mark so) = 0 ∧ s so = bs)) ≤ 0 := by
      intro x
      have hsum := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hs x s
      have hz : ∀ s, ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) = 0 := fun s => by
        simp [ind,hFz x s,D.outsideR ok x s hl ho]
      simp only [hz,mul_zero,zero_mul,sum_const_zero] at hsum
      exact mul_nonpos_of_nonneg_of_nonpos (miss_bounds _ x).1 hsum
    have hE := D.ev_mono 0 (fun _ => fair) D.n hzero
    change D.E 0 _ ≤ D.E 0 (fun _ => (0:ℝ)) at hE
    rw [D.E_const] at hE
    linarith only [hE,samples_pos (J := J)]
  | some ll =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hsl' : so ≠ ll := hsl ll hl
    have hjl : j ≠ ll := fun h => by rw [h] at htj; omega
    have htl : t ≠ ll := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hx : D.mark ll ≠ D.mark j + D.mark t := by
      intro h
      have h1 := hl.2
      rw [← h,D.mark_lower ll _ le_rfl] at h1
      exact zero_ne_one h1
    -- pair over the designation at `ll`
    have hpair : ∀ x, ∑ s : J → Bool, ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s ≤
        miss (D.mark ll) x * (samples J - miss (D.mark so) x * (samples J / 2)) / 2 := by
      intro x
      have hKl : ∀ s, K x (flip ll s) = K x s := fun s => by
        simp only [hK,flip,hsl',↓reduceIte]
      have hflip := (flipEquiv ll).sum_comp (fun s =>
        ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s)
      change (∑ s, ind (D.mark j + D.mark t ∈ D.LR ok x (flip ll s) (D.ht t)) *
        K x (flip ll s)) = _ at hflip
      simp only [hKl] at hflip
      have h2 : 2 * ∑ s : J → Bool, ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s =
          ∑ s : J → Bool, (ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) +
            ind (D.mark j + D.mark t ∈ D.LR ok x (flip ll s) (D.ht t))) * K x s := by
        rw [two_mul]
        nth_rewrite 2 [← hflip]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun s _ => by ring
      have h3 : ∀ s, (ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) +
          ind (D.mark j + D.mark t ∈ D.LR ok x (flip ll s) (D.ht t))) * K x s ≤
          miss (D.mark ll) x * K x s := fun s => by
        rw [propext (hFz x s),propext (hFz x (flip ll s))]
        exact mul_le_mul_of_nonneg_right (D.pair_capR ok x s ll hl) (hK0 x s)
      have h4 : ∑ s : J → Bool, K x s = samples J - miss (D.mark so) x * (samples J / 2) := by
        simp only [hK,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum,
          coin_halfP,samples]
      have h5 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => h3 s
      rw [← mul_sum,h4] at h5
      linarith only [h2,h5]
    have he : D.E 0 (fun x => 128 * (miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬(x (D.mark so) = 0 ∧ s so = bs)))) ≤
        D.E 0 (fun x => 32 * samples J * (miss (D.mark j) x * miss (D.mark t) x *
          miss (D.mark ll) x) - 16 * samples J * (miss (D.mark j) x * miss (D.mark t) x *
            miss (D.mark ll) x * miss (D.mark so) x)) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      have hsum := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hs x s
      have hrw : ∑ s : J → Bool, miss (D.mark t) x * ind (s t = !e) *
          ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s =
          miss (D.mark t) x * ((∑ s : J → Bool,
            ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s) / 2) := by
        rw [← hhalf x,mul_sum]
        exact sum_congr rfl fun s _ => by ring
      rw [hrw] at hsum
      have hp := hpair x
      have mj := (miss_bounds (D.mark j) x).1
      have mt := (miss_bounds (D.mark t) x).1
      have h3 := mul_le_mul_of_nonneg_left hsum mj
      have h4 := mul_le_mul_of_nonneg_left hp (mul_nonneg mj mt)
      nlinarith
    rw [D.E_mul,D.E_sub,D.E_mul,D.E_mul,D.fair_three hh complete hjt hjl htl hx] at he
    have hh4 := D.E_halving_three complete (D.mark_below j) (D.mark_below t) (D.mark_below ll)
      (D.mark_below so)
    rw [D.fair_three hh complete hjt hjl htl hx] at hh4
    have hS := samples_pos (J := J)
    nlinarith

/-- Optional witness coins (Draft 8220–8221, 8766–8769): independent of masks and designations,
so the pass with coin `ω` (weight `w ω`) is a mixture of fixed rules. A per-rule bound with
penalty `pen` whenever the optional witness is present averages to the penalty times its
probability (`5/16` in the draft). -/
theorem mix_picked_opt {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (rule : Ω → J → Bool → Finset I → Prop)
    (opt : Ω → Prop) (j : J) (b : Bool) (base pen : ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hsum : ∑ ω, w ω = 1)
    (h : ∀ ω, base - ind (opt ω) * pen ≤ D.pickedR (rule ω) j b) :
    base - (∑ ω, w ω * ind (opt ω)) * pen ≤ ∑ ω, w ω * D.pickedR (rule ω) j b := by
  have h1 : ∑ ω, w ω * (base - ind (opt ω) * pen) ≤ ∑ ω, w ω * D.pickedR (rule ω) j b :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)
  have h2 : ∑ ω, w ω * (base - ind (opt ω) * pen) = base - (∑ ω, w ω * ind (opt ω)) * pen := by
    rw [show (fun ω => w ω * (base - ind (opt ω) * pen)) =
        fun ω => base * w ω - pen * (w ω * ind (opt ω)) by funext ω; ring,
      sum_sub_distrib,← mul_sum,← mul_sum,hsum]
    ring
  linarith only [h1,h2]

/-- sig:accept for a **singly represented** mark `h_j = u + A` (`u` at `m`, `A` lower): with the
witness designation events costing `7/16`, acceptance is at least `15/128` once every opposite
test costs at most `3/64` outside those events (Draft 8389–8437). Test shapes (Draft
8204–8208): no witnesses; every exclusion set of `R_j` contains a witness or is the pair
`{h_m, h_j + e_m}`. -/
theorem accept_singleP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qo : J}
    {bu ba : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    (hcost : ∀ c ∈ T.opp j b, 128 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) ≤ 3 * samples J) :
    15/128 ≤ D.pickedR (D.paperRule T) j b := by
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
  -- witness designation events
  set W : Mask A → (J → Bool) → Prop := fun x s =>
    (x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba) with hW
  have hFW : ∀ x s, D.FallsR (D.paperRule T) x s (D.value mo bu) ∨
      D.FallsR (D.paperRule T) x s (D.value qo ba) → W x s := by
    intro x s h
    rcases h with h|h
    · rw [D.slotR_iff] at h
      exact Or.inl ⟨h.1.1,h.2⟩
    · rw [D.slotR_iff] at h
      exact Or.inr ⟨h.1.1,h.2⟩
  have hunion : ∀ x s, ind (D.ExclAt (D.paperRule T) x s j b) ≤ ind (W x s) +
      ∑ c ∈ T.opp j b, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬W x s) := by
    intro x s
    have hnn : 0 ≤ ∑ c ∈ T.opp j b, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬W x s) :=
      sum_nonneg fun c _ => ind_nonneg _
    have h1 := ind_le_one (D.ExclAt (D.paperRule T) x s j b)
    by_cases hw : W x s
    · have : ind (W x s) = 1 := by simp [ind,hw]
      linarith only [this,hnn,h1]
    · have hu : D.value mo bu ∉ D.LR (D.paperRule T) x s (D.ht j) := fun h =>
        hw (hFW x s (Or.inl (D.LR_mono _ x s (D.bound j).le h)))
      have ha : D.value qo ba ∉ D.LR (D.paperRule T) x s (D.ht j) := fun h =>
        hw (hFW x s (Or.inr (D.LR_mono _ x s (D.bound j).le h)))
      have hmj' : D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j) := by
        intro h
        have hF : D.FallsR (D.paperRule T) x s (D.value mo bu + D.value qo ba) := by
          rw [← hrep]
          exact D.LR_mono _ x s (D.bound j).le h
        have hr : D.value mo bu + D.value qo ba ∈ Δ.H := hrep ▸ Δ.marks j
        exact hw (hFW x s (Or.inl ((D.productM x s Δ T hopp bu ba hqm hr).mp hF).1))
      by_cases hE : D.ExclAt (D.paperRule T) x s j b
      · obtain ⟨c,hc,hO⟩ : ∃ c ∈ T.opp j b, D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) := by
          rcases hE with h|h
          · exact absurd h hmj'
          · simp only [paperRule,not_and_or,not_forall,not_not] at h
            rcases h with ⟨S',hS',hsub⟩|⟨w',hw',_⟩|⟨c,hc,hcm⟩
            · exfalso
              rcases hexcl S' hS' with h|h|⟨h1',h2'⟩
              · exact hu (hsub (Finset.mem_coe.mpr h))
              · exact ha (hsub (Finset.mem_coe.mpr h))
              · have hm' : D.mark mo ∈ D.LR (D.paperRule T) x s (D.ht j) :=
                  hsub (Finset.mem_coe.mpr h1')
                have he' : D.mark j + D.value mo true ∈ D.LR (D.paperRule T) x s (D.ht j) :=
                  hsub (Finset.mem_coe.mpr h2')
                apply ha
                cases bu
                · have := (D.LR (D.paperRule T) x s (D.ht j)).add_mem he' hm'
                  rwa [hrep,show D.value mo false + D.value qo ba + D.value mo true + D.mark mo =
                    D.value qo ba by
                      rw [← D.partner mo false]
                      calc D.value mo false + D.value qo ba + D.value mo (!false) +
                            (D.value mo false + D.value mo (!false))
                          = D.value qo ba + (D.value mo false + D.value mo false) +
                            (D.value mo (!false) + D.value mo (!false)) := by abel
                        _ = D.value qo ba := by rw [double_zero,double_zero,add_zero,add_zero]]
                    at this
                · rwa [hrep,show D.value mo true + D.value qo ba + D.value mo true =
                    D.value qo ba by
                      calc D.value mo true + D.value qo ba + D.value mo true
                          = D.value qo ba + (D.value mo true + D.value mo true) := by abel
                        _ = D.value qo ba := by rw [double_zero,add_zero]] at he'
            · rw [hwit] at hw'
              exact absurd hw' (Finset.notMem_empty _)
            · exact ⟨c,hc,hcm⟩
        have h2 := Finset.single_le_sum (f := fun c => ind ((D.mark j + c ∈
          D.LR (D.paperRule T) x s (D.ht j) ∧ D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
            ¬W x s)) (fun c _ => ind_nonneg _) hc
        have h3 : ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬W x s) = 1 := by
          simp [ind,hO,hmj',hw]
        have : ind (W x s) = 0 := by simp [ind,hw]
        linarith only [h1,h2,h3,this]
      · rw [show ind (D.ExclAt (D.paperRule T) x s j b) = 0 by simp [ind,hE]]
        linarith only [hnn,ind_nonneg (W x s)]
  have he : D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) ≤
      D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool, ind (W x s) +
        ∑ c ∈ T.opp j b, miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬W x s)) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    rw [← mul_sum,sum_comm,← mul_add,← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hunion x s) (miss_bounds _ x).1
  rw [D.E_add,D.E_sum] at he
  have hw7 := D.witness_designR hh complete bu ba hmq hjm hjq
  have hsumopp : ∑ c ∈ T.opp j b, D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬W x s)) ≤ 3 * samples J / 64 := by
    have h1 : ∑ c ∈ T.opp j b, D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬W x s)) ≤
        ∑ c ∈ T.opp j b, 3 * samples J / 128 :=
      Finset.sum_le_sum (fun c hc => by have := hcost c hc; linarith only [this])
    rw [Finset.sum_const,nsmul_eq_mul] at h1
    have h3 : ((T.opp j b).card : ℝ) ≤ 2 := by exact_mod_cast T.opp_two j b
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ 3 * samples J / 128)
    linarith only [h1,h4]
  rw [D.picked_exclR _ hh complete j b]
  have hdiv : D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) / (2 * samples J) ≤ 17/128 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [he,hw7,hsumopp]
  linarith only [hdiv]

/-- `AcceptBound` for a singly represented mark whose opposite tests all lie above
`m = top(h_j)` (Draft 8395–8400): each costs `3/64` outside the witness designations. -/
theorem accept_single_highP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qo : J}
    {bu ba : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    (hhigh : ∀ c ∈ T.opp j b, ∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) :
    15/128 ≤ D.pickedR (D.paperRule T) j b := by
  have hbq : D.Below (D.ht mo) (D.value qo ba) := fun t ht => (D.top qo ba).1 t (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hrep]
    constructor
    · intro t ht
      rw [map_add,(D.top mo bu).1 t ht,hbq t (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  refine D.accept_singleP hh complete T Δ hopp j b hqm hrep hwit hexcl (fun c hc => ?_)
  obtain ⟨t,e,hmt,htj,rfl⟩ := hhigh c hc
  have hmq : mo ≠ qo := fun h => by rw [h] at hqm; exact lt_irrefl _ hqm
  -- choose a witness whose index is not the top of `z = h_j + h_t`
  by_cases hz : D.Top (D.ht mo) (D.mark j + D.mark t)
  · have hb := D.high_opp_saveR (D.paperRule T) hh complete (so := qo) htop hmt htj e ba
      (fun h => by rw [h] at hqm; omega)
      (fun l hl h => hmq (by rw [h]; exact D.inj (D.unique_top hz hl)))
    have hmono : D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) ≤
        D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + D.value t e ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
            ¬(x (D.mark qo) = 0 ∧ s qo = ba))) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
        ind_imp fun h => ⟨h.1,fun h' => h.2 (Or.inr h')⟩) (miss_bounds _ x).1
    linarith only [hb,hmono]
  · have hb := D.high_opp_saveR (D.paperRule T) hh complete (so := mo) htop hmt htj e bu
      (fun h => by rw [h] at hmt; exact lt_irrefl _ hmt)
      (fun l hl h => by rw [← h] at hl; exact hz hl)
    have hmono : D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) ≤
        D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + D.value t e ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
            ¬(x (D.mark mo) = 0 ∧ s mo = bu))) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
        ind_imp fun h => ⟨h.1,fun h' => h.2 (Or.inl h')⟩) (miss_bounds _ x).1
    linarith only [hb,hmono]

end System
end Reservations.Selection
