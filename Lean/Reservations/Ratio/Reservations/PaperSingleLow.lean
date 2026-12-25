import Reservations.PaperSingle

/-!
# sig:accept, part 3: opposite tests at or below `m` for a single mark

Single mark `h_j = u + A`, with `u = v_mo(bu)` at `m = ht mo` and `A = v_qo(ba)` at `q = ht qo`,
`q < m`. The witness designation event is
`W = S_u ∨ S_A`, where `S_u = (I_mo = 1 ∧ s mo = bu)` and `S_A = (I_qo = 1 ∧ s qo = ba)`.
An opposite test `c` is the event `h_j + c ∈ L, h_j ∉ L`, outside `W`. Costs are in the units of
`accept_singleP` (`128 * cost ≤ 3 * samples` is a conditional `3/64`).

* `opp_witness_zeroR`: a test whose translate is a witness (`c = u` at `t = m`, `c = A` at
  `t = q`) costs nothing outside `W` (Draft 8373: tests forcing witnesses are covered).
* `opp_partnerP`: `c = u'` at `t = m`. The translate `h_m + A` is a represented row of `H⁺`
  (the adjoin rule of the descending pass, Draft 8093–8095). By (sig:product) it costs
  `1/16`, with the saving `1 - S_u` (Draft 8400–8403).
* `opp_lowR`: `t < m` with `Z = h_m + A + c ≠ 0` not the special slot `A'`. Collapse needs
  `S_{u'} F(Z)` (Draft 8404–8409). If `top Z ≠ q`, the saving `1 - S_A` gives `3/64`. If
  `top Z = q`, the recursion `S_{u'} S_{A'} F(Z + A')` gives `1/32`.
* `accept_single_casesP`: `AcceptBound` for every single mark whose opposite tests fall in these
  cases or lie above `m`.

Not covered: the special test `Z = A'` (Draft 8410–8412, 8423–8434), the case `Z = 0` that the
draft excludes without proof at 8404–8409, and an unrepresented `h_m + A` at `t = m`.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

variable [Fintype J]

/-- Averaging a fair designation coin against a function that does not see it. -/
theorem coin_avgP (j : J) (b : Bool) (G : (J → Bool) → ℝ) (hG : ∀ s, G (flip j s) = G s) :
    ∑ s : J → Bool, ind (s j = b) * G s = (∑ s : J → Bool, G s) / 2 := by
  have hflip := (flipEquiv j).sum_comp (fun s => ind (s j = b) * G s)
  change (∑ s, ind ((flip j s) j = b) * G (flip j s)) = _ at hflip
  have hft : ∀ s, (flip j s) j = !(s j) := fun s => by simp [flip]
  simp only [hG,hft] at hflip
  have hone : ∀ s : J → Bool, ind (s j = b) + ind ((!s j) = b) = 1 := fun s => by
    cases h : s j <;> cases b <;> simp [ind]
  have h2 : 2 * ∑ s : J → Bool, ind (s j = b) * G s = ∑ s : J → Bool, G s := by
    rw [two_mul]
    nth_rewrite 2 [← hflip]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← add_mul,hone s,one_mul]
  linarith only [h2]

/-- Pairing at the owner of the top of `Z`, against a nonnegative factor that does not see
its coin: the basic estimate `I_l / 2`. -/
theorem pair_avgP (x : Mask A) (ll : J) {Z : A} (hZ : D.Top (D.ht ll) Z)
    (K : (J → Bool) → ℝ) (hK0 : ∀ s, 0 ≤ K s) (hK : ∀ s, K (flip ll s) = K s) :
    ∑ s : J → Bool, ind (D.FallsR ok x s Z) * K s ≤
      miss (D.mark ll) x * (∑ s : J → Bool, K s) / 2 := by
  have hflip := (flipEquiv ll).sum_comp (fun s => ind (D.FallsR ok x s Z) * K s)
  change (∑ s, ind (D.FallsR ok x (flip ll s) Z) * K (flip ll s)) = _ at hflip
  simp only [hK] at hflip
  have h2 : 2 * ∑ s : J → Bool, ind (D.FallsR ok x s Z) * K s =
      ∑ s : J → Bool, (ind (D.FallsR ok x s Z) + ind (D.FallsR ok x (flip ll s) Z)) * K s := by
    rw [two_mul]
    nth_rewrite 2 [← hflip]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ => by ring
  have h3 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) =>
    mul_le_mul_of_nonneg_right (D.pair_capR ok x s ll hZ) (hK0 s)
  rw [← mul_sum] at h3
  have : ind (x (D.mark ll) = 0) = miss (D.mark ll) x := rfl
  rw [this] at h3
  linarith only [h2,h3]

omit [Fintype J] in
/-- A test whose translate is a witness is covered by the witness designation event. -/
theorem opp_witness_zeroR {j mo qo : J} {bu ba : Bool} (x : Mask A) (s : J → Bool) {c : A}
    (hc : D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qo ba) :
    ¬((D.mark j + c ∈ D.LR ok x s (D.ht j) ∧ D.mark j ∉ D.LR ok x s (D.ht j)) ∧
      ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) := by
  rintro ⟨⟨h1,-⟩,hW⟩
  apply hW
  rcases hc with h|h
  · rw [h] at h1
    have hF := (D.slotR_iff ok x s mo bu).mp (D.LR_mono ok x s (D.bound j).le h1)
    exact Or.inl ⟨hF.1.1,hF.2⟩
  · rw [h] at h1
    have hF := (D.slotR_iff ok x s qo ba).mp (D.LR_mono ok x s (D.bound j).le h1)
    exact Or.inr ⟨hF.1.1,hF.2⟩

/-- The common conditional-mean step: `E[miss_j miss_a miss_b (1 - miss_c / 2)] ≤ 3/64` for
independent `h_j, h_a, h_b`, in units of `samples / 4`. -/
theorem save_three (hh : D.Distinct) (complete : D.Coordinates) {j a b c : J}
    (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) (hx : D.mark b ≠ D.mark j + D.mark a)
    {f : Mask A → ℝ}
    (hf : ∀ x, f x ≤ samples J / 4 * (miss (D.mark j) x * miss (D.mark a) x * miss (D.mark b) x) -
      samples J / 8 * (miss (D.mark j) x * miss (D.mark a) x * miss (D.mark b) x *
        miss (D.mark c) x)) :
    128 * D.E 0 f ≤ 3 * samples J := by
  have he := D.ev_mono 0 (fun _ => fair) D.n hf
  change D.E 0 f ≤ D.E 0 (fun x => samples J / 4 * (miss (D.mark j) x * miss (D.mark a) x *
    miss (D.mark b) x) - samples J / 8 * (miss (D.mark j) x * miss (D.mark a) x *
      miss (D.mark b) x * miss (D.mark c) x)) at he
  rw [D.E_sub,D.E_mul,D.E_mul,D.fair_three hh complete hja hjb hab hx] at he
  have hh4 := D.E_halving_three complete (D.mark_below j) (D.mark_below a) (D.mark_below b)
    (D.mark_below c)
  rw [D.fair_three hh complete hja hjb hab hx] at hh4
  have hS := samples_pos (J := J)
  nlinarith

omit [Fintype J] in
theorem ne_sum_top {k : ℕ} {a b c : A} (ha : D.Top k a) (hb : D.Below k b) (hc : D.Below k c) :
    c ≠ a + b := by
  intro h
  have h1 := congrArg (D.test k) h
  rw [map_add,ha.2,hb k le_rfl,hc k le_rfl,add_zero] at h1
  exact zero_ne_one h1

omit [Fintype J] in
theorem ind_not_design (x : Mask A) (s : J → Bool) (k : J) (b : Bool) :
    ind (¬(x (D.mark k) = 0 ∧ s k = b)) = 1 - miss (D.mark k) x * ind (s k = b) := by
  by_cases h1 : x (D.mark k) = 0 <;> by_cases h2 : s k = b <;> simp [ind,miss,h1,h2]

omit [Fintype J] in
theorem ind_zeroP {P : Prop} (h : ¬P) : ind P = 0 := ite_eq_right_iff.mpr fun hp => absurd hp h

/-- An opposite test above `m` outside the witness designations: `3/64`
(`high_opp_saveR` with a witness whose index is not `top(z)`). -/
theorem opp_highR (hh : D.Distinct) (complete : D.Coordinates) {j mo qo t : J}
    {bu ba e : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hmt : D.ht mo < D.ht t) (htj : D.ht t < D.ht j) :
    128 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧ D.mark j ∉ D.LR ok x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) ≤
      3 * samples J := by
  have hbq : D.Below (D.ht mo) (D.value qo ba) := fun t ht => (D.top qo ba).1 t (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hrep]
    constructor
    · intro t ht
      rw [map_add,(D.top mo bu).1 t ht,hbq t (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hmq : mo ≠ qo := fun h => by rw [h] at hqm; exact lt_irrefl _ hqm
  by_cases hz : D.Top (D.ht mo) (D.mark j + D.mark t)
  · have hb := D.high_opp_saveR ok hh complete (so := qo) htop hmt htj e ba
      (fun h => by rw [h] at hqm; omega)
      (fun l hl h => hmq (by rw [h]; exact D.inj (D.unique_top hz hl)))
    have hmono := D.ev_mono 0 (fun _ => fair) D.n (f := fun x => miss (D.mark j) x *
        ∑ s : J → Bool, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))))
      (g := fun x => miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬(x (D.mark qo) = 0 ∧ s qo = ba)))
      (fun x => mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
        ind_imp fun h => ⟨h.1,fun h' => h.2 (Or.inr h')⟩) (miss_bounds _ x).1)
    change D.E 0 _ ≤ D.E 0 _ at hmono
    linarith only [hb,hmono]
  · have hb := D.high_opp_saveR ok hh complete (so := mo) htop hmt htj e bu
      (fun h => by rw [h] at hmt; exact lt_irrefl _ hmt)
      (fun l hl h => by rw [← h] at hl; exact hz hl)
    have hmono := D.ev_mono 0 (fun _ => fair) D.n (f := fun x => miss (D.mark j) x *
        ∑ s : J → Bool, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))))
      (g := fun x => miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬(x (D.mark mo) = 0 ∧ s mo = bu)))
      (fun x => mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
        ind_imp fun h => ⟨h.1,fun h' => h.2 (Or.inl h')⟩) (miss_bounds _ x).1)
    change D.E 0 _ ≤ D.E 0 _ at hmono
    linarith only [hb,hmono]

/-- `t < m`, non-special (Draft 8404–8409). -/
theorem opp_lowR (hh : D.Distinct) (complete : D.Coordinates) {j mo qo t : J}
    {bu ba e : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (htm : D.ht t < D.ht mo)
    (hZ0 : D.mark mo + D.value qo ba + D.value t e ≠ 0)
    (hZs : D.mark mo + D.value qo ba + D.value t e ≠ D.value qo (!ba)) :
    128 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧ D.mark j ∉ D.LR ok x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) ≤
      3 * samples J := by
  have hS := samples_pos (J := J)
  have hbq : D.Below (D.ht mo) (D.value qo ba) := fun t ht => (D.top qo ba).1 t (by omega)
  have hbt : D.Below (D.ht mo) (D.value t e) := fun l hl => (D.top t e).1 l (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hrep]
    constructor
    · intro t ht
      rw [map_add,(D.top mo bu).1 t ht,hbq t (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hmj : D.ht mo < D.ht j := D.lower_top htop (D.mark_lower j)
  have hjm : j ≠ mo := fun h => by rw [h] at hmj; exact lt_irrefl _ hmj
  have hjq : j ≠ qo := fun h => by rw [h] at hmj; omega
  have hmq : mo ≠ qo := fun h => by rw [h] at hqm; exact lt_irrefl _ hqm
  have hw : D.Top (D.ht mo) (D.mark j + D.value t e) := by
    constructor
    · intro l hl
      rw [map_add,htop.1 l hl,hbt l (by omega),add_zero]
    · rw [map_add,htop.2,hbt _ le_rfl,add_zero]
  set Z := D.mark mo + D.value qo ba + D.value t e with hZdef
  have hZb : D.Below (D.ht mo) Z :=
    D.below_add (D.below_add (D.mark_lower mo) hbq) hbt
  have hwZ : D.mark j + D.value t e + D.value mo (!bu) = Z := by
    rw [hrep,hZdef,← D.partner mo bu]
    abel
  -- step 1: collapse needs `S_{u'}` and `F Z`
  have hstep : ∀ x s, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
      miss (D.mark mo) x * (ind (s mo = !bu) *
        ind (D.FallsR ok x s Z ∧ ¬(x (D.mark qo) = 0 ∧ s qo = ba))) := by
    intro x s
    by_cases h : (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))
    · obtain ⟨⟨h1,-⟩,hW⟩ := h
      obtain ⟨hal,hmem⟩ := (D.entryR ok x s mo hw).mp (D.LR_mono ok x s (D.bound j).le h1)
      have hsm : s mo = !bu := by
        by_contra hne
        have h' : s mo = bu := by cases h : s mo <;> cases bu <;> simp_all
        exact hW (Or.inl ⟨hal.1,h'⟩)
      rw [hsm,hwZ] at hmem
      have hFZ : D.FallsR ok x s Z := (D.stableR ok x s hZb (D.bound mo).le).mpr hmem
      have hnA : ¬(x (D.mark qo) = 0 ∧ s qo = ba) := fun h' => hW (Or.inr h')
      refine (ind_le_one _).trans (le_of_eq ?_)
      simp [ind,miss,hal.1,hsm,hFZ,hnA]
    · rw [ind_zeroP h]
      exact mul_nonneg (miss_bounds _ x).1 (mul_nonneg (ind_nonneg _) (ind_nonneg _))
  have hflipZ : ∀ x s (k : J), D.ht mo ≤ D.ht k →
      ind (D.FallsR ok x (flip k s) Z) = ind (D.FallsR ok x s Z) := fun x s k hk => by
    rw [D.flip_lowerR ok x s k (fun l hl => hZb l (by omega))]
  obtain ⟨l,hl⟩ := complete Z hZ0
  have hlm : l < D.ht mo := D.lower_top hl hZb
  by_cases hlq : l = D.ht qo
  · -- `top Z = q`: recurse at `q`
    subst hlq
    have hZA : D.Below (D.ht qo) (Z + D.value qo (!ba)) := D.translate qo hl (!ba)
    have hZA0 : Z + D.value qo (!ba) ≠ 0 := by
      intro h0
      apply hZs
      calc Z = Z + D.value qo (!ba) + D.value qo (!ba) := by rw [add_assoc,double_zero,add_zero]
        _ = D.value qo (!ba) := by rw [h0,zero_add]
    have hq : ∀ x s, ind (D.FallsR ok x s Z ∧ ¬(x (D.mark qo) = 0 ∧ s qo = ba)) ≤
        miss (D.mark qo) x * (ind (s qo = !ba) * ind (D.FallsR ok x s (Z + D.value qo (!ba)))) := by
      intro x s
      by_cases h : D.FallsR ok x s Z ∧ ¬(x (D.mark qo) = 0 ∧ s qo = ba)
      · obtain ⟨hF,hnA⟩ := h
        obtain ⟨hal,hmem⟩ := (D.entryR ok x s qo hl).mp hF
        have hsq : s qo = !ba := by
          by_contra hne
          have h' : s qo = ba := by cases h : s qo <;> cases ba <;> simp_all
          exact hnA ⟨hal.1,h'⟩
        rw [hsq] at hmem
        have hF2 : D.FallsR ok x s (Z + D.value qo (!ba)) :=
          (D.stableR ok x s hZA (D.bound qo).le).mpr hmem
        refine (ind_le_one _).trans (le_of_eq ?_)
        simp [ind,miss,hal.1,hsq,hF2]
      · rw [ind_zeroP h]
        exact mul_nonneg (miss_bounds _ x).1 (mul_nonneg (ind_nonneg _) (ind_nonneg _))
    have hpt : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧ D.mark j ∉ D.LR ok x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
        samples J / 8 * (miss (D.mark j) x * miss (D.mark mo) x * miss (D.mark qo) x) := by
      intro x
      have h1 : ∑ s : J → Bool,
          ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧ D.mark j ∉ D.LR ok x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
          ∑ s : J → Bool, miss (D.mark mo) x * (ind (s mo = !bu) * (miss (D.mark qo) x *
            (ind (s qo = !ba) * ind (D.FallsR ok x s (Z + D.value qo (!ba)))))) :=
        sum_le_sum fun s _ => (hstep x s).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hq x s) (ind_nonneg _)) (miss_bounds _ x).1)
      have h2 : ∑ s : J → Bool, miss (D.mark mo) x * (ind (s mo = !bu) * (miss (D.mark qo) x *
            (ind (s qo = !ba) * ind (D.FallsR ok x s (Z + D.value qo (!ba)))))) =
          miss (D.mark mo) x * miss (D.mark qo) x *
            (D.massR ok x (Z + D.value qo (!ba)) / 4) := by
        have e1 : ∀ s : J → Bool, miss (D.mark mo) x * (ind (s mo = !bu) * (miss (D.mark qo) x *
            (ind (s qo = !ba) * ind (D.FallsR ok x s (Z + D.value qo (!ba)))))) =
            miss (D.mark mo) x * miss (D.mark qo) x * (ind (s mo = !bu) *
              (ind (s qo = !ba) * ind (D.FallsR ok x s (Z + D.value qo (!ba))))) := fun s => by ring
        rw [sum_congr rfl fun s _ => e1 s,← mul_sum]
        rw [coin_avgP mo (!bu) _ (fun s => by
          rw [show (flip mo s) qo = s qo by simp [flip,hmq.symm],
            D.flip_lowerR ok x s mo (fun l' hl' => hZA l' (by omega))])]
        rw [coin_avgP qo (!ba) _ (fun s => by
          rw [D.flip_lowerR ok x s qo hZA])]
        unfold massR
        ring
      have hm2 : D.massR ok x (Z + D.value qo (!ba)) ≤ samples J / 2 := by
        obtain ⟨l',hl'⟩ := complete _ hZA0
        cases ho' : D.owner l' with
        | none =>
          rw [D.massR_zero_of_unowned ok hl' ho' x]
          linarith only [hS]
        | some ll' =>
          obtain rfl := (D.owner_eq _ _).mp ho'
          have := D.mass_capR ok x ll' hl'
          have := (miss_bounds (D.mark ll') x).2
          nlinarith
      have mm := mul_nonneg (miss_bounds (D.mark mo) x).1 (miss_bounds (D.mark qo) x).1
      have mj := (miss_bounds (D.mark j) x).1
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 mj
      have h4 : miss (D.mark mo) x * miss (D.mark qo) x * (D.massR ok x (Z + D.value qo (!ba)) / 4)
          ≤ miss (D.mark mo) x * miss (D.mark qo) x * (samples J / 8) :=
        mul_le_mul_of_nonneg_left (by linarith only [hm2]) mm
      have h5 := mul_le_mul_of_nonneg_left h4 mj
      nlinarith
    have he := D.ev_mono 0 (fun _ => fair) D.n hpt
    change D.E 0 _ ≤ D.E 0 _ at he
    rw [D.E_mul,D.fair_three hh complete hjm hjq hmq
      (D.ne_sum_top htop (D.mark_lower mo) (fun l' hl' => D.mark_lower qo l' (by omega)))] at he
    linarith only [he,hS]
  · -- `top Z ≠ q`: the saving `1 - S_A`
    cases ho : D.owner l with
    | none =>
      have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧ D.mark j ∉ D.LR ok x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤ 0 := by
        intro x
        have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hstep x s
        have hz : ∀ s, ind (D.FallsR ok x s Z ∧ ¬(x (D.mark qo) = 0 ∧ s qo = ba)) = 0 :=
          fun s => by simp [ind,D.outsideR ok x s hl ho]
        simp only [hz,mul_zero,sum_const_zero] at h1
        exact mul_nonpos_of_nonneg_of_nonpos (miss_bounds _ x).1 h1
      have he := D.ev_mono 0 (fun _ => fair) D.n hzero
      change D.E 0 _ ≤ D.E 0 (fun _ => (0:ℝ)) at he
      rw [D.E_const] at he
      linarith only [he,hS]
    | some ll =>
      obtain rfl := (D.owner_eq _ _).mp ho
      have hllq : ll ≠ qo := fun h => hlq (by rw [h])
      have hllm : mo ≠ ll := fun h => by rw [h] at hlm; exact lt_irrefl _ hlm
      have hjl : j ≠ ll := fun h => by rw [h] at hmj; omega
      refine D.save_three hh complete hjm hjl hllm
        (D.ne_sum_top htop (D.mark_lower mo) (fun l' hl' => D.mark_lower ll l' (by omega)))
        (c := qo) (fun x => ?_)
      have h1 : ∑ s : J → Bool,
          ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧ D.mark j ∉ D.LR ok x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
          ∑ s : J → Bool, miss (D.mark mo) x * (ind (s mo = !bu) *
            (ind (D.FallsR ok x s Z) * (1 - miss (D.mark qo) x * ind (s qo = ba)))) :=
        sum_le_sum fun s _ => (hstep x s).trans (by
          rw [ind_and,D.ind_not_design])
      have h2 : ∑ s : J → Bool, miss (D.mark mo) x * (ind (s mo = !bu) *
            (ind (D.FallsR ok x s Z) * (1 - miss (D.mark qo) x * ind (s qo = ba)))) ≤
          miss (D.mark mo) x * (miss (D.mark ll) x *
            (samples J - miss (D.mark qo) x * (samples J / 2)) / 4) := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (miss_bounds _ x).1
        rw [coin_avgP mo (!bu) _ (fun s => by
          rw [hflipZ x s mo le_rfl,show (flip mo s) qo = s qo by simp [flip,hmq.symm]])]
        have hp := D.pair_avgP ok x ll hl (fun s => 1 - miss (D.mark qo) x * ind (s qo = ba))
          (fun s => by
            nlinarith [miss_bounds (D.mark qo) x,ind_nonneg (s qo = ba),ind_le_one (s qo = ba)])
          (fun s => by simp only [flip,hllq.symm,↓reduceIte])
        have hK : ∑ s : J → Bool, (1 - miss (D.mark qo) x * ind (s qo = ba)) =
            samples J - miss (D.mark qo) x * (samples J / 2) := by
          rw [sum_sub_distrib,← mul_sum,coin_halfP,sum_const,card_univ,nsmul_eq_mul,mul_one,
            samples]
        rw [hK] at hp
        linarith only [hp]
      have mj := (miss_bounds (D.mark j) x).1
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) mj
      nlinarith

/-- `t = m` with `c = u'`: the translate `h_m + A` is a represented row of `H⁺` (the adjoin
rule, Draft 8093–8095). By (sig:product) it costs `3/64` with the saving `1 - S_u`
(Draft 8400–8403). -/
theorem opp_partnerP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j mo qo o1 o2 : J}
    {bu ba c1 c2 : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark j = D.value mo bu + D.value qo ba) (h12 : D.ht o2 < D.ht o1)
    (hw : D.mark j + D.value mo (!bu) = D.value o1 c1 + D.value o2 c2)
    (hH : D.value o1 c1 + D.value o2 c2 ∈ Δ.H) :
    128 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value mo (!bu) ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) ≤
      3 * samples J := by
  have hbq : D.Below (D.ht mo) (D.value qo ba) := fun t ht => (D.top qo ba).1 t (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hrep]
    constructor
    · intro t ht
      rw [map_add,(D.top mo bu).1 t ht,hbq t (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hmj : D.ht mo < D.ht j := D.lower_top htop (D.mark_lower j)
  -- the translate lies below `m`
  have hwe : D.value o1 c1 + D.value o2 c2 = D.mark mo + D.value qo ba := by
    rw [← hw,hrep,← D.partner mo bu]
    abel
  have hwb : D.Below (D.ht mo) (D.value o1 c1 + D.value o2 c2) := by
    rw [hwe]
    exact D.below_add (D.mark_lower mo) hbq
  have hb2 : D.Below (D.ht o1) (D.value o2 c2) := fun t ht => (D.top o2 c2).1 t (by omega)
  have ht12 : D.Top (D.ht o1) (D.value o1 c1 + D.value o2 c2) := by
    constructor
    · intro t ht
      rw [map_add,(D.top o1 c1).1 t ht,hb2 t (by omega),zero_add]
    · rw [map_add,(D.top o1 c1).2,hb2 _ le_rfl,add_zero]
  have h1m : D.ht o1 < D.ht mo := D.lower_top ht12 hwb
  have hjo1 : j ≠ o1 := fun h => by rw [h] at hmj; omega
  have hjo2 : j ≠ o2 := fun h => by rw [h] at hmj; omega
  have ho12 : o1 ≠ o2 := fun h => by rw [h] at h12; exact lt_irrefl _ h12
  have hmo1 : o1 ≠ mo := fun h => by rw [h] at h1m; exact lt_irrefl _ h1m
  have hmo2 : o2 ≠ mo := fun h => by rw [h] at h12; omega
  refine D.save_three hh complete hjo1 hjo2 ho12
    (D.ne_sum_top htop (fun l hl => D.mark_lower o1 l (by omega))
      (fun l hl => D.mark_lower o2 l (by omega))) (c := mo) (fun x => ?_)
  have hpt : ∀ s, ind ((D.mark j + D.value mo (!bu) ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
      D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
      miss (D.mark o1) x * miss (D.mark o2) x *
        (ind (s o1 = c1) * ind (s o2 = c2) * (1 - miss (D.mark mo) x * ind (s mo = bu))) := by
    intro s
    rw [← D.ind_not_design]
    by_cases h : (D.mark j + D.value mo (!bu) ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
      D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))
    · obtain ⟨⟨h1,-⟩,hW⟩ := h
      rw [hw] at h1
      have hF := (D.productM x s Δ T hopp c1 c2 h12 hH).mp
        (D.LR_mono _ x s (D.bound j).le h1)
      rw [D.slotR_iff,D.slotR_iff] at hF
      have hnu : ¬(x (D.mark mo) = 0 ∧ s mo = bu) := fun h' => hW (Or.inl h')
      refine (ind_le_one _).trans (le_of_eq ?_)
      simp [ind,miss,hF.1.1.1,hF.1.2,hF.2.1.1,hF.2.2,hnu]
    · rw [ind_zeroP h]
      exact mul_nonneg (mul_nonneg (miss_bounds _ x).1 (miss_bounds _ x).1)
        (mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _))
  have hsum := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hpt s
  rw [← mul_sum] at hsum
  have hc : ∑ s : J → Bool, ind (s o1 = c1) * ind (s o2 = c2) *
      (1 - miss (D.mark mo) x * ind (s mo = bu)) =
      samples J / 4 - miss (D.mark mo) x * (samples J / 8) := by
    have e1 : ∀ s : J → Bool, ind (s o1 = c1) * ind (s o2 = c2) *
        (1 - miss (D.mark mo) x * ind (s mo = bu)) = ind (s o1 = c1) * ind (s o2 = c2) -
          miss (D.mark mo) x * (ind (s mo = bu) * (ind (s o1 = c1) * ind (s o2 = c2))) :=
      fun s => by ring
    rw [sum_congr rfl fun s _ => e1 s,sum_sub_distrib,← mul_sum,coin_quarterP ho12,
      coin_avgP mo bu _ (fun s => by
        simp only [flip,hmo1,hmo2,↓reduceIte])]
    rw [coin_quarterP ho12]
    ring
  rw [hc] at hsum
  have mj := (miss_bounds (D.mark j) x).1
  have h3 := mul_le_mul_of_nonneg_left hsum mj
  nlinarith

/-- `AcceptBound` for a single mark whose opposite tests each lie above `m`, force a witness,
are `u'` with a represented `h_m + A` in `H⁺` (adjoin rule), or lie below `m` with
`Z = h_m + A + c` neither `0` nor the special slot `A'`. -/
theorem accept_single_casesP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qo : J}
    {bu ba : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qo ba) ∨
      (c = D.value mo (!bu) ∧ ∃ o1 o2 c1 c2, D.ht o2 < D.ht o1 ∧
        D.mark j + D.value mo (!bu) = D.value o1 c1 + D.value o2 c2 ∧
        D.value o1 c1 + D.value o2 c2 ∈ Δ.H) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e ∧
        D.mark mo + D.value qo ba + D.value t e ≠ 0 ∧
        D.mark mo + D.value qo ba + D.value t e ≠ D.value qo (!ba))) :
    15/128 ≤ D.pickedR (D.paperRule T) j b := by
  refine D.accept_singleP hh complete T Δ hopp j b hqm hrep hwit hexcl (fun c hc => ?_)
  rcases hcases c hc with ⟨t,e,hmt,htj,rfl⟩|hw|⟨rfl,o1,o2,c1,c2,h12,hw,hH⟩|⟨t,e,htm,rfl,hZ0,hZs⟩
  · exact D.opp_highR _ hh complete hqm hrep hmt htj
  · have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) = 0 := by
      intro x
      rw [sum_eq_zero (fun s _ => ind_zeroP (D.opp_witness_zeroR _ x s hw)),mul_zero]
    simp only [hzero,D.E_const]
    linarith only [samples_pos (J := J)]
  · exact D.opp_partnerP hh complete T Δ hopp hqm hrep h12 hw hH
  · exact D.opp_lowR _ hh complete hqm hrep htm hZ0 hZs

end System
end Reservations.Selection
