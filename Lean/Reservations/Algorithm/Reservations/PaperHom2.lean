import Reservations.PaperHom

/-!
# sig:hom, part 2: the remaining single-mark tests with the extra equation

With `[d]_x = 1` each remaining test needs only `1/16` (Draft 8389–8394), and the basic
estimate with one homogeneous halving gives it:

* `save_homP`: `E[(1 - miss_d) miss_j miss_a miss_b] ≤ 1/16` for independent `h_j, h_a, h_b`.
* `low_opp_homR` (`t < m`, any `Z ≠ 0`, including the special test `Z = A'`): `S_{u'} F(Z)`
  with the basic estimate at the top of `Z`.
* `partner_rep_homR` (`t = m`, `c = u'`, `h_m + A` represented, hence in `H⁺`):
  (sig:product) gives `S_{o₁} S_{o₂}`.
* `accept_single_hom_repP`: `E(F(p) | [d]_x = 1) ≥ 3/32` for a single mark whose opposite tests
  are high, witness-forcing, low, or the partner `u'` with `h_m + A` represented. The partner
  with `h_m + A` unrepresented needs claim 3 in estimate form (not done here).
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)
variable [Fintype J]

theorem save_homP (hh : D.Distinct) (complete : D.Coordinates) {j a b : J}
    (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) (hx : D.mark b ≠ D.mark j + D.mark a)
    {d : A} (hd : D.Below D.n d) {f : Mask A → ℝ}
    (hf : ∀ x, f x ≤ samples J / 4 * (miss (D.mark j) x * miss (D.mark a) x * miss (D.mark b) x) -
      samples J / 4 * (miss (D.mark j) x * miss (D.mark a) x * miss (D.mark b) x * miss d x)) :
    64 * D.E 0 f ≤ samples J := by
  have he := D.ev_mono 0 (fun _ => fair) D.n hf
  change D.E 0 f ≤ D.E 0 (fun x => samples J / 4 * (miss (D.mark j) x * miss (D.mark a) x *
    miss (D.mark b) x) - samples J / 4 * (miss (D.mark j) x * miss (D.mark a) x *
      miss (D.mark b) x * miss d x)) at he
  rw [D.E_sub,D.E_mul,D.E_mul,D.fair_three hh complete hja hjb hab hx] at he
  have h1 := D.E_halving_three complete (D.mark_below j) (D.mark_below a) (D.mark_below b) hd
  rw [D.fair_three hh complete hja hjb hab hx] at h1
  have hS := samples_pos (J := J)
  nlinarith

/-- A test below `m` with the extra equation: conditional cost at most `1/16`. -/
theorem low_opp_homR (hh : D.Distinct) (complete : D.Coordinates) {j mo qo t : J}
    {bu ba e : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (htm : D.ht t < D.ht mo) (hZ0 : D.mark mo + D.value qo ba + D.value t e ≠ 0)
    {d : A} (hd : D.Below D.n d) :
    64 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧ D.mark j ∉ D.LR ok x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))))) ≤
      samples J := by
  have hS := samples_pos (J := J)
  have hbq : D.Below (D.ht mo) (D.value qo ba) := fun l hl => (D.top qo ba).1 l (by omega)
  have hbt : D.Below (D.ht mo) (D.value t e) := fun l hl => (D.top t e).1 l (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hrep]
    constructor
    · intro l hl
      rw [map_add,(D.top mo bu).1 l hl,hbq l (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hmj : D.ht mo < D.ht j := D.lower_top htop (D.mark_lower j)
  have hjm : j ≠ mo := fun h => by rw [h] at hmj; exact lt_irrefl _ hmj
  have hw : D.Top (D.ht mo) (D.mark j + D.value t e) := by
    constructor
    · intro l hl
      rw [map_add,htop.1 l hl,hbt l (by omega),add_zero]
    · rw [map_add,htop.2,hbt _ le_rfl,add_zero]
  set Z := D.mark mo + D.value qo ba + D.value t e with hZdef
  have hZb : D.Below (D.ht mo) Z := D.below_add (D.below_add (D.mark_lower mo) hbq) hbt
  have hwZ : D.mark j + D.value t e + D.value mo (!bu) = Z := by
    rw [hrep,hZdef,← D.partner mo bu]
    abel
  have hstep : ∀ x s, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
      miss (D.mark mo) x * (ind (s mo = !bu) * ind (D.FallsR ok x s Z)) := by
    intro x s
    by_cases h : (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))
    · obtain ⟨⟨h1,-⟩,hW⟩ := h
      obtain ⟨hal,hmem⟩ := (D.entryR ok x s mo hw).mp (D.LR_mono ok x s (D.bound j).le h1)
      have hsm : s mo = !bu := bool_neP fun h' => hW (Or.inl ⟨hal.1,h'⟩)
      rw [hsm,hwZ] at hmem
      have hFZ : D.FallsR ok x s Z := (D.stableR ok x s hZb (D.bound mo).le).mpr hmem
      exact (ind_le_one _).trans (le_of_eq (by simp [ind,miss,hal.1,hsm,hFZ]))
    · rw [ind_zeroP h]
      exact mul_nonneg (miss_bounds _ x).1 (mul_nonneg (ind_nonneg _) (ind_nonneg _))
  have hsum : ∀ x, ∑ s : J → Bool, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
      miss (D.mark mo) x * (D.massR ok x Z / 2) := by
    intro x
    refine (sum_le_sum fun s _ => hstep x s).trans (le_of_eq ?_)
    rw [← mul_sum,coin_avgP mo (!bu) (fun s => ind (D.FallsR ok x s Z))
      (fun s => by simp only [D.flip_lowerR ok x s mo hZb])]
    rfl
  obtain ⟨l,hl⟩ := complete Z hZ0
  have hlm : l < D.ht mo := D.lower_top hl hZb
  cases ho : D.owner l with
  | none =>
    have hzero : ∀ x, (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) ≤ 0 := by
      intro x
      have h2 := hsum x
      rw [D.massR_zero_of_unowned ok hl ho x,zero_div,mul_zero] at h2
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [(miss_bounds d x).2])
        (mul_nonpos_of_nonneg_of_nonpos (miss_bounds _ x).1 h2)
    have he := D.ev_mono 0 (fun _ => fair) D.n hzero
    change D.E 0 _ ≤ D.E 0 (fun _ => (0:ℝ)) at he
    rw [D.E_const] at he
    linarith only [he,hS]
  | some ll =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hjl : j ≠ ll := fun h => by rw [h] at hmj; omega
    have hml : mo ≠ ll := fun h => by rw [h] at hlm; exact lt_irrefl _ hlm
    have hx : D.mark ll ≠ D.mark j + D.mark mo :=
      D.ne_sum_top htop (D.mark_lower mo) (fun l' hl' => D.mark_lower ll l' (by omega))
    refine D.save_homP hh complete hjm hjl hml hx hd (fun x => ?_)
    have h2 := D.mass_capR ok x ll hl
    have md := miss_bounds d x
    have mj := (miss_bounds (D.mark j) x).1
    have mm := (miss_bounds (D.mark mo) x).1
    have h3 : ∑ s : J → Bool, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
        D.mark j ∉ D.LR ok x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
        miss (D.mark mo) x * (miss (D.mark ll) x * samples J / 4) := by
      refine (hsum x).trans ?_
      apply mul_le_mul_of_nonneg_left _ mm
      linarith only [h2]
    have h4 := mul_le_mul_of_nonneg_left h3
      (mul_nonneg (by linarith only [md.2] : (0:ℝ) ≤ 1 - miss d x) mj)
    linarith only [h4]

/-- The partner test `c = u'` at `t = m` with `h_m + A` represented (in `H⁺`), with the extra
equation: conditional cost at most `1/16`. -/
theorem partner_rep_homR (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j mo qo o1 o2 : J}
    {bu ba c1 c2 : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark j = D.value mo bu + D.value qo ba) (h12 : D.ht o2 < D.ht o1)
    (hw : D.mark j + D.value mo (!bu) = D.value o1 c1 + D.value o2 c2)
    (hH : D.value o1 c1 + D.value o2 c2 ∈ Δ.H) {d : A} (hd : D.Below D.n d) :
    64 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value mo (!bu) ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))))) ≤
      samples J := by
  have hbq : D.Below (D.ht mo) (D.value qo ba) := fun l hl => (D.top qo ba).1 l (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hrep]
    constructor
    · intro l hl
      rw [map_add,(D.top mo bu).1 l hl,hbq l (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hmj : D.ht mo < D.ht j := D.lower_top htop (D.mark_lower j)
  have hww : D.mark j + D.value mo (!bu) = D.mark mo + D.value qo ba := by
    rw [hrep,← D.partner mo bu]
    abel
  have hwb : D.Below (D.ht mo) (D.value o1 c1 + D.value o2 c2) := by
    rw [← hw,hww]
    exact D.below_add (D.mark_lower mo) hbq
  have h1t : D.Top (D.ht o1) (D.value o1 c1 + D.value o2 c2) := by
    constructor
    · intro l hl
      rw [map_add,(D.top o1 c1).1 l hl,(D.top o2 c2).1 l (by omega),add_zero]
    · rw [map_add,(D.top o1 c1).2,(D.top o2 c2).1 _ (by omega),add_zero]
  have h1m : D.ht o1 < D.ht mo := D.lower_top h1t hwb
  have hj1 : j ≠ o1 := fun h => by rw [h] at hmj; omega
  have hj2 : j ≠ o2 := fun h => by rw [h] at hmj; omega
  have h12' : o1 ≠ o2 := fun h => by rw [h] at h12; exact lt_irrefl _ h12
  have hpt : ∀ x s, ind ((D.mark j + D.value mo (!bu) ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
      D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) ≤
      miss (D.mark o1) x * miss (D.mark o2) x * (ind (s o1 = c1) * ind (s o2 = c2)) := by
    intro x s
    by_cases h : (D.mark j + D.value mo (!bu) ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
      D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))
    · obtain ⟨⟨h1,-⟩,-⟩ := h
      have hF : D.FallsR (D.paperRule T) x s (D.value o1 c1 + D.value o2 c2) := by
        rw [← hw]
        exact D.LR_mono _ x s (D.bound j).le h1
      obtain ⟨hF1,hF2⟩ := (D.productM x s Δ T hopp c1 c2 h12 hH).mp hF
      obtain ⟨a1,a2⟩ := D.falls_designP _ hF1
      obtain ⟨b1,b2⟩ := D.falls_designP _ hF2
      exact (ind_le_one _).trans (le_of_eq (by simp [ind,miss,a1,a2,b1,b2]))
    · rw [ind_zeroP h]
      exact mul_nonneg (mul_nonneg (miss_bounds _ x).1 (miss_bounds _ x).1)
        (mul_nonneg (ind_nonneg _) (ind_nonneg _))
  refine D.save_homP hh complete hj1 hj2 h12'
    (D.ne_sum_top htop (fun l hl => D.mark_lower o1 l (by omega))
      (fun l hl => D.mark_lower o2 l (by omega))) hd (fun x => ?_)
  have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hpt x s
  rw [← mul_sum,coin_quarterP h12'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1
    (mul_nonneg (by linarith only [(miss_bounds d x).2] : (0:ℝ) ≤ 1 - miss d x)
      (miss_bounds (D.mark j) x).1)
  linarith only [h2]

/-- (sig:hom) for single marks: `E(F(p) | [d]_x = 1) ≥ 3/32` when every opposite test is high,
witness-forcing, below `m`, or the partner `u'` with `h_m + A` represented. -/
theorem accept_single_hom_repP (hh : D.Distinct) (complete : D.Coordinates)
    (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J)
    (b : Bool) {mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark j = D.value mo bu + D.value qo ba) (hsingle : ¬D.Double j)
    (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    (hadj : D.Represented (D.mark mo + D.value qo ba) → D.mark mo + D.value qo ba ∈ Δ.H)
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j)
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qo ba) ∨
      (c = D.value mo (!bu) ∧ D.Represented (D.mark mo + D.value qo ba)) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e)) :
    3 * samples J ≤
      64 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
  have hbq : D.Below (D.ht mo) (D.value qo ba) := fun t ht => (D.top qo ba).1 t (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hrep]
    constructor
    · intro t ht
      rw [map_add,(D.top mo bu).1 t ht,hbq t (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hww : D.mark j + D.value mo (!bu) = D.mark mo + D.value qo ba := by
    rw [hrep,← D.partner mo bu]
    abel
  refine D.accept_single_homP hh complete T Δ hopp j b hqm hrep hwit hexcl hd hd0 hdj
    fun c hc => ?_
  rcases hcases c hc with ⟨t,e,hmt,htj,rfl⟩|hw|⟨rfl,hrp⟩|⟨t,e,htm,rfl⟩
  · exact D.high_opp_homR _ hh complete htop hmt htj e hd _
  · have hzero : ∀ x, (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) = 0 := by
      intro x
      rw [sum_eq_zero (fun s _ => ind_zeroP (D.opp_witness_zeroR _ x s hw)),mul_zero,mul_zero]
    simp only [hzero,D.E_const]
    linarith only [samples_pos (J := J)]
  · have hH := hadj hrp
    obtain ⟨o1,o2,c1,c2,h12,hwr⟩ := hrp
    rw [hwr] at hH
    exact D.partner_rep_homR hh complete T Δ hopp hqm hrep h12 (hww.trans hwr) hH hd
  · exact D.low_opp_homR _ hh complete hqm hrep htm
      (D.single_Z_ne_zero hqm hrep hsingle htm) hd

end System
end Reservations.Selection
