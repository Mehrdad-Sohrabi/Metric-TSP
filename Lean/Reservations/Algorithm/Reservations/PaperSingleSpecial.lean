import Reservations.PaperSingleFull

/-!
# sig:accept, part 5: the special test `Z = A'` (Draft 8387–8389, 8400–8411)

`h_j = u + A` single, `u = v_mo(bu)` at `m`, `A = v_qo(ba)` at `q < m`. The **special test** is
the slot `b₀ = h_m + h_q` below `m`, the case `Z = h_m + A + b₀ = A'`. Outside
`W = S_u ∨ S_A` it costs `1/16`, more than the `3/64` budget of a test. The draft enlarges the
designation event to `W' = S_u ∨ S_A ∨ S_{u'} S_{A'}` (`SpecW`):

* `specW_sum`: at fixed mask `W'` has probability `(I_m + I_q)/2`, so it costs `1/2`
  conditionally (`specW_cost`), against `7/16` for `W`.
* `special_zeroP`: the special test needs `S_{u'} S_{A'}`, so it costs nothing outside `W'`.
* The other test costs at most `1/32` outside `W'` (Draft 8400–8411): `spec_highP` (`t > m`;
  the factor `1 - (I_m + I_q)/2` halves by homogeneity, and at `top(z) ∈ {m, q}` the other
  indicator must vanish), `spec_lowP` (`t < m`; `S_{u'}` forces `I_q = 0`), `spec_partnerP`
  (`t = m`, `c = u'`; `h_m + A = A' + b₀` is represented, hence in `H⁺`, so collapse needs
  `I_q = 1` and `W'` forces `I_m = 0`). Tests forcing a witness cost nothing.
* `accept_single_specialP`: `AcceptBound`, budget `1/2 + 0 + 1/32 = 17/32`.
* `accept_single_allP`: with `accept_single_fullP`, `AcceptBound ≥ 15/128` for **every single
  mark** whose opposite tests have the shapes of Draft 8366–8389.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

/-- The designation event of a special test: `S_u ∨ S_A ∨ S_{u'} S_{A'}`. -/
def SpecW (x : Mask A) (s : J → Bool) (mo qo : J) (bu ba : Bool) : Prop :=
  (x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba) ∨
    (x (D.mark mo) = 0 ∧ s mo = !bu ∧ x (D.mark qo) = 0 ∧ s qo = !ba)

theorem bool_neP {b c : Bool} (h : b ≠ c) : b = !c := by
  cases b <;> cases c <;> simp_all

theorem specW_of {x : Mask A} {s : J → Bool} {mo qo : J} {bu ba : Bool}
    (h : (x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)) :
    D.SpecW x s mo qo bu ba :=
  h.elim Or.inl fun h' => Or.inr (Or.inl h')

/-- Outside `W'`, `I_m = 1` forces `I_q = 0`. -/
theorem specW_m {x : Mask A} {s : J → Bool} {mo qo : J} {bu ba : Bool}
    (hm : x (D.mark mo) = 0) (hW : ¬D.SpecW x s mo qo bu ba) : x (D.mark qo) ≠ 0 := by
  intro hq
  apply hW
  by_cases h1 : s mo = bu
  · exact Or.inl ⟨hm,h1⟩
  · by_cases h2 : s qo = ba
    · exact Or.inr (Or.inl ⟨hq,h2⟩)
    · exact Or.inr (Or.inr ⟨hm,bool_neP h1,hq,bool_neP h2⟩)

/-- Outside `W'`, `I_q = 1` forces `I_m = 0`. -/
theorem specW_q {x : Mask A} {s : J → Bool} {mo qo : J} {bu ba : Bool}
    (hq : x (D.mark qo) = 0) (hW : ¬D.SpecW x s mo qo bu ba) : x (D.mark mo) ≠ 0 :=
  fun hm => D.specW_m hm hW hq

theorem specW_flip {x : Mask A} {s : J → Bool} {mo qo l : J} {bu ba : Bool}
    (hm : mo ≠ l) (hq : qo ≠ l) :
    D.SpecW x (flip l s) mo qo bu ba ↔ D.SpecW x s mo qo bu ba := by
  simp only [SpecW,flip,hm,hq,↓reduceIte]

/-- The special test needs `S_{u'} S_{A'}`: nothing is left outside `W'` (Draft 8387–8389). -/
theorem special_zeroP {j mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark j = D.value mo bu + D.value qo ba) (x : Mask A) (s : J → Bool) :
    ¬((D.mark j + (D.mark mo + D.mark qo) ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba) := by
  rintro ⟨⟨h1,-⟩,hW⟩
  have hbq : D.Below (D.ht mo) (D.value qo (!ba)) := fun l hl => (D.top qo (!ba)).1 l (by omega)
  have hsum : D.mark j + (D.mark mo + D.mark qo) = D.value mo (!bu) + D.value qo (!ba) := by
    rw [hrep,← D.partner mo bu,← D.partner qo ba]
    calc D.value mo bu + D.value qo ba + (D.value mo bu + D.value mo (!bu) +
          (D.value qo ba + D.value qo (!ba)))
        = D.value mo (!bu) + D.value qo (!ba) + (D.value mo bu + D.value mo bu) +
          (D.value qo ba + D.value qo ba) := by abel
      _ = D.value mo (!bu) + D.value qo (!ba) := by
        rw [double_zero,double_zero,add_zero,add_zero]
  have hw : D.Top (D.ht mo) (D.value mo (!bu) + D.value qo (!ba)) := by
    constructor
    · intro l hl
      rw [map_add,(D.top mo (!bu)).1 l hl,hbq l (by omega),zero_add]
    · rw [map_add,(D.top mo (!bu)).2,hbq _ le_rfl,add_zero]
  rw [hsum] at h1
  obtain ⟨hal,hmem⟩ := (D.entryR ok x s mo hw).mp (D.LR_mono ok x s (D.bound j).le h1)
  have hsm : s mo = !bu := bool_neP fun h' => hW (Or.inl ⟨hal.1,h'⟩)
  have hred : D.value mo (!bu) + D.value qo (!ba) + D.value mo (s mo) = D.value qo (!ba) := by
    rw [hsm]
    calc D.value mo (!bu) + D.value qo (!ba) + D.value mo (!bu)
        = D.value qo (!ba) + (D.value mo (!bu) + D.value mo (!bu)) := by abel
      _ = D.value qo (!ba) := by rw [double_zero,add_zero]
  rw [hred] at hmem
  have hF : D.FallsR ok x s (D.value qo (!ba)) := (D.stableR ok x s hbq (D.bound mo).le).mpr hmem
  rw [D.slotR_iff] at hF
  exact hW (Or.inr (Or.inr ⟨hal.1,hsm,hF.1.1,hF.2⟩))

/-- Union bound for the exclusion of a single mark against any event `V` that contains the
witness designations `S_u ∨ S_A`. -/
theorem excl_designP (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    (j : J) (b : Bool) {mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark j = D.value mo bu + D.value qo ba) (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    (V : Mask A → (J → Bool) → Prop)
    (hV : ∀ x s, (x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba) → V x s)
    (x : Mask A) (s : J → Bool) :
    ind (D.ExclAt (D.paperRule T) x s j b) ≤ ind (V x s) +
      ∑ c ∈ T.opp j b, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬V x s) := by
  have hFW : D.FallsR (D.paperRule T) x s (D.value mo bu) ∨
      D.FallsR (D.paperRule T) x s (D.value qo ba) → V x s := by
    intro h
    apply hV
    rcases h with h|h
    · rw [D.slotR_iff] at h
      exact Or.inl ⟨h.1.1,h.2⟩
    · rw [D.slotR_iff] at h
      exact Or.inr ⟨h.1.1,h.2⟩
  have hnn : 0 ≤ ∑ c ∈ T.opp j b, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
      D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬V x s) :=
    sum_nonneg fun c _ => ind_nonneg _
  have h1 := ind_le_one (D.ExclAt (D.paperRule T) x s j b)
  by_cases hw : V x s
  · have : ind (V x s) = 1 := by simp [ind,hw]
    linarith only [this,hnn,h1]
  · have hu : D.value mo bu ∉ D.LR (D.paperRule T) x s (D.ht j) := fun h =>
      hw (hFW (Or.inl (D.LR_mono _ x s (D.bound j).le h)))
    have ha : D.value qo ba ∉ D.LR (D.paperRule T) x s (D.ht j) := fun h =>
      hw (hFW (Or.inr (D.LR_mono _ x s (D.bound j).le h)))
    have hmj' : D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j) := by
      intro h
      have hF : D.FallsR (D.paperRule T) x s (D.value mo bu + D.value qo ba) := by
        rw [← hrep]
        exact D.LR_mono _ x s (D.bound j).le h
      have hr : D.value mo bu + D.value qo ba ∈ Δ.H := hrep ▸ Δ.marks j
      exact hw (hFW (Or.inl ((D.productM x s Δ T hopp bu ba hqm hr).mp hF).1))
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
          ¬V x s)) (fun c _ => ind_nonneg _) hc
      have h3 : ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬V x s) = 1 := by
        simp [ind,hO,hmj',hw]
      have : ind (V x s) = 0 := by simp [ind,hw]
      linarith only [h1,h2,h3,this]
    · rw [show ind (D.ExclAt (D.paperRule T) x s j b) = 0 by simp [ind,hE]]
      linarith only [hnn,ind_nonneg (V x s)]

variable [Fintype J]

theorem sum_oneP : ∑ _s : J → Bool, (1:ℝ) = samples J := by
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,samples]

/-- At fixed mask, `W'` has probability `(I_m + I_q)/2`. -/
theorem specW_sum (x : Mask A) {mo qo : J} (bu ba : Bool) (hmq : mo ≠ qo) :
    ∑ s : J → Bool, ind (D.SpecW x s mo qo bu ba) =
      samples J / 2 * (miss (D.mark mo) x + miss (D.mark qo) x) := by
  have hs : ∀ s : J → Bool, ind (D.SpecW x s mo qo bu ba) =
      miss (D.mark mo) x * ind (s mo = bu) + miss (D.mark qo) x * ind (s qo = ba) -
        miss (D.mark mo) x * miss (D.mark qo) x * (ind (s mo = bu) * ind (s qo = ba)) +
        miss (D.mark mo) x * miss (D.mark qo) x * (ind (s mo = !bu) * ind (s qo = !ba)) := by
    intro s
    unfold SpecW
    by_cases h1 : x (D.mark mo) = 0 <;> by_cases h3 : x (D.mark qo) = 0 <;>
      cases h2 : s mo <;> cases h4 : s qo <;> cases bu <;> cases ba <;>
      norm_num [ind,miss,h1,h2,h3,h4]
  rw [sum_congr rfl (fun s _ => hs s),sum_add_distrib,sum_sub_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,← mul_sum,coin_halfP,coin_halfP,coin_quarterP hmq,
    coin_quarterP hmq]
  ring

/-- `W'` costs `1/2` conditionally on `I_j = 1`. -/
theorem specW_cost (hh : D.Distinct) (complete : D.Coordinates) {j mo qo : J} (bu ba : Bool)
    (hmq : mo ≠ qo) (hjm : j ≠ mo) (hjq : j ≠ qo) :
    D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool, ind (D.SpecW x s mo qo bu ba)) =
      samples J / 4 := by
  have hpt : ∀ x, miss (D.mark j) x * ∑ s : J → Bool, ind (D.SpecW x s mo qo bu ba) =
      samples J / 2 * (miss (D.mark j) x * miss (D.mark mo) x) +
        samples J / 2 * (miss (D.mark j) x * miss (D.mark qo) x) := by
    intro x
    rw [D.specW_sum x bu ba hmq]
    ring
  rw [funext hpt,D.E_add,D.E_mul,D.E_mul,D.fair_two hh complete hjm,D.fair_two hh complete hjq]
  ring

/-- The common final step: `E[miss_j miss_a miss_b (1 - (miss_c + miss_d)/2)] ≤ 1/16` for
independent `h_j, h_a, h_b`, in units of `samples / 4`: conditional cost `1/32`. -/
theorem save_specP (hh : D.Distinct) (complete : D.Coordinates) {j a b c d : J}
    (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) (hx : D.mark b ≠ D.mark j + D.mark a)
    {f : Mask A → ℝ}
    (hf : ∀ x, f x ≤ samples J / 4 * (miss (D.mark j) x * miss (D.mark a) x * miss (D.mark b) x) -
      samples J / 8 * (miss (D.mark j) x * miss (D.mark a) x * miss (D.mark b) x *
        miss (D.mark c) x) - samples J / 8 * (miss (D.mark j) x * miss (D.mark a) x *
          miss (D.mark b) x * miss (D.mark d) x)) :
    64 * D.E 0 f ≤ samples J := by
  have he := D.ev_mono 0 (fun _ => fair) D.n hf
  change D.E 0 f ≤ D.E 0 (fun x => samples J / 4 * (miss (D.mark j) x * miss (D.mark a) x *
    miss (D.mark b) x) - samples J / 8 * (miss (D.mark j) x * miss (D.mark a) x *
      miss (D.mark b) x * miss (D.mark c) x) - samples J / 8 * (miss (D.mark j) x *
        miss (D.mark a) x * miss (D.mark b) x * miss (D.mark d) x)) at he
  rw [D.E_sub,D.E_sub,D.E_mul,D.E_mul,D.E_mul,D.fair_three hh complete hja hjb hab hx] at he
  have h1 := D.E_halving_three complete (D.mark_below j) (D.mark_below a) (D.mark_below b)
    (D.mark_below c)
  have h2 := D.E_halving_three complete (D.mark_below j) (D.mark_below a) (D.mark_below b)
    (D.mark_below d)
  rw [D.fair_three hh complete hja hjb hab hx] at h1 h2
  have hS := samples_pos (J := J)
  nlinarith

/-- The other test above `m`, outside `W'`: conditional cost `1/32` (Draft 8403–8406). -/
theorem spec_highP (hh : D.Distinct) (complete : D.Coordinates) {j mo qo t : J}
    {bu ba e : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hmt : D.ht mo < D.ht t) (htj : D.ht t < D.ht j) :
    64 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧ D.mark j ∉ D.LR ok x s (D.ht j)) ∧
        ¬D.SpecW x s mo qo bu ba)) ≤ samples J := by
  have hS := samples_pos (J := J)
  have hbq : D.Below (D.ht mo) (D.value qo ba) := fun l hl => (D.top qo ba).1 l (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hrep]
    constructor
    · intro l hl
      rw [map_add,(D.top mo bu).1 l hl,hbq l (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hmq : mo ≠ qo := fun h => by rw [h] at hqm; exact lt_irrefl _ hqm
  have htm : t ≠ mo := fun h => by rw [h] at hmt; exact lt_irrefl _ hmt
  have htq : t ≠ qo := fun h => by rw [h] at hmt; omega
  have hjt : j ≠ t := fun h => by rw [h] at htj; exact lt_irrefl _ htj
  have hbj : D.Below (D.ht t) (D.mark j) := fun l hl => htop.1 l (by omega)
  have hw : D.Top (D.ht t) (D.mark j + D.value t e) := by
    constructor
    · intro l hl
      rw [map_add,hbj l (by omega),(D.top t e).1 l hl,add_zero]
    · rw [map_add,hbj _ le_rfl,(D.top t e).2,zero_add]
  set z := D.mark j + D.mark t with hzdef
  have hz0 : z ≠ 0 :=
    fun e' => hjt (hh.inj (add_right_cancel (e'.trans (double_zero _).symm)))
  have hzb : D.Below (D.ht t) z := D.below_add hbj (D.mark_lower t)
  have hwe : D.mark j + D.value t e + D.value t e = D.mark j := by
    rw [add_assoc,double_zero,add_zero]
  have hwz : D.mark j + D.value t e + D.value t (!e) = z := by
    rw [add_assoc,D.partner]
  -- the test needs the partner designation at `t` and `F z`
  have hs : ∀ x s, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba) ≤
      miss (D.mark t) x * (ind (s t = !e) *
        ind (D.FallsR ok x s z ∧ ¬D.SpecW x s mo qo bu ba)) := by
    intro x s
    by_cases h : (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba
    · obtain ⟨⟨hw1,hw2⟩,hW⟩ := h
      obtain ⟨hal,hmem⟩ := (D.entryR ok x s t hw).mp (D.LR_mono ok x s (D.bound j).le hw1)
      have hst : s t = !e := bool_neP fun h' => by
        rw [h',hwe] at hmem
        exact hw2 (D.LR_mono ok x s htj.le hmem)
      rw [hst,hwz] at hmem
      have hF : D.FallsR ok x s z := (D.stableR ok x s hzb (D.bound t).le).mpr hmem
      refine (ind_le_one _).trans (le_of_eq ?_)
      simp [ind,miss,hal.1,hst,hF,hW]
    · rw [ind_zeroP h]
      exact mul_nonneg (miss_bounds _ x).1 (mul_nonneg (ind_nonneg _) (ind_nonneg _))
  -- average over the designation at `t`, then pair at the owner of `top z`
  have hcore : ∀ (ll : J) (K : Mask A → (J → Bool) → ℝ), D.Top (D.ht ll) z →
      (∀ x s, 0 ≤ K x s) → (∀ x s, K x (flip ll s) = K x s) →
      (∀ x s, K x (flip t s) = K x s) →
      (∀ x s, ind (D.FallsR ok x s z ∧ ¬D.SpecW x s mo qo bu ba) ≤
        ind (D.FallsR ok x s z) * K x s) →
      ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba) ≤
        miss (D.mark j) x * (miss (D.mark t) x * (miss (D.mark ll) x *
          (∑ s : J → Bool, K x s) / 4)) := by
    intro ll K hl hK0 hKl hKt hFK x
    apply mul_le_mul_of_nonneg_left _ (miss_bounds _ x).1
    have h1 : ∑ s : J → Bool, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
        D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba) ≤
        miss (D.mark t) x * ∑ s : J → Bool, ind (s t = !e) *
          (ind (D.FallsR ok x s z) * K x s) := by
      rw [mul_sum]
      exact sum_le_sum fun s _ => (hs x s).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hFK x s) (ind_nonneg _)) (miss_bounds _ x).1)
    rw [coin_avgP t (!e) (fun s => ind (D.FallsR ok x s z) * K x s) (fun s => by
      simp only [D.flip_lowerR ok x s t hzb,hKt x s])] at h1
    have h2 := D.pair_avgP ok x ll hl (K x) (hK0 x) (hKl x)
    have h3 := mul_le_mul_of_nonneg_left h2 (miss_bounds (D.mark t) x).1
    linarith only [h1,h3]
  obtain ⟨l,hl⟩ := complete z hz0
  have hlt : l < D.ht t := D.lower_top hl hzb
  cases ho : D.owner l with
  | none =>
    have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba) = 0 := by
      intro x
      have h0 : ∀ s, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba) = 0 := fun s => by
        have h := hs x s
        rw [ind_zeroP (P := D.FallsR ok x s z ∧ ¬D.SpecW x s mo qo bu ba)
          (fun h' => D.outsideR ok x s hl ho h'.1),mul_zero,mul_zero] at h
        exact le_antisymm h (ind_nonneg _)
      simp only [h0,sum_const_zero,mul_zero]
    simp only [hzero,D.E_const]
    linarith only [hS]
  | some ll =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hjl : j ≠ ll := fun h => by rw [h] at htj; omega
    have htl : t ≠ ll := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hx : D.mark ll ≠ D.mark j + D.mark t := by
      intro h
      have h1 := hl.2
      rw [hzdef,← h,D.mark_lower ll _ le_rfl] at h1
      exact zero_ne_one h1
    by_cases hlm : ll = mo
    · -- `top z = m`: `F z` needs `I_m = 1`, so `I_q = 0` outside `W'`
      refine D.save_specP hh complete hjt hjl htl hx (c := qo) (d := qo) (fun x => ?_)
      refine (hcore ll (fun x _ => 1 - miss (D.mark qo) x) hl
        (fun x _ => by linarith [(miss_bounds (D.mark qo) x).2]) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun x s => ?_) x).trans (le_of_eq ?_)
      · by_cases h : D.FallsR ok x s z ∧ ¬D.SpecW x s mo qo bu ba
        · have hm0 : x (D.mark mo) = 0 := by
            rw [← hlm]
            exact ((D.entryR ok x s ll hl).mp h.1).1.1
          have hq0 := D.specW_m hm0 h.2
          simp [ind,miss,h.1,h.2,hq0]
        · rw [ind_zeroP h]
          exact mul_nonneg (ind_nonneg _) (by linarith [(miss_bounds (D.mark qo) x).2])
      · simp only [sum_const,card_univ,nsmul_eq_mul,samples]
        ring
    by_cases hlq : ll = qo
    · -- `top z = q`: `F z` needs `I_q = 1`, so `I_m = 0` outside `W'`
      refine D.save_specP hh complete hjt hjl htl hx (c := mo) (d := mo) (fun x => ?_)
      refine (hcore ll (fun x _ => 1 - miss (D.mark mo) x) hl
        (fun x _ => by linarith [(miss_bounds (D.mark mo) x).2]) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun x s => ?_) x).trans (le_of_eq ?_)
      · by_cases h : D.FallsR ok x s z ∧ ¬D.SpecW x s mo qo bu ba
        · have hq0 : x (D.mark qo) = 0 := by
            rw [← hlq]
            exact ((D.entryR ok x s ll hl).mp h.1).1.1
          have hm0 := D.specW_q hq0 h.2
          simp [ind,miss,h.1,h.2,hm0]
        · rw [ind_zeroP h]
          exact mul_nonneg (ind_nonneg _) (by linarith [(miss_bounds (D.mark mo) x).2])
      · simp only [sum_const,card_univ,nsmul_eq_mul,samples]
        ring
    -- otherwise `1 - (I_m + I_q)/2` is fresh for the pairing at `ll`
    have hml : mo ≠ ll := fun h => hlm h.symm
    have hql : qo ≠ ll := fun h => hlq h.symm
    refine D.save_specP hh complete hjt hjl htl hx (c := mo) (d := qo) (fun x => ?_)
    have hnot : ∀ s, ind (¬D.SpecW x s mo qo bu ba) = 1 - ind (D.SpecW x s mo qo bu ba) :=
      fun s => by by_cases h : D.SpecW x s mo qo bu ba <;> simp [ind,h]
    refine (hcore ll (fun x s => ind (¬D.SpecW x s mo qo bu ba)) hl (fun x s => ind_nonneg _)
      (fun x s => by simp only [D.specW_flip hml hql])
      (fun x s => by simp only [D.specW_flip htm.symm htq.symm])
      (fun x s => le_of_eq (ind_and _ _)) x).trans (le_of_eq ?_)
    rw [sum_congr rfl (fun s _ => hnot s),sum_sub_distrib,D.specW_sum x bu ba hmq,sum_oneP]
    ring

/-- The other test below `m`, outside `W'`: `S_{u'}` forces `I_q = 0`; conditional cost `1/32`
(Draft 8406–8407). -/
theorem spec_lowP (hh : D.Distinct) (complete : D.Coordinates) {j mo qo t : J}
    {bu ba e : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (htm : D.ht t < D.ht mo) (hZ0 : D.mark mo + D.value qo ba + D.value t e ≠ 0) :
    64 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧ D.mark j ∉ D.LR ok x s (D.ht j)) ∧
        ¬D.SpecW x s mo qo bu ba)) ≤ samples J := by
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
  have hZb : D.Below (D.ht mo) Z :=
    D.below_add (D.below_add (D.mark_lower mo) hbq) hbt
  have hwZ : D.mark j + D.value t e + D.value mo (!bu) = Z := by
    rw [hrep,hZdef,← D.partner mo bu]
    abel
  -- collapse needs `S_{u'}` and `F Z`, and then `W'` forces `I_q = 0`
  have hstep : ∀ x s, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba) ≤
      miss (D.mark mo) x * (ind (s mo = !bu) * (ind (D.FallsR ok x s Z) *
        (1 - miss (D.mark qo) x))) := by
    intro x s
    by_cases h : (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba
    · obtain ⟨⟨h1,-⟩,hW⟩ := h
      obtain ⟨hal,hmem⟩ := (D.entryR ok x s mo hw).mp (D.LR_mono ok x s (D.bound j).le h1)
      have hsm : s mo = !bu := bool_neP fun h' => hW (Or.inl ⟨hal.1,h'⟩)
      rw [hsm,hwZ] at hmem
      have hFZ : D.FallsR ok x s Z := (D.stableR ok x s hZb (D.bound mo).le).mpr hmem
      have hq0 := D.specW_m hal.1 hW
      refine (ind_le_one _).trans (le_of_eq ?_)
      simp [ind,miss,hal.1,hsm,hFZ,hq0]
    · rw [ind_zeroP h]
      exact mul_nonneg (miss_bounds _ x).1 (mul_nonneg (ind_nonneg _) (mul_nonneg
        (ind_nonneg _) (by linarith [(miss_bounds (D.mark qo) x).2])))
  have hsum : ∀ x, ∑ s : J → Bool, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba) ≤
      miss (D.mark mo) x * ((1 - miss (D.mark qo) x) *
        ((∑ s : J → Bool, ind (D.FallsR ok x s Z)) / 2)) := by
    intro x
    refine (sum_le_sum fun s _ => hstep x s).trans (le_of_eq ?_)
    have e1 : ∀ s : J → Bool, miss (D.mark mo) x * (ind (s mo = !bu) *
        (ind (D.FallsR ok x s Z) * (1 - miss (D.mark qo) x))) =
        miss (D.mark mo) x * (1 - miss (D.mark qo) x) *
          (ind (s mo = !bu) * ind (D.FallsR ok x s Z)) := fun s => by ring
    rw [sum_congr rfl fun s _ => e1 s,← mul_sum,coin_avgP mo (!bu)
      (fun s => ind (D.FallsR ok x s Z)) (fun s => by simp only [D.flip_lowerR ok x s mo hZb])]
    ring
  obtain ⟨l,hl⟩ := complete Z hZ0
  have hlm : l < D.ht mo := D.lower_top hl hZb
  cases ho : D.owner l with
  | none =>
    have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba) ≤ 0 := by
      intro x
      have h1 := hsum x
      simp only [show ∀ s, ind (D.FallsR ok x s Z) = 0 from fun s =>
        ind_zeroP (D.outsideR ok x s hl ho),sum_const_zero,zero_div,mul_zero] at h1
      exact mul_nonpos_of_nonneg_of_nonpos (miss_bounds _ x).1 h1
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
    refine D.save_specP hh complete hjm hjl hml hx (c := qo) (d := qo) (fun x => ?_)
    have h2 := D.pair_avgP ok x ll hl (fun _ => (1:ℝ)) (fun _ => zero_le_one) (fun _ => rfl)
    simp only [mul_one,sum_oneP] at h2
    have mj := (miss_bounds (D.mark j) x).1
    have mm := (miss_bounds (D.mark mo) x).1
    have mq := (miss_bounds (D.mark qo) x).2
    have h3 : miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba) ≤
        miss (D.mark j) x * (miss (D.mark mo) x * ((1 - miss (D.mark qo) x) *
          (miss (D.mark ll) x * samples J / 2 / 2))) := by
      apply mul_le_mul_of_nonneg_left _ mj
      refine (hsum x).trans ?_
      apply mul_le_mul_of_nonneg_left _ mm
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith only [h2]
    refine h3.trans (le_of_eq ?_)
    ring

/-- The partner test `c = u'` at `t = m` when the special slot `b₀ = h_m + h_q` exists:
`h_m + A = A' + b₀` is represented, hence in `H⁺`; collapse needs `S_{A'} S_{b₀}`, and `W'`
forces `I_m = 0` (Draft 8407–8411). -/
theorem spec_partnerP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j mo qo t0 : J} {bu ba e0 : Bool}
    (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hsp : D.value t0 e0 = D.mark mo + D.mark qo)
    (hadj : D.Represented (D.mark mo + D.value qo ba) → D.mark mo + D.value qo ba ∈ Δ.H) :
    64 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value mo (!bu) ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba)) ≤
      samples J := by
  have hbq : D.Below (D.ht mo) (D.value qo ba) := fun l hl => (D.top qo ba).1 l (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hrep]
    constructor
    · intro l hl
      rw [map_add,(D.top mo bu).1 l hl,hbq l (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hmj : D.ht mo < D.ht j := D.lower_top htop (D.mark_lower j)
  have hjq : j ≠ qo := fun h => by rw [h] at hmj; omega
  -- the special slot is below `m` and not at `q`
  have hsb : D.Below (D.ht mo) (D.value t0 e0) := by
    rw [hsp]
    exact D.below_add (D.mark_lower mo) (fun l hl => D.mark_lower qo l (by omega))
  have htm : D.ht t0 < D.ht mo := D.lower_top (D.top t0 e0) hsb
  have hjt : j ≠ t0 := fun h => by rw [h] at hmj; omega
  have htq : t0 ≠ qo := by
    intro h
    rw [h] at hsp
    apply hh.sep mo qo (!e0)
    calc D.mark mo = D.mark mo + D.mark qo + D.mark qo := by rw [add_assoc,double_zero,add_zero]
      _ = D.value qo e0 + (D.value qo e0 + D.value qo (!e0)) := by rw [← hsp,D.partner qo e0]
      _ = D.value qo (!e0) := by rw [← add_assoc,double_zero,zero_add]
  have hqt : D.ht qo ≠ D.ht t0 := fun h => htq (D.inj h.symm)
  have hwA : D.mark mo + D.value qo ba = D.value qo (!ba) + D.value t0 e0 := by
    rw [hsp,← D.partner qo ba]
    calc D.mark mo + D.value qo ba
        = D.mark mo + D.value qo ba + (D.value qo (!ba) + D.value qo (!ba)) := by
          rw [double_zero,add_zero]
      _ = D.value qo (!ba) + (D.mark mo + (D.value qo ba + D.value qo (!ba))) := by abel
  have hww : D.mark j + D.value mo (!bu) = D.mark mo + D.value qo ba := by
    rw [hrep,← D.partner mo bu]
    abel
  have hH : D.mark mo + D.value qo ba ∈ Δ.H := by
    apply hadj
    rcases lt_or_gt_of_ne hqt with hlt|hlt
    · exact ⟨t0,qo,e0,!ba,hlt,by rw [hwA,add_comm]⟩
    · exact ⟨qo,t0,!ba,e0,hlt,hwA⟩
  have hpt : ∀ x s, ind ((D.mark j + D.value mo (!bu) ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
      D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba) ≤
      miss (D.mark t0) x * miss (D.mark qo) x * (1 - miss (D.mark mo) x) *
        (ind (s t0 = e0) * ind (s qo = !ba)) := by
    intro x s
    by_cases h : (D.mark j + D.value mo (!bu) ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
      D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba
    · obtain ⟨⟨h1,-⟩,hW⟩ := h
      have hF : D.FallsR (D.paperRule T) x s (D.value qo (!ba) + D.value t0 e0) := by
        rw [← hwA,← hww]
        exact D.LR_mono _ x s (D.bound j).le h1
      have hFF : D.FallsR (D.paperRule T) x s (D.value qo (!ba)) ∧
          D.FallsR (D.paperRule T) x s (D.value t0 e0) := by
        rcases lt_or_gt_of_ne hqt with hlt|hlt
        · have hr : D.value t0 e0 + D.value qo (!ba) ∈ Δ.H := by rw [add_comm,← hwA]; exact hH
          have := (D.productM x s Δ T hopp e0 (!ba) hlt hr).mp (by rw [add_comm]; exact hF)
          exact ⟨this.2,this.1⟩
        · have hr : D.value qo (!ba) + D.value t0 e0 ∈ Δ.H := by rw [← hwA]; exact hH
          exact (D.productM x s Δ T hopp (!ba) e0 hlt hr).mp hF
      obtain ⟨hA,hB⟩ := hFF
      rw [D.slotR_iff] at hA hB
      have hm0 := D.specW_q hA.1.1 hW
      refine (ind_le_one _).trans (le_of_eq ?_)
      simp [ind,miss,hA.1.1,hA.2,hB.1.1,hB.2,hm0]
    · rw [ind_zeroP h]
      have := (miss_bounds (D.mark mo) x).2
      exact mul_nonneg (mul_nonneg (mul_nonneg (miss_bounds _ x).1 (miss_bounds _ x).1)
        (by linarith)) (mul_nonneg (ind_nonneg _) (ind_nonneg _))
  refine D.save_specP hh complete hjt hjq htq
    (D.ne_sum_top htop (fun l hl => D.mark_lower t0 l (by omega))
      (fun l hl => D.mark_lower qo l (by omega))) (c := mo) (d := mo) (fun x => ?_)
  have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hpt x s
  rw [← mul_sum,coin_quarterP htq] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (miss_bounds (D.mark j) x).1
  refine h2.trans (le_of_eq ?_)
  ring

/-- `AcceptBound` for a single mark with the special test `b₀ = h_m + h_q` (Draft 8387–8389,
8400–8411): `W'` costs `1/2`, the special test nothing outside `W'`, and the other test at most
`1/32`; total `17/32`. -/
theorem accept_single_specialP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qo t0 : J}
    {bu ba e0 : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hsingle : ¬D.Double j) (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    (hadj : D.value mo (!bu) ∈ T.opp j b →
      D.Represented (D.mark mo + D.value qo ba) → D.mark mo + D.value qo ba ∈ Δ.H)
    (hsp : D.value t0 e0 = D.mark mo + D.mark qo) (hspm : D.value t0 e0 ∈ T.opp j b)
    (hcases : ∀ c ∈ T.opp j b, c ≠ D.value t0 e0 →
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qo ba) ∨
      c = D.value mo (!bu) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e)) :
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
  have hunion : ∀ x s, ind (D.ExclAt (D.paperRule T) x s j b) ≤
      ind (D.SpecW x s mo qo bu ba) +
      ∑ c ∈ T.opp j b, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba) :=
    fun x s => D.excl_designP T Δ hopp j b hqm hrep hwit hexcl
      (fun x s => D.SpecW x s mo qo bu ba) (fun x s h => D.specW_of h) x s
  have he : D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) ≤
      D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool, ind (D.SpecW x s mo qo bu ba) +
        ∑ c ∈ T.opp j b, miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba)) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    rw [← mul_sum,sum_comm,← mul_add,← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hunion x s) (miss_bounds _ x).1
  rw [D.E_add,D.E_sum,D.specW_cost hh complete bu ba hmq hjm hjq] at he
  -- each test other than the special one costs at most `1/32`
  have hother : ∀ c ∈ T.opp j b, c ≠ D.value t0 e0 →
      64 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba)) ≤
        samples J := by
    intro c hc hne
    rcases hcases c hc hne with ⟨t,e,hmt,htj,rfl⟩|hw|rfl|⟨t,e,htm,rfl⟩
    · exact D.spec_highP _ hh complete hqm hrep hmt htj
    · have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba) = 0 := by
        intro x
        rw [sum_eq_zero (fun s _ => ind_zeroP (fun h => D.opp_witness_zeroR _ x s hw
          ⟨h.1,fun hW => h.2 (D.specW_of hW)⟩)),mul_zero]
      simp only [hzero,D.E_const]
      linarith only [hS]
    · exact D.spec_partnerP hh complete T Δ hopp hqm hrep hsp (hadj hc)
    · exact D.spec_lowP _ hh complete hqm hrep htm (D.single_Z_ne_zero hqm hrep hsingle htm)
  have hspec : D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value t0 e0 ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba)) = 0 := by
    have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t0 e0 ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba) = 0 := by
      intro x
      rw [sum_eq_zero (fun s _ => ind_zeroP (by rw [hsp]; exact D.special_zeroP _ hqm hrep x s)),
        mul_zero]
    simp only [hzero,D.E_const]
  have hsumopp : ∑ c ∈ T.opp j b, D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba)) ≤
      samples J / 64 := by
    rw [← Finset.add_sum_erase _ _ hspm,hspec,zero_add]
    have h1 : ∑ c ∈ (T.opp j b).erase (D.value t0 e0), D.E 0 (fun x => miss (D.mark j) x *
        ∑ s : J → Bool, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬D.SpecW x s mo qo bu ba)) ≤
        ∑ c ∈ (T.opp j b).erase (D.value t0 e0), samples J / 64 :=
      Finset.sum_le_sum fun c hc => by
        obtain ⟨hne,hc'⟩ := Finset.mem_erase.mp hc
        have := hother c hc' hne
        linarith only [this]
    rw [Finset.sum_const,nsmul_eq_mul] at h1
    have h2 : ((T.opp j b).erase (D.value t0 e0)).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hspm]
      have := T.opp_two j b
      omega
    have h3 : (((T.opp j b).erase (D.value t0 e0)).card : ℝ) ≤ 1 := by exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ samples J / 64)
    linarith only [h1,h4]
  rw [D.picked_exclR _ hh complete j b]
  have hdiv : D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) / (2 * samples J) ≤ 17/128 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [he,hsumopp]
  linarith only [hdiv]

/-- `AcceptBound ≥ 15/128` for **every single mark**, given the test shapes of Draft
8366–8389, claim 3's exclusion family and the adjoin rule of `H⁺` (Draft 8070–8072). The
special test `b₀ = h_m + h_q` goes to `accept_single_specialP`, all other lists to
`accept_single_fullP`. -/
theorem accept_single_allP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (hR : ∀ i mm : J, D.Top (D.ht mm) (D.mark i) →
      ({D.mark mm, D.mark i + D.value mm true} : Finset A) ∈ T.excl i)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qo : J}
    {bu ba : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hsingle : ¬D.Double j) (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    (hadj : D.value mo (!bu) ∈ T.opp j b →
      D.Represented (D.mark mo + D.value qo ba) → D.mark mo + D.value qo ba ∈ Δ.H)
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qo ba) ∨
      c = D.value mo (!bu) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e)) :
    15/128 ≤ D.pickedR (D.paperRule T) j b := by
  by_cases hs : ∃ t0 e0, D.value t0 e0 = D.mark mo + D.mark qo ∧ D.value t0 e0 ∈ T.opp j b
  · obtain ⟨t0,e0,hsp,hspm⟩ := hs
    exact D.accept_single_specialP hh complete T Δ hopp j b hqm hrep hsingle hwit hexcl hadj
      hsp hspm fun c hc _ => hcases c hc
  · refine D.accept_single_fullP hh complete T hR Δ hopp j b hqm hrep hsingle hwit hexcl hadj
      fun c hc => ?_
    rcases hcases c hc with h|h|h|⟨t,e,htm,rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ⟨t,e,htm,rfl,fun hZ => hs ⟨t,e,?_,hc⟩⟩))
      rw [← D.partner qo ba,← hZ]
      calc D.value t e
          = D.value t e + (D.mark mo + D.mark mo) + (D.value qo ba + D.value qo ba) := by
            rw [double_zero,double_zero,add_zero,add_zero]
        _ = D.mark mo + (D.value qo ba + (D.mark mo + D.value qo ba + D.value t e)) := by abel

end System
end Reservations.Selection
