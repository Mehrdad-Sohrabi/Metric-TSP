import Reservations.PaperSingleSpecial

/-!
# sig:accept, part 6: single marks with slot tests; double marks without remaining tests

* `accept_single_slotsP`: `AcceptBound ≥ 15/128` for every single mark whose opposite tests are
  lower slots (the shapes of `accept_single_allP` follow by trichotomy at `m`).

Double marks `h_j = u + A = u' + B` (`u, u'` at `m`, `h_m = A + B`), Draft 8188–8205, 8348–8360.
The witnesses are in `T.wit j b`; `R_j` is the exclusion `{h_m, h_j + e_m}` only, and every
opposite test forces a witness (the cases with no remaining tests).

* `double_lowerP`: `h_m = A + B` and the two lower slots have distinct owners.
* `excl_doubleP`: an exclusion needs a witness in `L`, or `F(A) F(B)` (via `R_j` and
  (sig:product)); `h_j` itself never collapses.
* `accept_double_twoP`: two witnesses at distinct indices covering `A` or `B`, and possibly a
  third (optional) one: `pickedR ≥ 9/64 - [third present]/16`. The union costs `7/16`, the
  optional witness at most `1/4` (its mask bit is fair).
* `accept_double_optP`: with the optional witness present with probability at most `5/16`
  (`mix_picked_opt`), `AcceptBound ≥ 15/128`; the total cost is `7/16 + 5/64 = 33/64`.
* `accept_double_partnersP`: forced partners `u, u'`: the union is `I_m` (cost `1/2`), and
  `R_j` outside it needs `S_A S_B` (cost `1/32` by homogeneous halving): `17/32`.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

theorem ind_oneP {P : Prop} (h : P) : ind P = 1 := by simp [ind,h]

theorem falls_designP {x : Mask A} {s : J → Bool} {k : J} {c : Bool}
    (h : D.FallsR ok x s (D.value k c)) : x (D.mark k) = 0 ∧ s k = c := by
  rw [D.slotR_iff] at h
  exact ⟨h.1.1,h.2⟩

/-- For a double mark: `h_m = A + B`, and the two lower slots have distinct owners. -/
theorem double_lowerP (hh : D.Distinct) {j mo qa qb : J} {bu ba bb : Bool}
    (hqa : D.ht qa < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb) :
    D.mark mo = D.value qa ba + D.value qb bb ∧ qa ≠ qb := by
  have e1 : D.value mo bu + D.value qa ba = D.value mo (!bu) + D.value qb bb := hA.symm.trans hB
  have hm : D.mark mo = D.value qa ba + D.value qb bb := by
    rw [← D.partner mo bu]
    calc D.value mo bu + D.value mo (!bu)
        = D.value mo bu + D.value mo (!bu) + (D.value qa ba + D.value qa ba) := by
          rw [double_zero,add_zero]
      _ = (D.value mo bu + D.value qa ba) + D.value mo (!bu) + D.value qa ba := by abel
      _ = (D.value mo (!bu) + D.value qb bb) + D.value mo (!bu) + D.value qa ba := by rw [e1]
      _ = D.value qa ba + D.value qb bb + (D.value mo (!bu) + D.value mo (!bu)) := by abel
      _ = D.value qa ba + D.value qb bb := by rw [double_zero,add_zero]
  refine ⟨hm,fun h => ?_⟩
  rw [← h] at hm
  by_cases hbb : bb = ba
  · rw [hbb,double_zero] at hm
    exact hh.nz mo hm
  · rw [bool_neP hbb,D.partner] at hm
    have := hh.inj hm
    rw [this] at hqa
    exact lt_irrefl _ hqa

/-- For a double mark every exclusion comes from a witness in `L`, or from `R_j`, which needs
`F(A) F(B)` (Draft 8211–8224); here every opposite test forces a witness. -/
theorem excl_doubleP (hh : D.Distinct) (T : PaperTests J A) (Δ : D.DescentM)
    (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qa qb : J} {bu ba bb : Bool}
    (hqa : D.ht qa < D.ht mo) (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hexcl : ∀ S ∈ T.excl j, D.mark mo ∈ S)
    (htests : ∀ c ∈ T.opp j b, D.mark j + c ∈ T.wit j b) (x : Mask A) (s : J → Bool)
    (hE : D.ExclAt (D.paperRule T) x s j b) :
    (∃ w ∈ T.wit j b, D.FallsR (D.paperRule T) x s w) ∨
      (D.FallsR (D.paperRule T) x s (D.value qa ba) ∧
        D.FallsR (D.paperRule T) x s (D.value qb bb)) := by
  obtain ⟨hm,hab⟩ := D.double_lowerP hh hqa hA hB
  have hqab : D.ht qa ≠ D.ht qb := fun h => hab (D.inj h)
  rcases hE with h|h
  · exfalso
    have hr : D.value mo bu + D.value qa ba ∈ Δ.H := hA ▸ Δ.marks j
    apply D.double_survivesM x s Δ T hopp bu ba bb hqa hqb hr (hA.symm.trans hB)
    rw [← hA]
    exact D.LR_mono _ x s (D.bound j).le h
  · simp only [paperRule,not_and_or,not_forall,not_not] at h
    rcases h with ⟨S',hS',hsub⟩|⟨w',hw',hwL⟩|⟨c,hc,hcm⟩
    · right
      have hmL : D.FallsR (D.paperRule T) x s (D.mark mo) :=
        D.LR_mono _ x s (D.bound j).le (hsub (Finset.mem_coe.mpr (hexcl S' hS')))
      rcases lt_or_gt_of_ne hqab with hlt|hlt
      · have hr : D.value qb bb + D.value qa ba ∈ Δ.H := by
          rw [add_comm,← hm]
          exact Δ.marks mo
        have := (D.productM x s Δ T hopp bb ba hlt hr).mp (by rw [add_comm,← hm]; exact hmL)
        exact ⟨this.2,this.1⟩
      · have hr : D.value qa ba + D.value qb bb ∈ Δ.H := by
          rw [← hm]
          exact Δ.marks mo
        exact (D.productM x s Δ T hopp ba bb hlt hr).mp (by rw [← hm]; exact hmL)
    · exact Or.inl ⟨w',hw',D.LR_mono _ x s (D.bound j).le hwL⟩
    · exact Or.inl ⟨_,htests c hc,D.LR_mono _ x s (D.bound j).le hcm⟩

variable [Fintype J]

/-- Single marks: `AcceptBound ≥ 15/128` whenever every opposite test is a lower slot. -/
theorem accept_single_slotsP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (hR : ∀ i mm : J, D.Top (D.ht mm) (D.mark i) →
      ({D.mark mm, D.mark i + D.value mm true} : Finset A) ∈ T.excl i)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qo : J}
    {bu ba : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hsingle : ¬D.Double j) (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    (hadj : D.value mo (!bu) ∈ T.opp j b →
      D.Represented (D.mark mo + D.value qo ba) → D.mark mo + D.value qo ba ∈ Δ.H)
    (hslots : ∀ c ∈ T.opp j b, ∃ t e, D.ht t < D.ht j ∧ c = D.value t e) :
    15/128 ≤ D.pickedR (D.paperRule T) j b := by
  refine D.accept_single_allP hh complete T hR Δ hopp j b hqm hrep hsingle hwit hexcl hadj
    fun c hc => ?_
  obtain ⟨t,e,htj,rfl⟩ := hslots c hc
  rcases lt_trichotomy (D.ht mo) (D.ht t) with hlt|heq|hgt
  · exact Or.inl ⟨t,e,hlt,htj,rfl⟩
  · obtain rfl := D.inj heq
    by_cases he : e = bu
    · subst he
      refine Or.inr (Or.inl (Or.inr ?_))
      rw [hrep]
      calc D.value mo e + D.value qo ba + D.value mo e
          = D.value qo ba + (D.value mo e + D.value mo e) := by abel
        _ = D.value qo ba := by rw [double_zero,add_zero]
    · rw [bool_neP he]
      exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr ⟨t,e,hgt,rfl⟩))

/-- Double marks with two witnesses at distinct indices that cover `A` or `B`, plus possibly a
third (optional) witness, and no remaining tests (Draft 8348–8358), for a fixed rule. -/
theorem accept_double_twoP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qa qb : J}
    {bu ba bb : Bool} (hqa : D.ht qa < D.ht mo) (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hexcl : ∀ S ∈ T.excl j, D.mark mo ∈ S)
    (htests : ∀ c ∈ T.opp j b, D.mark j + c ∈ T.wit j b)
    {k₁ k₂ k₃ : J} {c₁ c₂ c₃ : Bool} (h12 : k₁ ≠ k₂) (hj1 : j ≠ k₁) (hj2 : j ≠ k₂)
    (hj3 : j ≠ k₃)
    (hwit : T.wit j b ⊆ {D.value k₁ c₁, D.value k₂ c₂, D.value k₃ c₃})
    (hcov : D.value qa ba ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A) ∨
      D.value qb bb ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A)) :
    9/64 - ind (D.value k₃ c₃ ∈ T.wit j b) * (1/16) ≤ D.pickedR (D.paperRule T) j b := by
  have hS := samples_pos (J := J)
  have himp : ∀ x s, D.ExclAt (D.paperRule T) x s j b →
      ((x (D.mark k₁) = 0 ∧ s k₁ = c₁) ∨ (x (D.mark k₂) = 0 ∧ s k₂ = c₂)) ∨
        (D.value k₃ c₃ ∈ T.wit j b ∧ (x (D.mark k₃) = 0 ∧ s k₃ = c₃)) := by
    intro x s hE
    have h12' : ∀ w ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A),
        D.FallsR (D.paperRule T) x s w →
          (x (D.mark k₁) = 0 ∧ s k₁ = c₁) ∨ (x (D.mark k₂) = 0 ∧ s k₂ = c₂) := by
      intro w hw hF
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact Or.inl (D.falls_designP _ hF)
      · rw [Finset.mem_singleton.mp hw] at hF
        exact Or.inr (D.falls_designP _ hF)
    rcases D.excl_doubleP hh T Δ hopp j b hqa hqb hA hB hexcl htests x s hE with
      ⟨w,hw,hF⟩|⟨hFA,hFB⟩
    · have hw' := hwit hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw'
      rcases hw' with rfl|rfl|rfl
      · exact Or.inl (Or.inl (D.falls_designP _ hF))
      · exact Or.inl (Or.inr (D.falls_designP _ hF))
      · exact Or.inr ⟨hw,D.falls_designP _ hF⟩
    · rcases hcov with h|h
      · exact Or.inl (h12' _ h hFA)
      · exact Or.inl (h12' _ h hFB)
  have hpt : ∀ x s, ind (D.ExclAt (D.paperRule T) x s j b) ≤
      ind ((x (D.mark k₁) = 0 ∧ s k₁ = c₁) ∨ (x (D.mark k₂) = 0 ∧ s k₂ = c₂)) +
        ind (D.value k₃ c₃ ∈ T.wit j b) * (miss (D.mark k₃) x * ind (s k₃ = c₃)) := by
    intro x s
    have h0 := mul_nonneg (ind_nonneg (D.value k₃ c₃ ∈ T.wit j b))
      (mul_nonneg (miss_bounds (D.mark k₃) x).1 (ind_nonneg (s k₃ = c₃)))
    have h1 := ind_le_one (D.ExclAt (D.paperRule T) x s j b)
    by_cases hE : D.ExclAt (D.paperRule T) x s j b
    · rcases himp x s hE with h|⟨h3,h3'⟩
      · rw [ind_oneP h]
        linarith only [h0,h1]
      · have : ind (D.value k₃ c₃ ∈ T.wit j b) * (miss (D.mark k₃) x * ind (s k₃ = c₃)) = 1 := by
          simp [ind,miss,h3,h3'.1,h3'.2]
        rw [this]
        linarith only [h1,ind_nonneg ((x (D.mark k₁) = 0 ∧ s k₁ = c₁) ∨
          (x (D.mark k₂) = 0 ∧ s k₂ = c₂))]
    · rw [ind_zeroP hE]
      linarith only [h0,ind_nonneg ((x (D.mark k₁) = 0 ∧ s k₁ = c₁) ∨
        (x (D.mark k₂) = 0 ∧ s k₂ = c₂))]
  have he : D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) ≤
      D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
        ind ((x (D.mark k₁) = 0 ∧ s k₁ = c₁) ∨ (x (D.mark k₂) = 0 ∧ s k₂ = c₂)) +
          ind (D.value k₃ c₃ ∈ T.wit j b) * (samples J / 2) *
            (miss (D.mark j) x * miss (D.mark k₃) x)) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hpt x s
    rw [sum_add_distrib,← mul_sum,← mul_sum,coin_halfP] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (miss_bounds (D.mark j) x).1
    linarith only [h2]
  rw [D.E_add,D.E_mul,D.fair_two hh complete hj3] at he
  have hw7 := D.witness_designR hh complete c₁ c₂ h12 hj1 hj2
  rw [D.picked_exclR _ hh complete j b]
  have hdiv : D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) / (2 * samples J) ≤
      7/64 + ind (D.value k₃ c₃ ∈ T.wit j b) / 16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [he,hw7]
  linarith only [hdiv]

/-- Optional witnesses (Draft 8197–8205, 8356–8358): if the third witness is present with
probability at most `5/16`, the mixture of fixed rules is accepted with probability at least
`15/128` (the per-rule bounds of `accept_double_twoP`). -/
theorem accept_double_optP {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (T : Ω → PaperTests J A)
    (j : J) (b : Bool) (opt : Ω → Prop) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (hprob : ∑ ω, w ω * ind (opt ω) ≤ 5/16)
    (h : ∀ ω, 9/64 - ind (opt ω) * (1/16) ≤ D.pickedR (D.paperRule (T ω)) j b) :
    15/128 ≤ ∑ ω, w ω * D.pickedR (D.paperRule (T ω)) j b := by
  have := D.mix_picked_opt w (fun ω => D.paperRule (T ω)) opt j b (9/64) (1/16) hw hsum h
  linarith only [this,hprob]

/-- Double marks with forced partners `u, u'` and no remaining tests (Draft 8352–8355). -/
theorem accept_double_partnersP (hh : D.Distinct) (complete : D.Coordinates)
    (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J)
    (b : Bool) {mo qa qb : J} {bu ba bb : Bool} (hqa : D.ht qa < D.ht mo)
    (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hexcl : ∀ S ∈ T.excl j, D.mark mo ∈ S)
    (htests : ∀ c ∈ T.opp j b, D.mark j + c ∈ T.wit j b)
    (hwit : T.wit j b ⊆ {D.value mo bu, D.value mo (!bu)}) :
    15/128 ≤ D.pickedR (D.paperRule T) j b := by
  have hS := samples_pos (J := J)
  obtain ⟨-,hab⟩ := D.double_lowerP hh hqa hA hB
  have hbq : D.Below (D.ht mo) (D.value qa ba) := fun l hl => (D.top qa ba).1 l (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hA]
    constructor
    · intro l hl
      rw [map_add,(D.top mo bu).1 l hl,hbq l (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hmj : D.ht mo < D.ht j := D.lower_top htop (D.mark_lower j)
  have hjm : j ≠ mo := fun h => by rw [h] at hmj; exact lt_irrefl _ hmj
  have hja : j ≠ qa := fun h => by rw [h] at hmj; omega
  have hjb : j ≠ qb := fun h => by rw [h] at hmj; omega
  -- pointwise: `I_m`, or `S_A S_B` outside it
  have hpt : ∀ x s, ind (D.ExclAt (D.paperRule T) x s j b) ≤
      miss (D.mark mo) x + (1 - miss (D.mark mo) x) * (miss (D.mark qa) x *
        miss (D.mark qb) x * (ind (s qa = ba) * ind (s qb = bb))) := by
    intro x s
    have hm1 := miss_bounds (D.mark mo) x
    have hnn : 0 ≤ (1 - miss (D.mark mo) x) * (miss (D.mark qa) x * miss (D.mark qb) x *
        (ind (s qa = ba) * ind (s qb = bb))) :=
      mul_nonneg (by linarith only [hm1.2]) (mul_nonneg (mul_nonneg (miss_bounds _ x).1
        (miss_bounds _ x).1) (mul_nonneg (ind_nonneg _) (ind_nonneg _)))
    have h1 := ind_le_one (D.ExclAt (D.paperRule T) x s j b)
    by_cases hE : D.ExclAt (D.paperRule T) x s j b
    · by_cases hm0 : x (D.mark mo) = 0
      · have : miss (D.mark mo) x = 1 := by simp [miss,ind,hm0]
        rw [this]
        linarith only [h1]
      · rcases D.excl_doubleP hh T Δ hopp j b hqa hqb hA hB hexcl htests x s hE with
          ⟨w,hw,hF⟩|⟨hFA,hFB⟩
        · exfalso
          have hw' := hwit hw
          simp only [Finset.mem_insert,Finset.mem_singleton] at hw'
          rcases hw' with rfl|rfl
          · exact hm0 (D.falls_designP _ hF).1
          · exact hm0 (D.falls_designP _ hF).1
        · obtain ⟨ha1,ha2⟩ := D.falls_designP _ hFA
          obtain ⟨hb1,hb2⟩ := D.falls_designP _ hFB
          have e0 : miss (D.mark mo) x = 0 := by simp [miss,ind,hm0]
          have e1 : miss (D.mark qa) x * miss (D.mark qb) x *
              (ind (s qa = ba) * ind (s qb = bb)) = 1 := by
            simp [miss,ind,ha1,ha2,hb1,hb2]
          rw [e0,e1]
          linarith only [h1]
    · rw [ind_zeroP hE]
      linarith only [hm1.1,hnn]
  set g : Mask A → ℝ := fun x =>
    samples J / 4 * (miss (D.mark j) x * miss (D.mark qa) x * miss (D.mark qb) x) -
      samples J / 8 * (miss (D.mark j) x * miss (D.mark qa) x * miss (D.mark qb) x *
        miss (D.mark mo) x) -
      samples J / 8 * (miss (D.mark j) x * miss (D.mark qa) x * miss (D.mark qb) x *
        miss (D.mark mo) x) with hg
  have hsum : ∀ x, miss (D.mark j) x * ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b) ≤
      samples J * (miss (D.mark j) x * miss (D.mark mo) x) + g x := by
    intro x
    have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hpt x s
    have e0 : ∑ _s : J → Bool, miss (D.mark mo) x = samples J * miss (D.mark mo) x := by
      rw [← sum_oneP,sum_mul,one_mul]
    have e1 : ∑ s : J → Bool, (1 - miss (D.mark mo) x) * (miss (D.mark qa) x *
        miss (D.mark qb) x * (ind (s qa = ba) * ind (s qb = bb))) =
        (1 - miss (D.mark mo) x) * (miss (D.mark qa) x * miss (D.mark qb) x *
          (samples J / 4)) := by
      rw [← mul_sum,← mul_sum,coin_quarterP hab]
    rw [sum_add_distrib,e0,e1] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (miss_bounds (D.mark j) x).1
    simp only [hg]
    linarith only [h2]
  have he : D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) ≤
      D.E 0 (fun x => samples J * (miss (D.mark j) x * miss (D.mark mo) x) + g x) := by
    apply D.ev_mono 0 (fun _ => fair)
    exact hsum
  rw [D.E_add,D.E_mul,D.fair_two hh complete hjm] at he
  have hx : D.mark qb ≠ D.mark j + D.mark qa :=
    D.ne_sum_top htop (fun l hl => D.mark_lower qa l (by omega))
      (fun l hl => D.mark_lower qb l (by omega))
  have hgE := D.save_specP hh complete hja hjb hab hx (c := mo) (d := mo) (f := g)
    (fun x => le_refl _)
  rw [D.picked_exclR _ hh complete j b]
  have hdiv : D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) / (2 * samples J) ≤ 17/128 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [he,hgE]
  linarith only [hdiv]

end System
end Reservations.Selection
