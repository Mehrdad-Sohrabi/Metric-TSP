import Reservations.PaperCat0All

/-!
# Category 0 with a doubly represented lower owner

In the homogeneous conditioning in §13, keep the two witness
designations together. The remaining tests can be charged at their
unconditional mass. This proves each branch of the double table,
including the optional witness coin.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

def IndepAt (j m : J) : Prop :=
  D.ht j < D.ht m ∧ ∀ o, D.ht o < D.ht j → D.mark m ≠ D.mark j + D.mark o

omit [Fintype J] in
theorem IndepAt.free {D : System I J A} {j m o : J}
    (H : D.IndepAt j m) (ho : D.ht o < D.ht j) :
    D.mark o ≠ D.mark m + D.mark j := by
  intro e
  apply H.2 o ho
  rw [e,add_left_comm,double_zero,add_zero]

omit [Fintype J] in
theorem ht_ne {j i : J} (h : D.ht i < D.ht j) : j ≠ i :=
  fun e => h.ne (congrArg D.ht e.symm)

theorem aside_pair (hh : D.Distinct) (complete : D.Coordinates)
    {j m i k : J} (H : D.IndepAt j m) (hi : D.ht i < D.ht j)
    (hk : D.ht k < D.ht j) (hne : i ≠ k) (b c : Bool) :
    64 * D.E 0 (fun x => miss (D.mark m) x * (miss (D.mark j) x * ∑ s : J → Bool,
      ind ((x (D.mark i) = 0 ∧ s i = b) ∨ (x (D.mark k) = 0 ∧ s k = c)))) ≤
        7 * samples J :=
  D.witness_design_mP hh complete b c hne (D.ht_ne hi) (D.ht_ne hk) (D.ht_ne H.1)
    (D.ht_ne (hi.trans H.1)) (D.ht_ne (hk.trans H.1)) (H.free hi) (H.free hk)

theorem aside_cost (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    {j m : J} (H : D.IndepAt j m) (b : Bool) (V C : Mask A → ℝ)
    (hc : ∀ x, 0 ≤ C x)
    (bounds : ∀ x, miss (D.mark j) x * (∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) ≤
      V x + C x) :
    samples J / 4 - D.E 0 (fun x => miss (D.mark m) x * V x) - D.E 0 C ≤
      2 * D.E 0 (fun x => miss (D.mark m) x * D.massR (D.paperRule T) x (D.value j b)) := by
  have hpt : ∀ x, 2 * D.massR (D.paperRule T) x (D.value j b) =
      miss (D.mark j) x * samples J -
        miss (D.mark j) x * ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b) := by
    intro x
    rw [D.mass_pairR _ x _ j]
    rw [sum_congr rfl (fun s _ => by
      rw [D.slot_pairedR _ x s j b,D.ind_allowedAt _ x s j b])]
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,samples]
    ring
  have h : D.E 0 (fun x => miss (D.mark m) x * miss (D.mark j) x * samples J -
      miss (D.mark m) x * V x - C x) ≤
      D.E 0 (fun x => 2 * (miss (D.mark m) x * D.massR (D.paperRule T) x (D.value j b))) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    rw [mul_left_comm (2:ℝ),hpt]
    have hm := miss_bounds (D.mark m) x
    linarith only [mul_le_mul_of_nonneg_left (bounds x) hm.1,
      mul_le_of_le_one_left (hc x) hm.2]
  rw [D.E_sub,D.E_sub,D.E_mul',D.fair_two hh complete (D.ht_ne H.1),D.E_mul] at h
  linarith only [h]

theorem aside_double_rep (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qa qb : J}
    {bu ba bb : Bool} (hqa : D.ht qa < D.ht mo) (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hexcl : ∀ S ∈ T.excl j, D.mark mo ∈ S)
    (hwit : T.wit j b ⊆ {D.value mo bu, D.value qa ba})
    {m : J} (H : D.IndepAt j m)
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qa ba) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e ∧ D.value qb bb + D.value t e ≠ 0)) :
    5 * samples J / 128 ≤ D.E 0 (fun x => miss (D.mark m) x * D.massR (D.paperRule T) x (D.value j b)) := by
  have hS := samples_pos (J := J)
  have hbq : D.Below (D.ht mo) (D.value qa ba) := fun l hl => (D.top qa ba).1 l (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hA]
    constructor
    · intro l hl
      rw [map_add,(D.top mo bu).1 l hl,hbq l (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hmj : D.ht mo < D.ht j := D.lower_top htop (D.mark_lower j)
  have hmq : mo ≠ qa := fun h => by rw [h] at hqa; exact lt_irrefl _ hqa
  let V := fun x : Mask A => miss (D.mark j) x * ∑ s : J → Bool,
    ind ((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))
  let C := fun x : Mask A => ∑ c ∈ T.opp j b, miss (D.mark j) x * ∑ s : J → Bool,
    ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
      D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
      ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba)))
  have he := D.aside_cost hh complete T H b V C
    (fun x => sum_nonneg fun _ _ => mul_nonneg (miss_bounds _ _).1
      (sum_nonneg fun _ _ => ind_nonneg _)) (by
    intro x
    unfold V C
    rw [← mul_sum,sum_comm,← mul_add,← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
      D.excl_double_repP hh T Δ hopp j b hqa hqb hA hB hexcl hwit x s) (miss_bounds _ x).1)
  unfold V C at he
  rw [D.E_sum] at he
  have hw7 := D.aside_pair hh complete H hmj (hqa.trans hmj) hmq bu ba
  have hsumopp : ∑ c ∈ T.opp j b, D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba)))) ≤
      3 * samples J / 64 := by
    have h1 : ∑ c ∈ T.opp j b, D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba)))) ≤
        ∑ c ∈ T.opp j b, 3 * samples J / 128 :=
      Finset.sum_le_sum fun c hc => by
        have hc' : 128 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
            ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
              D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
              ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba)))) ≤
            3 * samples J := by
          rcases hcases c hc with ⟨t,e,hmt,htj,rfl⟩|hw|⟨t,e,htm,rfl,hY0⟩
          · exact D.opp_highR _ hh complete hqa hA hmt htj
          · have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
                ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
                  D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
                  ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))) = 0 := by
              intro x
              rw [sum_eq_zero (fun s _ => ind_zeroP (D.opp_witness_zeroR _ x s hw)),mul_zero]
            simp only [hzero,D.E_const]
            linarith only [hS]
          · exact D.opp_low_doubleP hh complete T Δ hopp hqa hqb hA hB htm hY0
        linarith only [hc']
    rw [Finset.sum_const,nsmul_eq_mul] at h1
    have h3 : ((T.opp j b).card : ℝ) ≤ 2 := by exact_mod_cast T.opp_two j b
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ 3 * samples J / 128)
    linarith only [h1,h4]
  linarith only [he,hw7,hsumopp,hS]

theorem aside_double_two (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qa qb : J}
    {bu ba bb : Bool} (hqa : D.ht qa < D.ht mo) (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hexcl : ∀ S ∈ T.excl j, D.mark mo ∈ S)
    (htests : ∀ c ∈ T.opp j b, D.mark j + c ∈ T.wit j b)
    {k₁ k₂ k₃ : J} {c₁ c₂ c₃ : Bool} (h12 : k₁ ≠ k₂) 
    (hj1 : D.ht k₁ < D.ht j) (hj2 : D.ht k₂ < D.ht j) {m : J} (H : D.IndepAt j m)
    (hj3 : j ≠ k₃)
    (hwit : T.wit j b ⊆ {D.value k₁ c₁, D.value k₂ c₂, D.value k₃ c₃})
    (hcov : D.value qa ba ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A) ∨
      D.value qb bb ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A)) :
    9 * samples J / 128 - ind (D.value k₃ c₃ ∈ T.wit j b) * (samples J / 16) ≤
      D.E 0 (fun x => miss (D.mark m) x * D.massR (D.paperRule T) x (D.value j b)) := by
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

  let V := fun x : Mask A => miss (D.mark j) x * ∑ s : J → Bool,
    ind ((x (D.mark k₁) = 0 ∧ s k₁ = c₁) ∨ (x (D.mark k₂) = 0 ∧ s k₂ = c₂))
  let C := fun x : Mask A => ind (D.value k₃ c₃ ∈ T.wit j b) * (samples J / 2) *
    (miss (D.mark j) x * miss (D.mark k₃) x)
  have he := D.aside_cost hh complete T H b V C
    (fun x => mul_nonneg (mul_nonneg (ind_nonneg _) (by exact div_nonneg samples_pos.le (by norm_num)))
      (mul_nonneg (miss_bounds _ _).1 (miss_bounds _ _).1)) (by
    intro x
    unfold V C
    have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hpt x s
    rw [sum_add_distrib,← mul_sum,← mul_sum,coin_halfP] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (miss_bounds (D.mark j) x).1
    linarith only [h2])
  unfold V C at he
  rw [D.E_mul,D.fair_two hh complete hj3] at he
  have hw7 := D.aside_pair hh complete H hj1 hj2 h12 c₁ c₂
  linarith only [he,hw7]

theorem aside_double_partners (hh : D.Distinct) (complete : D.Coordinates)
    (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J)
    (b : Bool) {mo qa qb : J} {bu ba bb : Bool} (hqa : D.ht qa < D.ht mo)
    (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hexcl : ∀ S ∈ T.excl j, D.mark mo ∈ S)
    (htests : ∀ c ∈ T.opp j b, D.mark j + c ∈ T.wit j b)
    (hwit : T.wit j b ⊆ {D.value mo bu, D.value mo (!bu)})
    {m : J} (H : D.IndepAt j m) :
    5 * samples J / 128 ≤ D.E 0 (fun x => miss (D.mark m) x * D.massR (D.paperRule T) x (D.value j b)) := by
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
  have gn (x) : 0 ≤ g x := by
    have h := mul_nonneg (mul_nonneg (mul_nonneg (miss_bounds (D.mark j) x).1
      (miss_bounds (D.mark qa) x).1) (miss_bounds (D.mark qb) x).1)
      (sub_nonneg.mpr (miss_bounds (D.mark mo) x).2)
    simp only [hg]
    linarith only [mul_nonneg h hS.le]
  have he := D.aside_cost hh complete T H b
    (fun x => samples J * (miss (D.mark j) x * miss (D.mark mo) x)) g gn hsum
  have h3 := D.fair_three hh complete (D.ht_ne H.1) (D.ht_ne (hmj.trans H.1)) hjm (H.free hmj)
  have hEq : D.E 0 (fun x => miss (D.mark m) x *
      (samples J * (miss (D.mark j) x * miss (D.mark mo) x))) = samples J / 8 := by
    simp only [mul_left_comm _ (samples J),← mul_assoc (miss (D.mark m) _) (miss (D.mark j) _),
      D.E_mul,h3]
    ring
  rw [hEq] at he
  have hx : D.mark qb ≠ D.mark j + D.mark qa :=
    D.ne_sum_top htop (fun l hl => D.mark_lower qa l (by omega))
      (fun l hl => D.mark_lower qb l (by omega))
  have hgE := D.save_specP hh complete hja hjb hab hx (c := mo) (d := mo) (f := g)
    (fun x => le_refl _)
  linarith only [he,hgE,hS]

end Reservations.Selection.System
