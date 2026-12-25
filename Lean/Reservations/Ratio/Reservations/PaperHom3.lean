import Reservations.PaperHom2

/-!
# sig:hom, part 3: double marks with the extra equation

`E(F(p) | [d]_x = 1) ≥ 3/32`, in the form `3 S ≤ 64 E[(1 - miss_d) massR(p)]`, for the double
configurations of `PaperDouble` and `PaperDoubleRep` (Draft 8371–8383, 8413–8421):

* `accept_double_two_homP`: two witnesses at distinct indices (cost `1/2` with the extra
  equation) and a possible third optional one (at most `1/4` more): per rule
  `32 E[(1 - miss_d) massR(p)] ≥ 2S - [third present] S`.
* `accept_double_opt_homP`: optional witness with probability at most `5/16`: `≥ 3/32`
  (total `1/2 + 5/64 ≤ 10/16`).
* `accept_double_partners_homP`: forced partners, `1/2 + 1/16`.
* `accept_double_rep_homP`: witnesses `u, A` with remaining tests, `1/2 + 2/16`; the test below
  `m` is `low_opp_homR`, since `h_m + A + b = B + b`.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)
variable [Fintype J]

/-- Double marks with two witnesses at distinct indices (and possibly a third), no remaining
tests, with the extra equation, for a fixed rule. -/
theorem accept_double_two_homP (hh : D.Distinct) (complete : D.Coordinates)
    (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J)
    (b : Bool) {mo qa qb : J} {bu ba bb : Bool} (hqa : D.ht qa < D.ht mo)
    (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hexcl : ∀ S ∈ T.excl j, D.mark mo ∈ S)
    (htests : ∀ c ∈ T.opp j b, D.mark j + c ∈ T.wit j b)
    {k₁ k₂ k₃ : J} {c₁ c₂ c₃ : Bool} (h12 : k₁ ≠ k₂) (hj1 : j ≠ k₁) (hj2 : j ≠ k₂)
    (hj3 : j ≠ k₃)
    (hwit : T.wit j b ⊆ {D.value k₁ c₁, D.value k₂ c₂, D.value k₃ c₃})
    (hcov : D.value qa ba ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A) ∨
      D.value qb bb ∈ ({D.value k₁ c₁, D.value k₂ c₂} : Finset A))
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j) :
    2 * samples J - ind (D.value k₃ c₃ ∈ T.wit j b) * samples J ≤
      32 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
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
  have he : D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b))) ≤
      D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
        ind ((x (D.mark k₁) = 0 ∧ s k₁ = c₁) ∨ (x (D.mark k₂) = 0 ∧ s k₂ = c₂))) +
          ind (D.value k₃ c₃ ∈ T.wit j b) * (samples J / 2) *
            (miss (D.mark j) x * miss (D.mark k₃) x -
              miss (D.mark j) x * miss (D.mark k₃) x * miss d x)) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hpt x s
    rw [sum_add_distrib,← mul_sum,← mul_sum,coin_halfP] at h1
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (by linarith only [(miss_bounds d x).2] : (0:ℝ) ≤ 1 - miss d x)
        (miss_bounds (D.mark j) x).1)
    linarith only [h2]
  rw [D.E_add,D.E_mul,D.E_sub,D.fair_two hh complete hj3] at he
  have hW := D.witness_design_homR hh complete c₁ c₂ h12 hj1 hj2 hd
  have h3 := D.E_halving_two complete (D.mark_below j) (D.mark_below k₃) hd
  rw [D.fair_two hh complete hj3] at h3
  have hid := D.picked_homR (D.paperRule T) hh complete j b hd hd0 hdj
  have hI := ind_nonneg (D.value k₃ c₃ ∈ T.wit j b)
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hI hS.le)
  linarith only [he,hW,hid,h5]

/-- Optional witnesses with the extra equation: `E(F(p) | [d]_x = 1) ≥ 3/32` for the mixture,
in the form `3 S ≤ 64 Σ_ω w_ω E[(1 - miss_d) massR_ω(p)]`. -/
theorem accept_double_opt_homP {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (T : Ω → PaperTests J A)
    (j : J) (b : Bool) (opt : Ω → Prop) {d : A} (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (hprob : ∑ ω, w ω * ind (opt ω) ≤ 5/16)
    (h : ∀ ω, 2 * samples J - ind (opt ω) * samples J ≤
      32 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule (T ω)) x (D.value j b))) :
    3 * samples J ≤ 64 * ∑ ω, w ω *
      D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule (T ω)) x (D.value j b)) := by
  have hS := samples_pos (J := J)
  have h1 : ∑ ω, w ω * (2 * samples J - ind (opt ω) * samples J) ≤ ∑ ω, w ω *
      (32 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule (T ω)) x (D.value j b))) :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)
  have h2 : ∑ ω, w ω * (2 * samples J - ind (opt ω) * samples J) =
      2 * samples J - (∑ ω, w ω * ind (opt ω)) * samples J := by
    rw [show (fun ω => w ω * (2 * samples J - ind (opt ω) * samples J)) =
        fun ω => 2 * samples J * w ω - samples J * (w ω * ind (opt ω)) by funext ω; ring,
      sum_sub_distrib,← mul_sum,← mul_sum,hsum]
    ring
  have h3 : ∑ ω, w ω * (32 * D.E 0 (fun x => (1 - miss d x) *
      D.massR (D.paperRule (T ω)) x (D.value j b))) = 32 * ∑ ω, w ω *
        D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule (T ω)) x (D.value j b)) := by
    rw [mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  have h4 := mul_le_mul_of_nonneg_right hprob hS.le
  linarith only [h1,h2,h3,h4,hS]

/-- Double marks with forced partners, with the extra equation: `1/2 + 1/16`. -/
theorem accept_double_partners_homP (hh : D.Distinct) (complete : D.Coordinates)
    (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J)
    (b : Bool) {mo qa qb : J} {bu ba bb : Bool} (hqa : D.ht qa < D.ht mo)
    (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hexcl : ∀ S ∈ T.excl j, D.mark mo ∈ S)
    (htests : ∀ c ∈ T.opp j b, D.mark j + c ∈ T.wit j b)
    (hwit : T.wit j b ⊆ {D.value mo bu, D.value mo (!bu)})
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j) :
    3 * samples J ≤
      64 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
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
  have hpt : ∀ x s, ind (D.ExclAt (D.paperRule T) x s j b) ≤
      miss (D.mark mo) x + (miss (D.mark qa) x * miss (D.mark qb) x *
        (ind (s qa = ba) * ind (s qb = bb))) := by
    intro x s
    have hm1 := miss_bounds (D.mark mo) x
    have hnn : 0 ≤ miss (D.mark qa) x * miss (D.mark qb) x *
        (ind (s qa = ba) * ind (s qb = bb)) :=
      mul_nonneg (mul_nonneg (miss_bounds _ x).1 (miss_bounds _ x).1)
        (mul_nonneg (ind_nonneg _) (ind_nonneg _))
    have h1 := ind_le_one (D.ExclAt (D.paperRule T) x s j b)
    by_cases hE : D.ExclAt (D.paperRule T) x s j b
    · by_cases hm0 : x (D.mark mo) = 0
      · have : miss (D.mark mo) x = 1 := by simp [miss,ind,hm0]
        rw [this]
        linarith only [h1,hnn]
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
          have e1 : miss (D.mark qa) x * miss (D.mark qb) x *
              (ind (s qa = ba) * ind (s qb = bb)) = 1 := by
            simp [miss,ind,ha1,ha2,hb1,hb2]
          rw [e1]
          linarith only [h1,hm1.1]
    · rw [ind_zeroP hE]
      linarith only [hm1.1,hnn]
  -- the `I_m` part
  have hI : 8 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * miss (D.mark mo) x)) ≤ 1 := by
    have e : (fun x => (1 - miss d x) * (miss (D.mark j) x * miss (D.mark mo) x)) =
        fun x => miss (D.mark j) x * miss (D.mark mo) x -
          miss (D.mark j) x * miss (D.mark mo) x * miss d x := by
      funext x
      ring
    rw [e,D.E_sub,D.fair_two hh complete hjm]
    have h3 := D.E_halving_two complete (D.mark_below j) (D.mark_below mo) hd
    rw [D.fair_two hh complete hjm] at h3
    linarith only [h3]
  -- the `R_j` part
  have hR := D.save_homP hh complete hja hjb hab
    (D.ne_sum_top htop (fun l hl => D.mark_lower qa l (by omega))
      (fun l hl => D.mark_lower qb l (by omega))) hd
    (f := fun x => (1 - miss d x) * (samples J / 4 * (miss (D.mark j) x * miss (D.mark qa) x *
      miss (D.mark qb) x))) (fun x => by nlinarith [(miss_bounds d x).1])
  have he : D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b))) ≤
      D.E 0 (fun x => samples J * ((1 - miss d x) * (miss (D.mark j) x * miss (D.mark mo) x)) +
        (1 - miss d x) * (samples J / 4 * (miss (D.mark j) x * miss (D.mark qa) x *
          miss (D.mark qb) x))) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hpt x s
    have e0 : ∑ _s : J → Bool, miss (D.mark mo) x = samples J * miss (D.mark mo) x := by
      rw [← sum_oneP,sum_mul,one_mul]
    rw [sum_add_distrib,e0,← mul_sum,coin_quarterP hab] at h1
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (by linarith only [(miss_bounds d x).2] : (0:ℝ) ≤ 1 - miss d x)
        (miss_bounds (D.mark j) x).1)
    linarith only [h2]
  rw [D.E_add,D.E_mul] at he
  have hid := D.picked_homR (D.paperRule T) hh complete j b hd hd0 hdj
  nlinarith

/-- Double marks with witnesses `u, A` and remaining tests, with the extra equation:
`1/2 + 2/16`. -/
theorem accept_double_rep_homP (hh : D.Distinct) (complete : D.Coordinates)
    (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J)
    (b : Bool) {mo qa qb : J} {bu ba bb : Bool} (hqa : D.ht qa < D.ht mo)
    (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hexcl : ∀ S ∈ T.excl j, D.mark mo ∈ S)
    (hwit : T.wit j b ⊆ {D.value mo bu, D.value qa ba})
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j)
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qa ba) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e ∧ D.value qb bb + D.value t e ≠ 0)) :
    3 * samples J ≤
      64 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
  have hS := samples_pos (J := J)
  obtain ⟨hm,-⟩ := D.double_lowerP hh hqa hA hB
  have hbq : D.Below (D.ht mo) (D.value qa ba) := fun l hl => (D.top qa ba).1 l (by omega)
  have htop : D.Top (D.ht mo) (D.mark j) := by
    rw [hA]
    constructor
    · intro l hl
      rw [map_add,(D.top mo bu).1 l hl,hbq l (by omega),zero_add]
    · rw [map_add,(D.top mo bu).2,hbq _ le_rfl,add_zero]
  have hmj : D.ht mo < D.ht j := D.lower_top htop (D.mark_lower j)
  have hmq : mo ≠ qa := fun h => by rw [h] at hqa; exact lt_irrefl _ hqa
  have hjm : j ≠ mo := fun h => by rw [h] at hmj; exact lt_irrefl _ hmj
  have hjq : j ≠ qa := fun h => by rw [h] at hmj; omega
  have he : D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b))) ≤
      D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
        ind ((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))) +
        ∑ c ∈ T.opp j b, (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))))) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have hdx : 0 ≤ (1 - miss d x) * miss (D.mark j) x :=
      mul_nonneg (by linarith only [(miss_bounds d x).2]) (miss_bounds _ x).1
    have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) =>
      D.excl_double_repP hh T Δ hopp j b hqa hqb hA hB hexcl hwit x s
    rw [sum_add_distrib,sum_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hdx
    have e1 : ∑ c ∈ T.opp j b, (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba)))) =
        (1 - miss d x) * miss (D.mark j) x * ∑ c ∈ T.opp j b, ∑ s : J → Bool,
          ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))) := by
      rw [mul_sum]
      exact sum_congr rfl fun c _ => by ring
    rw [e1]
    linarith only [h2]
  rw [D.E_add,D.E_sum] at he
  have hW := D.witness_design_homR hh complete bu ba hmq hjm hjq hd
  have hsumopp : ∑ c ∈ T.opp j b, D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
      ∑ s : J → Bool, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))))) ≤
      samples J / 32 := by
    have h1 : ∑ c ∈ T.opp j b, D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
        ∑ s : J → Bool, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))))) ≤
        ∑ c ∈ T.opp j b, samples J / 64 :=
      Finset.sum_le_sum fun c hc => by
        have hc' : 64 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
            ∑ s : J → Bool, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
              D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
              ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qa) = 0 ∧ s qa = ba))))) ≤
            samples J := by
          rcases hcases c hc with ⟨t,e,hmt,htj,rfl⟩|hw|⟨t,e,htm,rfl,hY0⟩
          · exact D.high_opp_homR _ hh complete htop hmt htj e hd _
          · have hzero : ∀ x, (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
                ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
                  D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
                  ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨
                    (x (D.mark qa) = 0 ∧ s qa = ba)))) = 0 := by
              intro x
              rw [sum_eq_zero (fun s _ => ind_zeroP (D.opp_witness_zeroR _ x s hw)),mul_zero,
                mul_zero]
            simp only [hzero,D.E_const]
            linarith only [hS]
          · have hZ0 : D.mark mo + D.value qa ba + D.value t e ≠ 0 := by
              rw [hm,add_assoc (D.value qa ba),add_comm (D.value qb bb) (D.value qa ba),
                ← add_assoc,double_zero,zero_add]
              exact hY0
            exact D.low_opp_homR _ hh complete hqa hA htm hZ0 hd
        linarith only [hc']
    rw [Finset.sum_const,nsmul_eq_mul] at h1
    have h3 : ((T.opp j b).card : ℝ) ≤ 2 := by exact_mod_cast T.opp_two j b
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith only [hS] : (0:ℝ) ≤ samples J / 64)
    linarith only [h1,h4]
  have hid := D.picked_homR (D.paperRule T) hh complete j b hd hd0 hdj
  linarith only [he,hW,hsumopp,hid]

end System
end Reservations.Selection
