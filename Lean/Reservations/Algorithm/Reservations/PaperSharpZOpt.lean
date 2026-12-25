import Reservations.PaperSharpZ

/-!
# The sharper lower-slot term with optional witnesses

Averaging over a third witness of weight at most 5/16 preserves the
7/128 bound when the two forced witnesses are noncomplementary.
Forced partners at a single owner use the joint lower-slot test.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1800000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def NoLowerPair (i k : J) : Prop :=
  ∀ p : D.Doubled i, D.mark p.k + D.mark p.l ≠ D.mark k ∧
    D.mark p.k + D.mark p.l ≠ D.mark i + D.mark k

variable [Fintype J]

theorem sharp_two_Z (hh : D.Distinct) (complete : D.Coordinates)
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
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j)
    (g : D.Regular) {k : J} (eqd : d = D.mark k)
    (nc : D.mark k₁ + D.mark k₂ ≠ D.mark k ∧ D.mark k₁ + D.mark k₂ ≠ D.mark j + D.mark k) :
    9 * samples J - 4 * ind (D.value k₃ c₃ ∈ T.wit j b) * samples J ≤
      128 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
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
  have jk : j ≠ k := fun e => hdj (eqd.trans (congrArg D.mark e.symm))
  have hW := D.design_improved hh g c₁ c₂ h12 hj1 hj2 jk nc.1 nc.2
  rw [← eqd] at hW
  unfold designPair at hW
  have h3 := D.E_halving_two complete (D.mark_below j) (D.mark_below k₃) hd
  rw [D.fair_two hh complete hj3] at h3
  have hid := D.picked_homR (D.paperRule T) hh complete j b hd hd0 hdj
  have hI := ind_nonneg (D.value k₃ c₃ ∈ T.wit j b)
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hI hS.le)
  linarith only [he,hW,hid,h5]

theorem sharp_opt_Z {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (T : Ω → PaperTests J A)
    (j : J) (b : Bool) (opt : Ω → Prop) {d : A} (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (hprob : ∑ ω, w ω * ind (opt ω) ≤ 5/16)
    (h : ∀ ω, 9 * samples J - 4 * ind (opt ω) * samples J ≤
      128 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule (T ω)) x (D.value j b))) :
    7 * samples J ≤ 128 * ∑ ω, w ω *
      D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule (T ω)) x (D.value j b)) := by
  have hS := samples_pos (J := J)
  have h1 : ∑ ω, w ω * (9 * samples J - 4 * ind (opt ω) * samples J) ≤ ∑ ω, w ω *
      (128 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule (T ω)) x (D.value j b))) :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)
  have h2 : ∑ ω, w ω * (9 * samples J - 4 * ind (opt ω) * samples J) =
      9 * samples J - 4 * (∑ ω, w ω * ind (opt ω)) * samples J := by
    rw [show (fun ω => w ω * (9 * samples J - 4 * ind (opt ω) * samples J)) =
        fun ω => 9 * samples J * w ω - (4 * samples J) * (w ω * ind (opt ω)) by funext ω; ring,
      sum_sub_distrib,← mul_sum,← mul_sum,hsum]
    ring
  have h3 : ∑ ω, w ω * (128 * D.E 0 (fun x => (1 - miss d x) *
      D.massR (D.paperRule (T ω)) x (D.value j b))) = 128 * ∑ ω, w ω *
        D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule (T ω)) x (D.value j b)) := by
    rw [mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  have h4 := mul_le_mul_of_nonneg_right hprob hS.le
  linarith only [h1,h2,h3,h4,hS]

theorem sharp_partners_Z (hh : D.Distinct) (complete : D.Coordinates)
    (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J)
    (b : Bool) {mo qa qb : J} {bu ba bb : Bool} (hqa : D.ht qa < D.ht mo)
    (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hexcl : ∀ S ∈ T.excl j, D.mark mo ∈ S)
    (htests : ∀ c ∈ T.opp j b, D.mark j + c ∈ T.wit j b)
    (hwit : T.wit j b ⊆ {D.value mo bu, D.value mo (!bu)})
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j) :
    7 * samples J ≤
      128 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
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

end Reservations.Selection.System
