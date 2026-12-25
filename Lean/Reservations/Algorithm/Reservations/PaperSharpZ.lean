import Reservations.PaperHighResidual

/-!
# The sharper lower-slot term in §13

The XOR identity applied with the two marks reversed reduces the
witness charge from 1/8 to 7/64. Each remaining opposite test still
costs at most 1/64. These are the marked-coin versions of the
single and double acceptance bounds with a noncomplementary pair.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1600000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def NoComplement (i k : J) : Prop :=
  ∀ {m a : J} {u v : Bool}, D.ht a < D.ht m → D.mark i = D.value m u + D.value a v →
    D.mark m + D.mark a ≠ D.mark k ∧ D.mark m + D.mark a ≠ D.mark i + D.mark k

variable [Fintype J]

theorem sharp_single_Z (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qo : J}
    {bu ba : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j)
    (g : D.Regular) {k : J} (eqd : d = D.mark k) (nc : D.NoComplement j k)
    (hcost : ∀ c ∈ T.opp j b, 64 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x *
      ∑ s : J → Bool, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))))) ≤
          samples J) :
    7 * samples J ≤
      128 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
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
  have jk : j ≠ k := fun e => hdj (eqd.trans (congrArg D.mark e.symm))
  have hW := D.design_improved hh g bu ba hmq hjm hjq jk
    (nc hqm hrep).1 (nc hqm hrep).2
  rw [← eqd] at hW
  unfold designPair at hW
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

theorem sharp_single_Z_all (hh : D.Distinct) (complete : D.Coordinates)
    (T : PaperTests J A) (h3 : D.Claim3EstOpen T) (Δ : D.DescentM)
    (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qo : J} {bu ba : Bool}
    (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hsingle : ¬D.Double j) (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    (hadj : D.value mo (!bu) ∈ T.opp j b →
      D.Represented (D.mark mo + D.value qo ba) → D.mark mo + D.value qo ba ∈ Δ.H)
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j)
    (g : D.Regular) {k : J} (eqd : d = D.mark k) (nc : D.NoComplement j k)
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qo ba) ∨
      c = D.value mo (!bu) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e)) :
    7 * samples J ≤
      128 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
  have htop : D.Top (D.ht mo) (D.mark j) := D.repr_top bu ba hqm hrep
  have hww : D.mark j + D.value mo (!bu) = D.mark mo + D.value qo ba := by
    rw [hrep, ← D.partner mo bu]
    abel
  refine D.sharp_single_Z hh complete T Δ hopp j b hqm hrep hwit hexcl hd hd0 hdj g eqd nc
    fun c hc => ?_
  rcases hcases c hc with ⟨t,e,hmt,htj,rfl⟩|hw|rfl|⟨t,e,htm,rfl⟩
  · exact D.high_opp_homR _ hh complete htop hmt htj e hd _
  · have hzero : ∀ x, (1 - miss d x) * (miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
          ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) = 0 := by
      intro x
      rw [sum_eq_zero (fun s _ => ind_zeroP (D.opp_witness_zeroR _ x s hw)), mul_zero, mul_zero]
    simp only [hzero, D.E_const]
    linarith only [samples_pos (J := J)]
  · by_cases hrp : D.Represented (D.mark mo + D.value qo ba)
    · have hH := hadj hc hrp
      obtain ⟨o1,o2,c1,c2,h12,hwr⟩ := hrp
      rw [hwr] at hH
      exact D.partner_rep_homR hh complete T Δ hopp hqm hrep h12 (hww.trans hwr) hH hd
    · exact D.partner_unrep_homP complete hh T h3 hqm hrep hsingle hrp hd
  · exact D.low_opp_homR _ hh complete hqm hrep htm
      (D.single_Z_ne_zero hqm hrep hsingle htm) hd

theorem sharp_single_Z_of (hh : D.Distinct) (complete : D.Coordinates) {T : PaperTests J A}
    (P : D.DescentA T) (h3 : D.Claim3EstOpen T) {j : J} (q : D.SinglePair j) (b : Bool)
    (hs : D.SingleShapesP T q b) {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0)
    (hdj : d ≠ D.mark j)
    (g : D.Regular) {k : J} (eqd : d = D.mark k) (nc : D.NoComplement j k) :
    7 * samples J ≤
      128 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
  obtain ⟨hwit,hexcl,hslots⟩ := hs
  have hrep : D.mark j = D.value q.k q.c + D.value q.i q.b := q.pair.trans (add_comm _ _)
  refine D.sharp_single_Z_all hh complete T h3 P.toDescentM P.hopp j b q.earlier hrep
    q.single hwit hexcl (P.hadj j q.k q.i q.c q.b q.earlier hrep q.single b) hd hd0 hdj g eqd nc
    fun c hc => ?_
  obtain ⟨t,e,htj,rfl⟩ := hslots c hc
  rcases lt_trichotomy (D.ht q.k) (D.ht t) with hlt|heq|hgt
  · exact Or.inl ⟨t,e,hlt,htj,rfl⟩
  · have hkt : q.k = t := D.inj heq
    subst hkt
    by_cases he : e = q.c
    · subst he
      exact Or.inr (Or.inl (Or.inr (sum_cancelP hrep)))
    · rw [bool_neP he]
      exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr ⟨t,e,hgt,rfl⟩))

theorem sharp_double_Z (hh : D.Distinct) (complete : D.Coordinates)
    (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J)
    (b : Bool) {mo qa qb : J} {bu ba bb : Bool} (hqa : D.ht qa < D.ht mo)
    (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hexcl : ∀ S ∈ T.excl j, D.mark mo ∈ S)
    (hwit : T.wit j b ⊆ {D.value mo bu, D.value qa ba})
    {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hdj : d ≠ D.mark j)
    (g : D.Regular) {k : J} (eqd : d = D.mark k) (nc : D.NoComplement j k)
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qa ba) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e ∧ D.value qb bb + D.value t e ≠ 0)) :
    7 * samples J ≤
      128 * D.E 0 (fun x => (1 - miss d x) * D.massR (D.paperRule T) x (D.value j b)) := by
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
  have jk : j ≠ k := fun e => hdj (eqd.trans (congrArg D.mark e.symm))
  have hW := D.design_improved hh g bu ba hmq hjm hjq jk
    (nc hqa hA).1 (nc hqa hA).2
  rw [← eqd] at hW
  unfold designPair at hW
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

end Reservations.Selection.System
