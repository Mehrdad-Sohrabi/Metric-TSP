import Reservations.PaperPositiveUnrep

/-!
# A homogeneous equation and the two mandatory witness bits in §13

A nonzero unrepresented row distinct from all earlier marks does not
force either mandatory witness. The partner identity converts any
purported forcing relation into a representation of the extra row.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

structure ZeroRow (j : J) (d : A) : Prop where
  low : D.Below D.n d
  nz : d ≠ 0
  diff : ∀ i, D.ht i ≤ D.ht j → d ≠ D.mark i
  out : ¬D.Represented d

theorem ZeroRow.free {D : System I J A} {j i k : J} {d : A}
    (H : D.ZeroRow j d) {b c : Bool} (hne : i ≠ k)
    (e : D.mark j = D.value i b + D.value k c) :
    D.mark i ≠ d + D.mark j := by
  intro h
  have eq : d = D.value i (!b) + D.value k c := by
    calc
      d = D.mark i + D.mark j := by rw [h,add_assoc,double_zero,add_zero]
      _ = D.value i (!b) + D.value k c := by
        rw [e,←D.partner i b,add_add_add_comm,double_zero,zero_add]
  apply H.out
  rcases lt_or_gt_of_ne (fun h => hne (D.inj h) : D.ht i ≠ D.ht k) with h|h
  · exact ⟨_,_,_,_,h,eq.trans (add_comm _ _)⟩
  exact ⟨_,_,_,_,h,eq⟩

variable [Fintype J]

theorem witness_design_zero (hh : D.Distinct) (complete : D.Coordinates) {i mo qo : J} {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0)
    (bu ba : Bool) (hmq : mo ≠ qo) (him : i ≠ mo) (hiq : i ≠ qo) (hmi : d ≠ D.mark i) (hmm : d ≠ D.mark mo)
    (hmqq : d ≠ D.mark qo) (hf1 : D.mark mo ≠ d + D.mark i)
    (hf2 : D.mark qo ≠ d + D.mark i) :
    64 * D.E 0 (fun x => miss d x * (miss (D.mark i) x * ∑ s : J → Bool,
      ind ((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) ≤
        7 * samples J := by
  have hpt : ∀ x, miss d x * (miss (D.mark i) x * ∑ s : J → Bool,
      ind ((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) =
      samples J / 2 * (miss d x * miss (D.mark i) x * miss (D.mark mo) x) +
      samples J / 2 * (miss d x * miss (D.mark i) x * miss (D.mark qo) x) -
      samples J / 4 * (miss d x * miss (D.mark i) x * miss (D.mark mo) x *
        miss (D.mark qo) x) := by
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
    D.fair_three_row hh complete hd hd0 hmi hmm him hf1,D.fair_three_row hh complete hd hd0 hmi hmqq hiq hf2]
  have h3 := D.E_halving_three complete hd (D.mark_below i) (D.mark_below mo)
    (D.mark_below qo)
  rw [D.fair_three_row hh complete hd hd0 hmi hmm him hf1] at h3
  have hS := samples_pos (J := J)
  nlinarith

/-- The special union given `I_m = I_i = 1`: conditional cost `1/2`. -/
theorem specW_cost_zero (hh : D.Distinct) (complete : D.Coordinates) {i mo qo : J} {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0)
    (bu ba : Bool) (hmq : mo ≠ qo) (him : i ≠ mo) (hiq : i ≠ qo) (hmi : d ≠ D.mark i) (hmm : d ≠ D.mark mo)
    (hmqq : d ≠ D.mark qo) (hf1 : D.mark mo ≠ d + D.mark i)
    (hf2 : D.mark qo ≠ d + D.mark i) :
    D.E 0 (fun x => miss d x * (miss (D.mark i) x * ∑ s : J → Bool,
      ind (D.SpecW x s mo qo bu ba))) = samples J / 8 := by
  have hpt : ∀ x, miss d x * (miss (D.mark i) x * ∑ s : J → Bool,
      ind (D.SpecW x s mo qo bu ba)) =
      samples J / 2 * (miss d x * miss (D.mark i) x * miss (D.mark mo) x) +
      samples J / 2 * (miss d x * miss (D.mark i) x * miss (D.mark qo) x) := by
    intro x
    rw [D.specW_sum x bu ba hmq]
    ring
  rw [funext hpt,D.E_add,D.E_mul,D.E_mul,
    D.fair_three_row hh complete hd hd0 hmi hmm him hf1,D.fair_three_row hh complete hd hd0 hmi hmqq hiq hf2]
  ring

/-- **The `a` side for a single `h_k`** (Draft 8490–8495): with `I_m = 1` independent of the
witness masks (`h_m ≠ h_k + h_q` for both witness indices `q`),
`E[I_m massR(a)] ≥ 6 S/128`, i.e. `E(F(a) | I_m = 1) ≥ 3/32 ≥ 5/64`. -/
theorem aside_single_zero (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (k : J) (b : Bool) {mo qo : J}
    {bu ba : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark k = D.value mo bu + D.value qo ba)
    (hS : D.SideDataP T k b mo qo bu ba) {d : A} (hd : D.Below D.n d) (hd0 : d ≠ 0) (hmi : d ≠ D.mark k) (hmm : d ≠ D.mark mo)
    (hmqq : d ≠ D.mark qo) (hf1 : D.mark mo ≠ d + D.mark k)
    (hf2 : D.mark qo ≠ d + D.mark k) :
    6 * samples J / 128 ≤
      D.E 0 (fun x => miss d x * D.massR (D.paperRule T) x (D.value k b)) := by
  obtain ⟨hwit,hexcl,hc⟩ := hS
  have hS := samples_pos (J := J)
  have htop : D.Top (D.ht mo) (D.mark k) := D.repr_top bu ba hqm hrep
  have hmk : D.ht mo < D.ht k := D.lower_top htop (D.mark_lower k)
  have hmq : mo ≠ qo := fun h => by rw [h] at hqm; exact lt_irrefl _ hqm
  have hkm : k ≠ mo := fun h => by rw [h] at hmk; exact lt_irrefl _ hmk
  have hkq : k ≠ qo := fun h => by rw [h] at hmk; omega
  have hpt : ∀ x, 2 * D.massR (D.paperRule T) x (D.value k b) =
      miss (D.mark k) x * samples J -
        miss (D.mark k) x * ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s k b) := by
    intro x
    rw [D.mass_pairR _ x _ k]
    rw [sum_congr rfl (fun s _ => by
      rw [D.slot_pairedR _ x s k b,D.ind_allowedAt _ x s k b])]
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,samples]
    ring
  have gen : ∀ V : Mask A → (J → Bool) → Prop,
      (∀ x s, (x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba) → V x s) →
      samples J / 4 - D.E 0 (fun x => miss d x * (miss (D.mark k) x *
          ∑ s : J → Bool, ind (V x s))) - D.testCostP T V k b ≤
        2 * D.E 0 (fun x => miss d x *
          D.massR (D.paperRule T) x (D.value k b)) := by
    intro V hV
    have hp2 : ∀ x, miss d x * miss (D.mark k) x * samples J -
        miss d x * (miss (D.mark k) x * ∑ s : J → Bool, ind (V x s)) -
        ∑ c ∈ T.opp k b, miss (D.mark k) x * ∑ s : J → Bool,
          ind ((D.mark k + c ∈ D.LR (D.paperRule T) x s (D.ht k) ∧
            D.mark k ∉ D.LR (D.paperRule T) x s (D.ht k)) ∧ ¬V x s) ≤
        2 * (miss d x * D.massR (D.paperRule T) x (D.value k b)) := by
      intro x
      have hu := Finset.sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) =>
        D.excl_designP T Δ hopp k b hqm hrep hwit hexcl V hV x s
      rw [sum_add_distrib, sum_comm] at hu
      have hm := miss_bounds (d) x
      have hk := miss_bounds (D.mark k) x
      have hC : 0 ≤ ∑ c ∈ T.opp k b, ∑ s : J → Bool,
          ind ((D.mark k + c ∈ D.LR (D.paperRule T) x s (D.ht k) ∧
            D.mark k ∉ D.LR (D.paperRule T) x s (D.ht k)) ∧ ¬V x s) :=
        sum_nonneg fun c _ => sum_nonneg fun s _ => ind_nonneg _
      have h1 := mul_le_mul_of_nonneg_left hu (mul_nonneg hm.1 hk.1)
      have h2 : miss d x * (miss (D.mark k) x * ∑ c ∈ T.opp k b, ∑ s : J → Bool,
          ind ((D.mark k + c ∈ D.LR (D.paperRule T) x s (D.ht k) ∧
            D.mark k ∉ D.LR (D.paperRule T) x s (D.ht k)) ∧ ¬V x s)) ≤
          miss (D.mark k) x * ∑ c ∈ T.opp k b, ∑ s : J → Bool,
          ind ((D.mark k + c ∈ D.LR (D.paperRule T) x s (D.ht k) ∧
            D.mark k ∉ D.LR (D.paperRule T) x s (D.ht k)) ∧ ¬V x s) :=
        mul_le_of_le_one_left (mul_nonneg hk.1 hC) hm.2
      rw [← mul_sum]
      have h3 := hpt x
      nlinarith
    have he := D.ev_mono 0 (fun _ => fair) D.n hp2
    change D.E 0 _ ≤ D.E 0 _ at he
    rw [D.E_sub, D.E_sub, D.E_mul', D.fair_pairP complete hd (D.mark_below k) hd0 (hh.nz k) hmi, D.E_sum, D.E_mul] at he
    unfold testCostP
    linarith only [he]
  rcases hc with hW|hSp
  · have h1 := gen _ (fun x s h => h)
    have h2 := D.witness_design_zero hh complete hd hd0 bu ba hmq hkm hkq hmi hmm hmqq hf1 hf2
    linarith only [h1, h2, hW]
  · have h1 := gen _ (fun x s h => D.specW_of h)
    have h2 := D.specW_cost_zero hh complete hd hd0 bu ba hmq hkm hkq hmi hmm hmqq hf1 hf2
    linarith only [h1, h2, hSp, hS]

end Reservations.Selection.System
