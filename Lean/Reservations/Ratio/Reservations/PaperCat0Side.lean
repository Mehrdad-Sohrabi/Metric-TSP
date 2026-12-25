import Reservations.PaperCat0

/-!
# Category 0 (Draft 8478–8501), part 2: the union bound of a single mark, both sides

`SideDataP T j b mo qo bu ba`: the union bound of Lemma sig:accept for the slot `v_j(b)` of a
single mark `h_j = v_mo(bu) + v_qo(ba)`, with the test costs of the two cases: the witness union
`W = S_u ∨ S_A` with tests of cost `3 S/64`, or the special union `W'` with tests of cost `S/64`.

* `side_fullP`, `side_specialP`, `side_allP`, `side_slotsP`, `side_ofP`: the dispatch of
  `accept_single_ofP`, ending in `SideDataP` instead of the acceptance bound.
* `pside_ofP`: the `p` side, `PSideP` (the estimate `D` of `p`'s acceptance, `17 S/64`).
* `witness_design_mP`, `specW_cost_mP`, `aside_singleP`: the `a` side for a single `h_k` with
  the extra **homogeneous** equation `I_m = 1` (Draft 8490–8495): if `h_m ≠ h_k + h_q` for both
  witness indices `q` of `h_k`, the witness union costs `7/16` (resp. `1/2`) given
  `I_m = I_k = 1`, the tests at most double, and `E(F(a) | I_m = 1) ≥ 3/32 ≥ 5/64`.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

variable [Fintype J]

/-- The union-bound data of the slot `v_j(b)` of a single mark `h_j = v_mo(bu) + v_qo(ba)`. -/
def SideDataP (T : PaperTests J A) (j : J) (b : Bool) (mo qo : J) (bu ba : Bool) : Prop :=
  T.wit j b = ∅ ∧
  (∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S)) ∧
  (64 * D.testCostP T (fun x s => (x (D.mark mo) = 0 ∧ s mo = bu) ∨
      (x (D.mark qo) = 0 ∧ s qo = ba)) j b ≤ 3 * samples J ∨
    64 * D.testCostP T (fun x s => D.SpecW x s mo qo bu ba) j b ≤ samples J)

/-- The full case (the test shapes of `accept_single_fullP`): tests cost `3 S/64`. -/
theorem side_fullP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (hR : ∀ i mm : J, D.Top (D.ht mm) (D.mark i) →
      ({D.mark mm, D.mark i + D.value mm true} : Finset A) ∈ T.excl i)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qo : J}
    {bu ba : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hsingle : ¬D.Double j)
    (hadj : D.value mo (!bu) ∈ T.opp j b →
      D.Represented (D.mark mo + D.value qo ba) → D.mark mo + D.value qo ba ∈ Δ.H)
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qo ba) ∨
      c = D.value mo (!bu) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e ∧
        D.mark mo + D.value qo ba + D.value t e ≠ D.value qo (!ba))) :
    64 * D.testCostP T (fun x s => (x (D.mark mo) = 0 ∧ s mo = bu) ∨
      (x (D.mark qo) = 0 ∧ s qo = ba)) j b ≤ 3 * samples J := by
  have hww : D.mark j + D.value mo (!bu) = D.mark mo + D.value qo ba := by
    rw [hrep,← D.partner mo bu]
    abel
  have hcost : ∀ c ∈ T.opp j b, 128 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) ≤
      3 * samples J := by
    intro c hc
    rcases hcases c hc with ⟨t,e,hmt,htj,rfl⟩|hw|rfl|⟨t,e,htm,rfl,hZs⟩
    · exact D.opp_highR _ hh complete hqm hrep hmt htj
    · have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
          ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
            D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
            ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) = 0 := by
        intro x
        rw [sum_eq_zero (fun s _ => ind_zeroP (D.opp_witness_zeroR _ x s hw)),mul_zero]
      simp only [hzero,D.E_const]
      linarith only [samples_pos (J := J)]
    · by_cases hrp : D.Represented (D.mark mo + D.value qo ba)
      · have hH := hadj hc hrp
        obtain ⟨o1,o2,c1,c2,h12,hw⟩ := hrp
        rw [hw] at hH
        exact D.opp_partnerP hh complete T Δ hopp hqm hrep h12 (hww.trans hw) hH
      · exact D.opp_partner_unrepP hh complete T hR hqm hrep hsingle hrp
    · exact D.opp_lowR _ hh complete hqm hrep htm (D.single_Z_ne_zero hqm hrep hsingle htm) hZs
  simp only [testCostP]
  have h1 : ∑ c ∈ T.opp j b, D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
        D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
        ¬((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) ≤
      ∑ c ∈ T.opp j b, 3 * samples J / 128 :=
    Finset.sum_le_sum (fun c hc => by have := hcost c hc; linarith only [this])
  rw [Finset.sum_const,nsmul_eq_mul] at h1
  have h3 : ((T.opp j b).card : ℝ) ≤ 2 := by exact_mod_cast T.opp_two j b
  have h4 := mul_le_mul_of_nonneg_right h3 (by have := samples_pos (J := J); linarith : (0:ℝ) ≤ 3 * samples J / 128)
  linarith only [h1,h4]

/-- The special case (the test shapes of `accept_single_specialP`): tests cost `S/64`. -/
theorem side_specialP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qo t0 : J}
    {bu ba e0 : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hsingle : ¬D.Double j)
    (hadj : D.value mo (!bu) ∈ T.opp j b →
      D.Represented (D.mark mo + D.value qo ba) → D.mark mo + D.value qo ba ∈ Δ.H)
    (hsp : D.value t0 e0 = D.mark mo + D.mark qo) (hspm : D.value t0 e0 ∈ T.opp j b)
    (hcases : ∀ c ∈ T.opp j b, c ≠ D.value t0 e0 →
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qo ba) ∨
      c = D.value mo (!bu) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e)) :
    64 * D.testCostP T (fun x s => D.SpecW x s mo qo bu ba) j b ≤ samples J := by
  have hS := samples_pos (J := J)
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
  simp only [testCostP]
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
  have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : (0:ℝ) ≤ samples J / 64)
  linarith only [h1,h4]

/-- The dispatch of `accept_single_allP`. -/
theorem side_allP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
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
    D.SideDataP T j b mo qo bu ba := by
  refine ⟨hwit, hexcl, ?_⟩
  by_cases hs : ∃ t0 e0, D.value t0 e0 = D.mark mo + D.mark qo ∧ D.value t0 e0 ∈ T.opp j b
  · obtain ⟨t0,e0,hsp,hspm⟩ := hs
    exact Or.inr (D.side_specialP hh complete T Δ hopp j b hqm hrep hsingle hadj hsp hspm
      fun c hc _ => hcases c hc)
  · refine Or.inl (D.side_fullP hh complete T hR Δ hopp j b hqm hrep hsingle hadj
      fun c hc => ?_)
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

/-- The dispatch of `accept_single_slotsP` (every opposite test a lower slot). -/
theorem side_slotsP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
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
    D.SideDataP T j b mo qo bu ba := by
  refine D.side_allP hh complete T hR Δ hopp j b hqm hrep hsingle hwit hexcl hadj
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

/-- The union-bound data from `DescentA` and the single test shapes. -/
theorem side_ofP (hh : D.Distinct) (complete : D.Coordinates) {T : PaperTests J A}
    (P : D.DescentA T) {j : J} (q : D.SinglePair j) (b : Bool) (hs : D.SingleShapesP T q b) :
    D.SideDataP T j b q.k q.i q.c q.b := by
  obtain ⟨hwit,hexcl,hslots⟩ := hs
  have hrep : D.mark j = D.value q.k q.c + D.value q.i q.b := q.pair.trans (add_comm _ _)
  exact D.side_slotsP hh complete T P.hR P.toDescentM P.hopp j b q.earlier hrep q.single
    hwit hexcl (P.hadj j q.k q.i q.c q.b q.earlier hrep q.single b) hslots

/-- **The `p` side** (Draft 8481–8484): the union bound gives `PSideP`, total cost
`7 S/32 + 3 S/64` or `S/4 + S/64`, i.e. `17 S/64`. -/
theorem pside_ofP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A) (j : J)
    (b : Bool) {mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark j = D.value mo bu + D.value qo ba) (hS : D.SideDataP T j b mo qo bu ba) :
    D.PSideP T j b mo qo bu ba := by
  obtain ⟨hwit,hexcl,hc⟩ := hS
  have htop : D.Top (D.ht mo) (D.mark j) := D.repr_top bu ba hqm hrep
  have hmj : D.ht mo < D.ht j := D.lower_top htop (D.mark_lower j)
  have hmq : mo ≠ qo := fun h => by rw [h] at hqm; exact lt_irrefl _ hqm
  have hjm : j ≠ mo := fun h => by rw [h] at hmj; exact lt_irrefl _ hmj
  have hjq : j ≠ qo := fun h => by rw [h] at hmj; omega
  have fm : ∀ s : J → Bool, (flip j s) mo = s mo := fun s => by simp [flip, Ne.symm hjm]
  have fq : ∀ s : J → Bool, (flip j s) qo = s qo := fun s => by simp [flip, Ne.symm hjq]
  rcases hc with hW|hSp
  · refine ⟨hwit, hexcl, _, fun x s h => h, fun x s => by simp only [fm, fq], ?_⟩
    have h7 := D.witness_designR hh complete bu ba hmq hjm hjq
    linarith only [h7, hW]
  · refine ⟨hwit, hexcl, _, fun x s h => D.specW_of h,
      fun x s => by simp only [SpecW, fm, fq], ?_⟩
    rw [D.specW_cost hh complete bu ba hmq hjm hjq]
    linarith only [hSp]

/-- The witness union given two homogeneous equations `I_m = I_i = 1` (Draft 8491–8493):
conditional cost `7/16` when `h_m ≠ h_i + h_q` for both witness indices. -/
theorem witness_design_mP (hh : D.Distinct) (complete : D.Coordinates) {i mm mo qo : J}
    (bu ba : Bool) (hmq : mo ≠ qo) (him : i ≠ mo) (hiq : i ≠ qo) (hmi : mm ≠ i) (hmm : mm ≠ mo)
    (hmqq : mm ≠ qo) (hf1 : D.mark mo ≠ D.mark mm + D.mark i)
    (hf2 : D.mark qo ≠ D.mark mm + D.mark i) :
    64 * D.E 0 (fun x => miss (D.mark mm) x * (miss (D.mark i) x * ∑ s : J → Bool,
      ind ((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba)))) ≤
        7 * samples J := by
  have hpt : ∀ x, miss (D.mark mm) x * (miss (D.mark i) x * ∑ s : J → Bool,
      ind ((x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba))) =
      samples J / 2 * (miss (D.mark mm) x * miss (D.mark i) x * miss (D.mark mo) x) +
      samples J / 2 * (miss (D.mark mm) x * miss (D.mark i) x * miss (D.mark qo) x) -
      samples J / 4 * (miss (D.mark mm) x * miss (D.mark i) x * miss (D.mark mo) x *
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
    D.fair_three hh complete hmi hmm him hf1,D.fair_three hh complete hmi hmqq hiq hf2]
  have h3 := D.E_halving_three complete (D.mark_below mm) (D.mark_below i) (D.mark_below mo)
    (D.mark_below qo)
  rw [D.fair_three hh complete hmi hmm him hf1] at h3
  have hS := samples_pos (J := J)
  nlinarith

/-- The special union given `I_m = I_i = 1`: conditional cost `1/2`. -/
theorem specW_cost_mP (hh : D.Distinct) (complete : D.Coordinates) {i mm mo qo : J}
    (bu ba : Bool) (hmq : mo ≠ qo) (him : i ≠ mo) (hiq : i ≠ qo) (hmi : mm ≠ i) (hmm : mm ≠ mo)
    (hmqq : mm ≠ qo) (hf1 : D.mark mo ≠ D.mark mm + D.mark i)
    (hf2 : D.mark qo ≠ D.mark mm + D.mark i) :
    D.E 0 (fun x => miss (D.mark mm) x * (miss (D.mark i) x * ∑ s : J → Bool,
      ind (D.SpecW x s mo qo bu ba))) = samples J / 8 := by
  have hpt : ∀ x, miss (D.mark mm) x * (miss (D.mark i) x * ∑ s : J → Bool,
      ind (D.SpecW x s mo qo bu ba)) =
      samples J / 2 * (miss (D.mark mm) x * miss (D.mark i) x * miss (D.mark mo) x) +
      samples J / 2 * (miss (D.mark mm) x * miss (D.mark i) x * miss (D.mark qo) x) := by
    intro x
    rw [D.specW_sum x bu ba hmq]
    ring
  rw [funext hpt,D.E_add,D.E_mul,D.E_mul,
    D.fair_three hh complete hmi hmm him hf1,D.fair_three hh complete hmi hmqq hiq hf2]
  ring

/-- **The `a` side for a single `h_k`** (Draft 8490–8495): with `I_m = 1` independent of the
witness masks (`h_m ≠ h_k + h_q` for both witness indices `q`),
`E[I_m massR(a)] ≥ 6 S/128`, i.e. `E(F(a) | I_m = 1) ≥ 3/32 ≥ 5/64`. -/
theorem aside_singleP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (k : J) (b : Bool) {mo qo : J}
    {bu ba : Bool} (hqm : D.ht qo < D.ht mo) (hrep : D.mark k = D.value mo bu + D.value qo ba)
    (hS : D.SideDataP T k b mo qo bu ba) {mm : J} (hmi : mm ≠ k) (hmm : mm ≠ mo)
    (hmqq : mm ≠ qo) (hf1 : D.mark mo ≠ D.mark mm + D.mark k)
    (hf2 : D.mark qo ≠ D.mark mm + D.mark k) :
    6 * samples J / 128 ≤
      D.E 0 (fun x => miss (D.mark mm) x * D.massR (D.paperRule T) x (D.value k b)) := by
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
      samples J / 4 - D.E 0 (fun x => miss (D.mark mm) x * (miss (D.mark k) x *
          ∑ s : J → Bool, ind (V x s))) - D.testCostP T V k b ≤
        2 * D.E 0 (fun x => miss (D.mark mm) x *
          D.massR (D.paperRule T) x (D.value k b)) := by
    intro V hV
    have hp2 : ∀ x, miss (D.mark mm) x * miss (D.mark k) x * samples J -
        miss (D.mark mm) x * (miss (D.mark k) x * ∑ s : J → Bool, ind (V x s)) -
        ∑ c ∈ T.opp k b, miss (D.mark k) x * ∑ s : J → Bool,
          ind ((D.mark k + c ∈ D.LR (D.paperRule T) x s (D.ht k) ∧
            D.mark k ∉ D.LR (D.paperRule T) x s (D.ht k)) ∧ ¬V x s) ≤
        2 * (miss (D.mark mm) x * D.massR (D.paperRule T) x (D.value k b)) := by
      intro x
      have hu := Finset.sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) =>
        D.excl_designP T Δ hopp k b hqm hrep hwit hexcl V hV x s
      rw [sum_add_distrib, sum_comm] at hu
      have hm := miss_bounds (D.mark mm) x
      have hk := miss_bounds (D.mark k) x
      have hC : 0 ≤ ∑ c ∈ T.opp k b, ∑ s : J → Bool,
          ind ((D.mark k + c ∈ D.LR (D.paperRule T) x s (D.ht k) ∧
            D.mark k ∉ D.LR (D.paperRule T) x s (D.ht k)) ∧ ¬V x s) :=
        sum_nonneg fun c _ => sum_nonneg fun s _ => ind_nonneg _
      have h1 := mul_le_mul_of_nonneg_left hu (mul_nonneg hm.1 hk.1)
      have h2 : miss (D.mark mm) x * (miss (D.mark k) x * ∑ c ∈ T.opp k b, ∑ s : J → Bool,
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
    rw [D.E_sub, D.E_sub, D.E_mul', D.fair_two hh complete hmi, D.E_sum, D.E_mul] at he
    unfold testCostP
    linarith only [he]
  rcases hc with hW|hSp
  · have h1 := gen _ (fun x s h => h)
    have h2 := D.witness_design_mP hh complete bu ba hmq hkm hkq hmi hmm hmqq hf1 hf2
    linarith only [h1, h2, hW]
  · have h1 := gen _ (fun x s h => D.specW_of h)
    have h2 := D.specW_cost_mP hh complete bu ba hmq hkm hkq hmi hmm hmqq hf1 hf2
    linarith only [h1, h2, hSp, hS]

end System
end Reservations.Selection
