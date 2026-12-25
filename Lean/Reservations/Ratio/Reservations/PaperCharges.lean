import Reservations.PaperEarlyNet

/-!
# Individual ordinary and conditioned charges of §13

These per-test bounds keep the contributions of early tests separate
from those whose coin has yet to be exposed.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

theorem single_indiv (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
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
    ∀ c ∈ T.opp j b, 128 * D.E 0 (fun x => miss (D.mark j) x * ∑ s,
      ind (D.rawFail T j c x s ∧ ¬D.designPair mo qo bu ba x s)) ≤ 3 * samples J := by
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
  exact hcost

theorem single_indiv_cond (hh : D.Distinct) (complete : D.Coordinates)
    (T : PaperTests J A) (h3 : D.Claim3EstOpen T) (Δ : D.DescentM)
    (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qo : J} {bu ba : Bool}
    (hqm : D.ht qo < D.ht mo) (hrep : D.mark j = D.value mo bu + D.value qo ba)
    (hsingle : ¬D.Double j)
    (hadj : D.value mo (!bu) ∈ T.opp j b →
      D.Represented (D.mark mo + D.value qo ba) → D.mark mo + D.value qo ba ∈ Δ.H)
    {d : A} (hd : D.Below D.n d)
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qo ba) ∨
      c = D.value mo (!bu) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e)) :
    ∀ c ∈ T.opp j b, 64 * D.E 0 (fun x => (1 - miss d x) * (miss (D.mark j) x * ∑ s,
      ind (D.rawFail T j c x s ∧ ¬D.designPair mo qo bu ba x s))) ≤ samples J := by
  have htop : D.Top (D.ht mo) (D.mark j) := D.repr_top bu ba hqm hrep
  have hww : D.mark j + D.value mo (!bu) = D.mark mo + D.value qo ba := by
    rw [hrep, ← D.partner mo bu]
    abel
  intro c hc
  unfold rawFail designPair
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

theorem double_indiv (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qa qb : J}
    {bu ba bb : Bool} (hqa : D.ht qa < D.ht mo) (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qa ba) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e ∧ D.value qb bb + D.value t e ≠ 0)) :
    ∀ c ∈ T.opp j b, 128 * D.E 0 (fun x => miss (D.mark j) x * ∑ s,
      ind (D.rawFail T j c x s ∧ ¬D.designPair mo qa bu ba x s)) ≤ 3 * samples J := by
  have hS := samples_pos (J := J)
  intro c hc
  unfold rawFail designPair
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

theorem double_indiv_cond (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (_hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qa qb : J}
    {bu ba bb : Bool} (hqa : D.ht qa < D.ht mo) (_hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qa ba) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e ∧ D.value qb bb + D.value t e ≠ 0)) :
    ∀ {d : A}, D.Below D.n d → ∀ c ∈ T.opp j b, 64 * D.E 0 (fun x =>
      (1 - miss d x) * (miss (D.mark j) x * ∑ s,
        ind (D.rawFail T j c x s ∧ ¬D.designPair mo qa bu ba x s))) ≤ samples J := by
  have hS := samples_pos (J := J)
  obtain ⟨hm,-⟩ := D.double_lowerP hh hqa hA hB
  have htop := D.repr_top bu ba hqa hA
  intro d hd c hc
  unfold rawFail designPair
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

end Reservations.Selection.System
