import Reservations.PaperHighDesign

/-!
# Double owners with a postponed test in §13

If either opposite test is postponed, the two-forced-witness case
is impossible. In each trial both chosen witnesses therefore come
from a single representation, even when the upper mark is double.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1550000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

theorem double_test_price (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) (j : J) (b : Bool) {mo qa qb : J}
    {bu ba bb : Bool} (hqa : D.ht qa < D.ht mo) (hqb : D.ht qb < D.ht mo)
    (hA : D.mark j = D.value mo bu + D.value qa ba)
    (hB : D.mark j = D.value mo (!bu) + D.value qb bb)
    (hcases : ∀ c ∈ T.opp j b,
      (∃ t e, D.ht mo < D.ht t ∧ D.ht t < D.ht j ∧ c = D.value t e) ∨
      (D.mark j + c = D.value mo bu ∨ D.mark j + c = D.value qa ba) ∨
      (∃ t e, D.ht t < D.ht mo ∧ c = D.value t e ∧ D.value qb bb + D.value t e ≠ 0)) :
    64 * D.testCostP T (D.designPair mo qa bu ba) j b ≤ 3 * samples J := by
  have hS := samples_pos (J := J)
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

  unfold testCostP designPair
  linarith only [hsumopp]

omit [Fintype J] in
theorem forced_below (hh : D.Distinct) {j : J} (p : D.Doubled j)
    {O : Finset A} (shape : ∀ c ∈ O, ∃ t e, D.ht t < D.ht j ∧ c = D.value t e)
    (two : (D.forcedW O j).card = 2) (card : O.card ≤ 2) :
    ∀ c ∈ O, D.Below (D.ht p.i + 1) c := by
  intro c hc
  obtain ⟨t,e,ht,rfl⟩ := shape c hc
  obtain ⟨v,b,eq⟩ := (D.mem_forcedW.mp (D.forced_allP card two _ hc)).2
  have first := (D.repr_top p.d p.b p.lt p.left).1
  have second : D.Below (D.ht p.i + 1) (D.value v b) := by
    rcases D.double_slotsP hh p ht (sum_cancelP' eq) with f|f|f|f
    · rw [f]; exact (D.top _ _).1
    · rw [f]; exact fun l hl => (D.top _ _).1 l (by have := p.lt; omega)
    · rw [f]; exact (D.top _ _).1
    · rw [f]; exact fun l hl => (D.top _ _).1 l (by have := p.lt'; omega)
  have e' : D.value t e = D.mark j + D.value v b := by
    rw [←eq,←add_assoc,double_zero,zero_add]
  rw [e']
  exact D.below_add first second

theorem double_high_price (hh : D.Distinct) (g : D.Regular) [Fintype Ω]
    (T : Ω → PaperTests J A) (w : Ω → ℝ) (P : ∀ ω, D.DescentA (T ω))
    {j : J} (q : D.SinglePair j) (p : D.Doubled q.k)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (table : D.DoubleTableP p w T q.c)
    (postponed : ∃ ω, D.hgG (T ω) q.k q.i q.c ≠ 0) (ω : Ω) :
    ∃ W, D.HighPrice (T ω) q W (5/64) := by
  have top := D.repr_top p.d p.b p.lt p.left
  have mk : D.ht p.i < D.ht q.i :=
    (D.unique_top top (D.height_top g (hh.nz q.k))).trans_lt hl
  obtain ⟨O,hO,hslots,hexcl,hcase⟩ := table
  rcases hcase with hrep|⟨two,-⟩
  · rcases hrep ω with ⟨hf,hw⟩|⟨hf,hw⟩
    · refine ⟨_,D.design_price hh g (T ω) q p.d p.b p.lt mk ?_ ?_⟩
      · exact D.excl_double_repP hh (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt p.lt' p.left p.right (hexcl ω) hw
      have h := D.double_test_price hh g.complete (T ω) (P ω).toDescentM (P ω).hopp
        q.k q.c p.lt p.lt' p.left p.right
        (by rw [hO ω]; exact D.rep_casesP hh p.lt p.lt' p.ne p.left p.right hslots hf)
      linarith only [h]
    · have other : D.mark q.k = D.value p.i (!!p.d) + D.value p.k p.b := by
        rw [Bool.not_not]
        exact p.left
      refine ⟨_,D.design_price hh g (T ω) q (!p.d) p.c p.lt' mk ?_ ?_⟩
      · exact D.excl_double_repP hh (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt' p.lt p.right other (hexcl ω) hw
      have h := D.double_test_price hh g.complete (T ω) (P ω).toDescentM (P ω).hopp
        q.k q.c p.lt' p.lt p.right other
        (by rw [hO ω]; exact D.rep_casesP hh p.lt' p.lt p.ne.symm p.right other hslots hf)
      linarith only [h]
  obtain ⟨v,hv⟩ := postponed
  have card : O.card ≤ 2 := by rw [← hO v]; exact (T v).opp_two _ _
  have h := D.forced_below hh p hslots two card
  apply False.elim
  apply hv
  rw [hgG,hO v]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  exact h₂ (fun l hl => h a h₁ l (by omega))

namespace SelectiveScan
variable {D} [Fintype Ω] (M : D.SelectiveScan Ω)

/-- Both kinds of represented upper mark admit a witness event in every trial. -/
theorem high_designs (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (hr : D.Represented (D.mark q.k)) (postponed : ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0)
    (ω : Ω) : ∃ W, D.HighPrice (M.tests ω) q W (5/64) := by
  by_cases hd : D.Double q.k
  · obtain ⟨p,tab⟩ := S.doubles q.k q.c hd
    exact D.double_high_price hh g M.tests M.w M.descent q p hl tab postponed ω
  obtain ⟨p,hp⟩ := S.singles q.k q.c hd hr
  exact D.single_high_price hh g _ (M.descent ω) q hl p (hp ω)

end SelectiveScan
end Reservations.Selection.System
