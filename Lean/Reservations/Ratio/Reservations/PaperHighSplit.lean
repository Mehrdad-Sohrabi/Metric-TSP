import Reservations.PaperHighDouble

/-!
# Completing the high case of category 1 in §13

After the two witness tests the retained term is at least 20/256.
An unrepresented lower mark supplies the sharper 18/256 contribution
under the opposite equation. This proves the 38/256 entry and its
integer increment 176 even when opposite tests are postponed.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1600000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

theorem high_176 (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : M.EarlyTests q) (hr : D.Represented (D.mark q.k))
    (hu : ¬D.Represented (D.mark q.i)) (b : Bool) :
    38/256 ≤ M.gain j b := by
  by_cases post : ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0
  · unfold gain
    apply mix_lowerP M.w _ _ M.nonnegative M.unit
    intro ω
    obtain ⟨V,hV⟩ := M.high_designs hh g S q hl hr post ω
    have lower := D.high_price hh g _ (M.descent ω) q (S.upper _ q ω) (S.lower _ q ω) V hV b
    obtain ⟨hw,hex,hop,hd⟩ := S.unrep q.i q.b hu ω
    let P := M.descent ω
    have z := D.accept_unrep_hom_sharp hh g.complete _ (D.claim3EstOpen_descP hh g.complete P)
      P.toDescentM P.hopp q.i q.b hu hw hex hop hd (D.mark_below q.k) (hh.nz q.k)
      (fun h => q.earlier.ne (congrArg D.ht (hh.inj h).symm))
    refine le_trans ?_ lower
    have hs := samples_pos (J := J)
    field_simp
    linarith only [z]
  push Not at post
  linarith only [M.high_unrep_free hh g S q hl early hu post b]

theorem high_avg (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) {r : ℝ}
    (hcost : ∀ ω, ∃ V, D.HighPrice (M.tests ω) q V r) (b : Bool) :
    r + 3/64 ≤ M.gain j b := by
  have hz := D.homAll_descP hh g.complete M.w M.tests M.nonnegative M.unit M.descent
    S.singles S.doubles S.unrep q.i q.b (D.mark_below q.k) (hh.nz q.k)
    (fun he => q.earlier.ne (congrArg D.ht (hh.inj he).symm))
  let Z := fun ω => D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
    D.massR (D.paperRule (M.tests ω)) x (D.value q.i q.b))
  change 3*samples J ≤ 64*∑ ω, M.w ω * Z ω at hz
  have h : 3/64 ≤ (∑ ω, M.w ω * Z ω)/samples J := by
    rw [le_div_iff₀ samples_pos]
    linarith only [hz]
  calc
    r + 3/64 ≤ r + (∑ ω, M.w ω * Z ω)/samples J := add_le_add_right h _
    _ = ∑ ω, M.w ω * (r + Z ω / samples J) := by
      simp only [mul_add,sum_add_distrib,←sum_mul,M.unit,one_mul,←mul_div_assoc,
        ←sum_div]
    _ ≤ M.gain j b := by
      apply sum_le_sum
      intro ω _
      obtain ⟨V,hV⟩ := hcost ω
      exact mul_le_mul_of_nonneg_left
        (D.high_price hh g _ (M.descent ω) q (S.upper _ q ω) (S.lower _ q ω) V hV b)
        (M.nonnegative ω)

theorem high_32 (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (hr : D.Represented (D.mark q.k)) (postponed : ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0)
    (b : Bool) : 32/256 ≤ M.gain j b := by
  linarith only [M.high_avg hh g S q (M.high_designs hh g S q hl hr postponed) b]

structure PairedCounts (Z : D.Family) (N : J → Totals) : Prop where
  loss : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j → LossCount q (N j).τ
  low : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.ht q.i ≤ D.height (D.mark q.k) → D.LowCountP q (extra D N j)
  early : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → M.EarlyTests q
  unrep : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → ¬D.Represented (D.mark q.k) → extra D N j ≤ 211
  categoryOne : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → D.Represented (D.mark q.k) →
    ¬D.Represented (D.mark q.i) → extra D N j ≤ 176
  high : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → D.Represented (D.mark q.k) →
    D.Represented (D.mark q.i) →
    (0 < extra D N j ∨ ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0) →
    ∀ b, 33/256 + extra D N j/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b

theorem single_counts (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {Z : D.Family} {N : J → Totals} (C : M.PairedCounts Z N) : M.SingleCounts Z N := by
  refine ⟨C.loss,C.low,C.early,C.unrep,?_⟩
  intro j q hz hl hr need b
  by_cases lower : D.Represented (D.mark q.i)
  · exact C.high j q hz hl hr lower need b
  exact count_shiftP (C.categoryOne j q hz hl hr lower) (g₀ := 38/256) (by norm_num [Signed.T])
    (M.high_176 hh g S q hl (C.early j q hz hl) hr lower b)

end Reservations.Selection.System.SelectiveScan
