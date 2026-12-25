import Reservations.PaperMixedDesign

/-!
# Reduced high-pair interface after charging the postponed tests

At zero excess the outstanding tests must include a partner translate.
When the mark sum is a slot and the tops differ, the same applies
to count 105, and count 70 already follows without that restriction.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1600000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
variable [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

theorem mixed_prices (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (hr : D.Represented (D.mark q.k)) (postponed : ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0)
    (away : ∀ ω, D.AwayLate q (M.tests ω)) {r : ℝ} (rate : D.MixedRate q r)
    (ω : Ω) : ∃ W, D.NetPrice (M.tests ω) q W r := by
  by_cases hd : D.Double q.k
  · obtain ⟨p,tab⟩ := S.doubles q.k q.c hd
    exact D.mixed_double hh g M.tests M.w M.descent q p hl tab postponed ω (away ω) rate
  obtain ⟨p,hp⟩ := S.singles q.k q.c hd hr
  exact D.mixed_single hh g _ (M.descent ω) q hl p (hp ω) (away ω) rate

def MixedPaired {j : J} (q : D.SinglePair j) (e : ℝ) : Prop :=
  (∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0) ∧ (∀ ω, D.AwayLate q (M.tests ω)) ∧
  (e ≤ 0 ∨ (D.Separated q.i q.k ∧ (e ≤ 70 ∨ (e ≤ 105 ∧ ¬ D.Complementary q))))

theorem mixed_paired (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (hr : D.Represented (D.mark q.k)) (lower : D.Represented (D.mark q.i))
    {e : ℝ} (h : M.MixedPaired q e) (b : Bool) :
    33/256 + e/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b := by
  obtain ⟨post,away,h⟩ := h
  have base := M.mixed_prices hh g S q hl hr post away (r:=21/256) (Or.inl le_rfl)
  rcases h with le|⟨sep,extra⟩
  · apply count_shiftP le (g₀:=33/256) (by norm_num [Signed.T])
    linarith only [M.net_avg hh g S q base b]
  have hz := M.sharp_rep_Z hh g S q.b (D.ht_ne q.earlier).symm lower sep.1 sep.2
  rcases extra with le|⟨le,nc⟩
  · apply count_shiftP le (g₀:=35/256) (by norm_num [Signed.T])
    linarith only [M.net_sharp_avg hh g S q hz base b]
  have boost := M.mixed_prices hh g S q hl hr post away (r:=22/256) (Or.inr ⟨le_rfl,nc⟩)
  apply count_shiftP le (g₀:=36/256) (by norm_num [Signed.T])
  linarith only [M.net_sharp_avg hh g S q hz boost b]

omit [Fintype J] in
theorem distinct_105 (hh : D.Distinct) (g : D.Regular) {j : J} (q : D.SinglePair j)
    (slot : ∃ t e, D.mark q.k + D.mark q.i = D.value t e)
    (diff : D.height (D.mark q.k) ≠ D.height (D.mark q.i))
    (away : ∀ ω, D.AwayLate q (M.tests ω)) {e : ℝ} (le : e ≤ 105) :
    M.SharpPaired q e ∨ M.MixedPaired q e := by
  by_cases post : ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0
  · have hi := D.slot_separated hh g slot diff
    have hk := D.slot_separated hh g (i:=q.i) (k:=q.k) (by rw [add_comm]; exact slot) diff.symm
    exact Or.inr ⟨post,away,Or.inr ⟨hk,Or.inr ⟨le,hi.noncomp⟩⟩⟩
  push Not at post
  exact Or.inl (M.distinct_sharp hh g q slot diff (Or.inr ⟨le,post⟩))

structure MixedCounts (Z : D.Family) (N : J → Totals) : Prop where
  loss : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j → LossCount q (N j).τ
  low : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.ht q.i ≤ D.height (D.mark q.k) → D.LowCountP q (extra D N j)
  unrep : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → ¬D.Represented (D.mark q.k) → extra D N j ≤ 211
  categoryOne : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → D.Represented (D.mark q.k) →
    ¬D.Represented (D.mark q.i) → extra D N j ≤ 176
  high : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → D.Represented (D.mark q.k) →
    D.Represented (D.mark q.i) →
    (0 < extra D N j ∨ ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0) →
    ¬M.KnownPaired q (extra D N j) →
    ¬M.SharpPaired q (extra D N j) →
    ¬M.MixedPaired q (extra D N j) →
    ∀ b, 33/256 + extra D N j/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b

theorem to_sharp_counts (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {Z : D.Family} {N : J → Totals} (C : M.MixedCounts Z N) : M.SharpCounts Z N := by
  refine ⟨C.loss,C.low,C.unrep,C.categoryOne,?_⟩
  intro j q hz hl hr lower need unk unsharp b
  by_cases h : M.MixedPaired q (extra D N j)
  · exact M.mixed_paired hh g S q hl hr lower h b
  exact C.high j q hz hl hr lower need unk unsharp h b

theorem mixed_counts (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {Z : D.Family} {N : J → Totals}
    (early : ∀ j (q : D.SinglePair j), Z j = .single q →
      D.height (D.mark q.k) < D.ht q.i → M.EarlyTests q)
    (C : M.MixedCounts Z N) : M.SingleCounts Z N :=
  M.sharp_counts hh g S early (M.to_sharp_counts hh g S C)

end Reservations.Selection.System.SelectiveScan
