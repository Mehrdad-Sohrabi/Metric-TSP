import Reservations.ChildEarly

/-!
# The gain fields from the acceptance bound

`AcceptBound` is the first bound of Lemma sig:accept: every slot is selected
with probability at least `15/128`. With it:

* a doubly represented owner (layouts 3xx) has gain at least `60/256`,
  from the two disjoint memberships of one representation (`double_gain`);
* a singly represented owner whose lower witness index is at most the top of
  the higher owner's mark has gain at least `75/512 ≥ 33/256` (`high_gain`;
  the case `k ≤ m` in the proof of Lemma sig:gain).

The case `k > m` of Lemma sig:gain is the named statement `HighGainOpen`.
Together they give the `gain` field of `DrawData`, and its `gainOne` field
when the type-one count `e` is zero.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table TSPGap
open scoped Classical

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

/-- Lemma sig:accept, first bound: every slot is selected with probability at
least `15/128`. -/
def AcceptBound : Prop := ∀ j, (15/128 : ℝ) ≤ D.picked j

/-- Lemma sig:gain, first inequality, in the case `k > m`: the lower witness index
exceeds the top of the higher owner's mark. -/
def HighGainOpen : Prop :=
  ∀ j (q : D.SinglePair j), D.height (D.mark q.k) < D.ht q.i → (33/256 : ℝ) ≤ D.gain j

theorem gain_double_of_accept (hh : D.Distinct) (complete : D.Coordinates)
    (acc : D.AcceptBound) {j : J} (h : D.Doubled j) : (60/256 : ℝ) ≤ D.gain j := by
  have g := D.double_gain hh complete j h.i h.k h.d h.b h.lt h.left h.double
  have h1 := acc h.i
  have h2 := acc h.k
  linarith

theorem gain_single_low (hh : D.Distinct) (reg : D.Regular) (acc : D.AcceptBound)
    {j : J} (q : D.SinglePair j) (hl : D.ht q.i ≤ D.height (D.mark q.k)) :
    (33/256 : ℝ) ≤ D.gain j := by
  have hm : D.Top (D.height (D.mark q.k)) (D.mark q.k) := D.height_top reg (hh.nz q.k)
  have ha : D.mark j = D.value q.k q.c + D.value q.i q.b := q.pair.trans (add_comm _ _)
  have g := D.high_gain hh reg.complete j q.k q.i q.c q.b q.earlier ha hm hl
  have h1 := acc q.k
  have h2 := acc q.i
  linarith

theorem gain_single (hh : D.Distinct) (reg : D.Regular) (acc : D.AcceptBound)
    (hi : D.HighGainOpen) {j : J} (q : D.SinglePair j) : (33/256 : ℝ) ≤ D.gain j := by
  by_cases hl : D.ht q.i ≤ D.height (D.mark q.k)
  · exact D.gain_single_low hh reg acc q hl
  · exact hi j q (lt_of_not_ge hl)

omit [Fintype J] in
theorem rates_g_single {j : J} (q : D.SinglePair j) :
    ((Profile.single q).rates.g : ℝ) = 33/256 := by
  simp only [Profile.rates, Rates.ofLayout, Rates.data, Profile.code]
  split_ifs <;> simp_all [number]

omit [Fintype J] in
theorem rates_g_double {j : J} (h : D.Doubled j) :
    ((Profile.double h).rates.g : ℝ) = 60/256 := by
  simp only [Profile.rates, Rates.ofLayout, Rates.data, Profile.code, doubleCode]
  split_ifs <;> simp_all [number]

/-- The `gain` field of `DrawData` (layouts 200 and 3xx). -/
theorem drawGain_of_accept (hh : D.Distinct) (reg : D.Regular) (acc : D.AcceptBound)
    (hi : D.HighGainOpen) (Z : D.Family) :
    ∀ j (p : D.Profile j), Z j = p → 200 ≤ number p.code → (p.rates.g : ℝ) ≤ D.gain j := by
  intro j p _ h200
  cases p with
  | empty no => simp [Profile.code, number] at h200
  | single q =>
    rw [D.rates_g_single q]
    exact D.gain_single hh reg acc hi q
  | double h =>
    rw [D.rates_g_double h]
    exact D.gain_double_of_accept hh reg.complete acc h

/-- The `gainOne` field of `DrawData` when the type-one count `e` vanishes. -/
theorem drawGainOne_of_accept (hh : D.Distinct) (reg : D.Regular) (acc : D.AcceptBound)
    (hi : D.HighGainOpen) (numbers : J → Totals) (he : ∀ j, (numbers j).e = 0) :
    ∀ j (q : D.SinglePair j), ((Profile.single q).rates.g : ℝ) + (numbers j).e/(4*16384*T)
      ≤ D.gain j := by
  intro j q
  rw [D.rates_g_single q, he j]
  simp only [zero_div, add_zero]
  exact D.gain_single hh reg acc hi q

end System
end Reservations.Selection
