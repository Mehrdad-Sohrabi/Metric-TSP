import Reservations.PaperHomUnrep

/-!
# Acceptance of every slot, and the `gain` field, from `DescentA`

Glue between the acceptance bounds (`PaperDispatch.lean`) and the gains (`PaperGainMix.lean`).

* `UnrepShapesP`: the tests of an unrepresented mark (Draft 8204–8206, 8096–8098): no witnesses,
  every exclusion set of `R_j` contains an agreement `h_j + v_m(e)` at the marked top, the
  opposite tests are lower slots, and one agreement translate is adjoined to `H⁺` when
  represented.
* `acceptAll_ofP`: `AcceptAllP` (every slot, averaged over the optional coins) from `DescentA`
  for every rule, the single shapes, the double table and the unrepresented shapes
  (`acceptBound_ofP` for represented marks, `accept_unrepP` with `9/64` otherwise).
* `drawGain_ofP`: the `gain` field of `DrawData` for the paper's rule from the same data, the
  witness exclusions of single marks, the double witness configurations and `HighGainOpenP`.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

/-- The tests of an unrepresented mark `j` for the designation `b` under `DescentA`. -/
def UnrepShapesP {T : PaperTests J A} (P : D.DescentA T) (j : J) (b : Bool) : Prop :=
  T.wit j b = ∅ ∧
  (∀ S ∈ T.excl j, ∃ mm e, D.Top (D.ht mm) (D.mark j) ∧ D.mark j + D.value mm e ∈ S) ∧
  (∀ c ∈ T.opp j b, ∃ t e, D.ht t < D.ht j ∧ c = D.value t e) ∧
  (∀ mm, D.Top (D.ht mm) (D.mark j) → ∃ e,
    D.Represented (D.mark j + D.value mm e) → D.mark j + D.value mm e ∈ P.H)

variable [Fintype J]

/-- **Acceptance of every slot** (Lemma sig:accept, first bound, all marks). -/
theorem acceptAll_ofP (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (P : ∀ ω, D.DescentA (Tf ω))
    (hsingle : ∀ j b, ¬D.Double j → D.Represented (D.mark j) →
      ∃ q : D.SinglePair j, ∀ ω, D.SingleShapesP (Tf ω) q b)
    (hdouble : ∀ j b, D.Double j → ∃ h : D.Doubled j, D.DoubleTableP h w Tf b)
    (hunrep : ∀ j b, ¬D.Represented (D.mark j) → ∀ ω, D.UnrepShapesP (P ω) j b) :
    D.AcceptAllP w Tf := by
  intro k c
  by_cases hrep : D.Represented (D.mark k)
  · exact D.acceptBound_ofP hh complete w Tf hw hsum P hsingle hdouble k c hrep
  · refine mix_lowerP w _ _ hw hsum fun ω => ?_
    obtain ⟨hwit,hexcl,hoppl,hdel⟩ := hunrep k c hrep ω
    have := D.accept_unrepP hh complete (Tf ω) (P ω).hR (P ω).toDescentM (P ω).hopp k c hrep
      hwit hexcl hoppl hdel
    linarith only [this]

/-- **The `gain` field of `DrawData` for the paper's rule, from `DescentA`** (layouts 200 and
3xx), given the open case `HighGainOpenP`. -/
theorem drawGain_ofP (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (P : ∀ ω, D.DescentA (Tf ω))
    (hsingle : ∀ j b, ¬D.Double j → D.Represented (D.mark j) →
      ∃ q : D.SinglePair j, ∀ ω, D.SingleShapesP (Tf ω) q b)
    (hdouble : ∀ j b, D.Double j → ∃ h : D.Doubled j, D.DoubleTableP h w Tf b)
    (hunrep : ∀ j b, ¬D.Represented (D.mark j) → ∀ ω, D.UnrepShapesP (P ω) j b)
    (hi : D.HighGainOpenP w Tf)
    (hu : ∀ j (q : D.SinglePair j) ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ j (q : D.SinglePair j) ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hcfg : ∀ j (h : D.Doubled j), D.DoubleGainCfgP h w Tf) (Z : D.Family) :
    ∀ j (p : D.Profile j), Z j = p → 200 ≤ number p.code →
      (p.rates.g : ℝ) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j :=
  D.drawGainP hh reg w Tf hw (fun ω => (P ω).toDescentM) (fun ω => (P ω).hopp)
    (D.acceptAll_ofP hh reg.complete w Tf hw hsum P hsingle hdouble hunrep) hi hu hA hcfg Z

end System
end Reservations.Selection
