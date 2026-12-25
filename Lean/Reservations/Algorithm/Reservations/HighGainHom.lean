import Reservations.HighGainCases
import Reservations.PaperClaim3Est

/-!
# sig:gain, case `k > m`: the homogeneous inputs from `homAll_descP`

`hg_open_of_cases` takes, for every single pair `q` of `h_j` with `top(h_i) < k`, the two
(sig:hom) bounds `HomBoundP w Tf q.i q.b (mark q.k)` (for `Z`) and
`HomBoundP w Tf q.k q.c (mark q.i)` (for `Y`), together with `AcceptAllP`, the unrepresented test
shapes of `h_i` and the shape "opposite tests of `p` are lower slots". All of these follow from
the global test shapes used by B (`homAll_descP`, `acceptAll_ofP`: `DescentA` for every rule,
`SingleShapesP` at represented singles, `DoubleTableP` at doubles, `UnrepShapesP` at
unrepresented marks).

* `hg_hom_pair`: both (sig:hom) inputs for a single pair (`d = h_k` and `d = h_i` are nonzero,
  below `n`, and differ from the other mark since the marks are injective).
* `hg_opp_low`: the opposite tests of every slot are lower slots, from the three shape families.
* `hg_open_of_shapes`: `HighGainOpenP` from `Distinct`, `Regular`, the weights, `DescentA`, the
  three shape families, the per-pair shapes of the canonical `D` (witness exclusions `{p}`,
  `{a}` in `R_j`; `R_i` sets and witnesses of `p` below the index of `a`) and `HgRepOpenP`.
-/

noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

/-- **Opposite tests are lower slots**, at every slot, from the three shape families. -/
theorem hg_opp_low {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A)
    (P : ∀ ω, D.DescentA (Tf ω))
    (hsingle : ∀ j b, ¬D.Double j → D.Represented (D.mark j) →
      ∃ q : D.SinglePair j, ∀ ω, D.SingleShapesP (Tf ω) q b)
    (hdouble : ∀ j b, D.Double j → ∃ h : D.Doubled j, D.DoubleTableP h w Tf b)
    (hunrep : ∀ j b, ¬D.Represented (D.mark j) → ∀ ω, D.UnrepShapesP (P ω) j b)
    (k : J) (c : Bool) (ω : Ω) :
    ∀ c' ∈ (Tf ω).opp k c, ∃ t e, D.ht t < D.ht k ∧ c' = D.value t e := by
  by_cases hd : D.Double k
  · obtain ⟨_, O, hO, hlow, -⟩ := hdouble k c hd
    rw [hO ω]
    exact hlow
  · by_cases hr : D.Represented (D.mark k)
    · obtain ⟨_, hq⟩ := hsingle k c hd hr
      exact (hq ω).2.2
    · exact (hunrep k c hr ω).2.2.1

variable [Fintype J]

/-- **Both (sig:hom) inputs of `hg_open_of_cases`** from `homAll_descP`. -/
theorem hg_hom_pair (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (P : ∀ ω, D.DescentA (Tf ω))
    (hsingle : ∀ j b, ¬D.Double j → D.Represented (D.mark j) →
      ∃ q : D.SinglePair j, ∀ ω, D.SingleShapesP (Tf ω) q b)
    (hdouble : ∀ j b, D.Double j → ∃ h : D.Doubled j, D.DoubleTableP h w Tf b)
    (hunrep : ∀ j b, ¬D.Represented (D.mark j) → ∀ ω, D.UnrepShapesP (P ω) j b)
    {j : J} (q : D.SinglePair j) :
    D.HomBoundP w Tf q.i q.b (D.mark q.k) ∧ D.HomBoundP w Tf q.k q.c (D.mark q.i) := by
  have hne : q.i ≠ q.k := fun h => by
    have := q.earlier
    rw [h] at this
    exact lt_irrefl _ this
  exact ⟨D.homAll_descP hh complete w Tf hw hsum P hsingle hdouble hunrep q.i q.b
      (D.mark_below q.k) (hh.nz q.k) (fun h => hne (hh.inj h).symm),
    D.homAll_descP hh complete w Tf hw hsum P hsingle hdouble hunrep q.k q.c
      (D.mark_below q.i) (hh.nz q.i) (fun h => hne (hh.inj h))⟩

/-- **`HighGainOpenP` from the global test shapes**, the per-pair shapes of the canonical `D` and
the remaining represented case `HgRepOpenP`: `hg_open_of_cases` with `AcceptAllP`
(`acceptAll_ofP`), both (sig:hom) inputs (`hg_hom_pair`), the opposite-test shape
(`hg_opp_low`) and the unrepresented shapes discharged. -/
theorem hg_open_of_shapes (hh : D.Distinct) (reg : D.Regular) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (P : ∀ ω, D.DescentA (Tf ω))
    (hsingle : ∀ j b, ¬D.Double j → D.Represented (D.mark j) →
      ∃ q : D.SinglePair j, ∀ ω, D.SingleShapesP (Tf ω) q b)
    (hdouble : ∀ j b, D.Double j → ∃ h : D.Doubled j, D.DoubleTableP h w Tf b)
    (hunrep : ∀ j b, ¬D.Represented (D.mark j) → ∀ ω, D.UnrepShapesP (P ω) j b)
    (hsh : ∀ j (q : D.SinglePair j), D.height (D.mark q.k) < D.ht q.i →
      (∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j) ∧
      (∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j) ∧
      (∀ ω, ∀ S ∈ (Tf ω).excl q.k, ∀ v ∈ S, D.Below (D.ht q.i) v) ∧
      (∀ ω, ∀ w ∈ (Tf ω).wit q.k q.c, D.Below (D.ht q.i) w))
    (hrest : D.HgRepOpenP w Tf) :
    D.HighGainOpenP w Tf := by
  have acc := D.acceptAll_ofP hh reg.complete w Tf hw hw1 P hsingle hdouble hunrep
  refine D.hg_open_of_cases hh reg w Tf hw hw1 P acc (fun j q hlt => ?_) hrest
  obtain ⟨hu, hA, hex, hwit⟩ := hsh j q hlt
  obtain ⟨hZ, hY⟩ := D.hg_hom_pair hh reg.complete w Tf hw hw1 P hsingle hdouble hunrep q
  exact ⟨hu, hA, hex, hwit, fun ω => D.hg_opp_low w Tf P hsingle hdouble hunrep q.k q.c ω,
    fun hr ω => hunrep q.k q.c hr ω, hZ, hY⟩

end System
end Reservations.Selection
