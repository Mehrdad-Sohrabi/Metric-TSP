import Reservations.PaperAcceptAll

/-!
# The double gain configuration in the disjoint cases (Draft 8454–8460)

`DoubleGainCfgP` holds, with disjoint memberships, whenever the witnesses of the designation
`true` contain, under every rule of the family:

* a representation of `h_j`, `{u, A}` or `{u', B}` (`cfg_repP`, `cfg_rep'P`; (sig:product) and
  `double_survivesM`);
* the partners `{u, u'}` (`cfg_partnersP`);
* `{A, B}` when `h_m = A + B` is doubly represented (`cfg_markP`);
* a slot `y` at the owner `i` of `u, u'` and a slot `w` below it that `R_i` tests
  (`{w} ∈ excl i`, e.g. `u` and `B` when `h_m` is single) (`cfg_exclP`).

With `AcceptAllP` each gives `60/256 ≤ gain` by `gain_double_mixP`.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

variable [Fintype J]

theorem cfg_repP {j : J} (h : D.Doubled j) {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (Tf : Ω → PaperTests J A) (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (hW : ∀ ω, D.value h.i h.d ∈ (Tf ω).wit j true ∧ D.value h.k h.b ∈ (Tf ω).wit j true) :
    D.DoubleGainCfgP h w Tf :=
  ⟨h.i,h.k,h.d,h.b,le_rfl,h.lt.le,hW,Or.inl fun ω x s =>
    D.disj_repP (Tf ω) (Δ ω) (hopp ω) x s h⟩

theorem cfg_rep'P {j : J} (h : D.Doubled j) {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (Tf : Ω → PaperTests J A) (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (hW : ∀ ω, D.value h.i (!h.d) ∈ (Tf ω).wit j true ∧ D.value h.l h.c ∈ (Tf ω).wit j true) :
    D.DoubleGainCfgP h w Tf :=
  ⟨h.i,h.l,!h.d,h.c,le_rfl,h.lt'.le,hW,Or.inl fun ω x s =>
    D.disj_rep'P (Tf ω) (Δ ω) (hopp ω) x s h⟩

theorem cfg_partnersP {j : J} (h : D.Doubled j) {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (Tf : Ω → PaperTests J A)
    (hW : ∀ ω, D.value h.i h.d ∈ (Tf ω).wit j true ∧ D.value h.i (!h.d) ∈ (Tf ω).wit j true) :
    D.DoubleGainCfgP h w Tf :=
  ⟨h.i,h.i,h.d,!h.d,le_rfl,le_rfl,hW,Or.inl fun ω x s =>
    D.disj_partnersP (D.paperRule (Tf ω)) x s h.i h.d⟩

theorem cfg_markP {j : J} (h : D.Doubled j) {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (Tf : Ω → PaperTests J A) (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b)
    (hdm : D.Double h.i)
    (hW : ∀ ω, D.value h.k h.b ∈ (Tf ω).wit j true ∧ D.value h.l h.c ∈ (Tf ω).wit j true) :
    D.DoubleGainCfgP h w Tf :=
  ⟨h.k,h.l,h.b,h.c,h.lt.le,h.lt'.le,hW,Or.inl fun ω x s =>
    D.disj_markP (Tf ω) (Δ ω) (hopp ω) x s h.parent hdm⟩

theorem cfg_exclP {j : J} (h : D.Doubled j) {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (Tf : Ω → PaperTests J A) {l : J} {c e : Bool} (hl : D.ht l < D.ht h.i)
    (hex : ∀ ω, ({D.value l e} : Finset A) ∈ (Tf ω).excl h.i)
    (hW : ∀ ω, D.value h.i c ∈ (Tf ω).wit j true ∧ D.value l e ∈ (Tf ω).wit j true) :
    D.DoubleGainCfgP h w Tf :=
  ⟨h.i,l,c,e,le_rfl,hl.le,hW,Or.inl fun ω x s =>
    D.disj_exclP (Tf ω) x s hl (hex ω)⟩

/-- The type-3 gain in the disjoint configurations, from `DescentA` and acceptance. -/
theorem gain_double_disj_ofP (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (P : ∀ ω, D.DescentA (Tf ω))
    (acc : D.AcceptAllP w Tf) {j : J} (h : D.Doubled j)
    (hW : (∀ ω, D.value h.i h.d ∈ (Tf ω).wit j true ∧ D.value h.k h.b ∈ (Tf ω).wit j true) ∨
      (∀ ω, D.value h.i (!h.d) ∈ (Tf ω).wit j true ∧ D.value h.l h.c ∈ (Tf ω).wit j true) ∨
      (∀ ω, D.value h.i h.d ∈ (Tf ω).wit j true ∧ D.value h.i (!h.d) ∈ (Tf ω).wit j true) ∨
      (D.Double h.i ∧
        ∀ ω, D.value h.k h.b ∈ (Tf ω).wit j true ∧ D.value h.l h.c ∈ (Tf ω).wit j true)) :
    (60/256 : ℝ) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  have hcfg : D.DoubleGainCfgP h w Tf := by
    rcases hW with h1|h1|h1|⟨hdm,h1⟩
    · exact D.cfg_repP h w Tf (fun ω => (P ω).toDescentM) (fun ω => (P ω).hopp) h1
    · exact D.cfg_rep'P h w Tf (fun ω => (P ω).toDescentM) (fun ω => (P ω).hopp) h1
    · exact D.cfg_partnersP h w Tf h1
    · exact D.cfg_markP h w Tf (fun ω => (P ω).toDescentM) (fun ω => (P ω).hopp) hdm h1
  exact D.gain_double_mixP hh complete w Tf hw (fun ω => (P ω).toDescentM) (fun ω => (P ω).hopp)
    acc h hcfg

end System
end Reservations.Selection
