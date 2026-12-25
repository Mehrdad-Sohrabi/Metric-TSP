import Reservations.PaperHomAll

/-!
# The double gain configuration in the union case (Draft 8446–8461)

Two witnesses `w₁, w₂` of the designation `true` at owners `k₂` below `k₁`, plus the optional
witness `o` whose membership is disjoint from both. The (sig:union) input
`E[(1 - I_{k₁}) F(w₂)] ≥ 3/64` is (sig:hom) for `w₂` with `d = h_{k₁}` (`HomBoundP`, available
for every slot by `homAll_ofP`), and the optional input is `opt_indepP`.

* `cfg_unionP`: `DoubleGainCfgP` from these inputs.
* `gain_double_union_ofP`: `60/256 ≤ gain` at such a double, from `DescentA`, `AcceptAllP`,
  `HomBoundP` for `w₂` and the optional input (`51/256 + (5/16)(15/128) > 60/256`).
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

variable [Fintype J]

theorem cfg_unionP {j : J} (h : D.Doubled j) {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (Tf : Ω → PaperTests J A) {k₁ k₂ k₃ : J} {c₁ c₂ c₃ : Bool} (hk₁ : D.ht k₁ ≤ D.ht h.i)
    (hlt : D.ht k₂ < D.ht k₁) (hk₃ : D.ht k₃ ≤ D.ht h.i)
    (hW : ∀ ω, D.value k₁ c₁ ∈ (Tf ω).wit j true ∧ D.value k₂ c₂ ∈ (Tf ω).wit j true)
    (hd₁ : ∀ ω x s, ¬(D.FallsR (D.paperRule (Tf ω)) x s (D.value k₃ c₃) ∧
      D.FallsR (D.paperRule (Tf ω)) x s (D.value k₁ c₁)))
    (hd₂ : ∀ ω x s, ¬(D.FallsR (D.paperRule (Tf ω)) x s (D.value k₃ c₃) ∧
      D.FallsR (D.paperRule (Tf ω)) x s (D.value k₂ c₂)))
    (hhom : D.HomBoundP w Tf k₂ c₂ (D.mark k₁))
    (hopt : (5/16) * (15/128) ≤ ∑ ω, w ω * (ind (D.value k₃ c₃ ∈ (Tf ω).wit j true) *
      D.pickedR (D.paperRule (Tf ω)) k₃ c₃)) :
    D.DoubleGainCfgP h w Tf := by
  have hS := samples_pos (J := J)
  refine ⟨k₁,k₂,c₁,c₂,hk₁,(hlt.trans_le hk₁).le,hW,Or.inr ⟨hlt,k₃,c₃,hk₃,hd₁,hd₂,?_,hopt⟩⟩
  unfold HomBoundP at hhom
  have e : ∑ ω, w ω * (D.E 0 (fun x => (1 - miss (D.mark k₁) x) *
      D.massR (D.paperRule (Tf ω)) x (D.value k₂ c₂)) / samples J) =
      (∑ ω, w ω * D.E 0 (fun x => (1 - miss (D.mark k₁) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value k₂ c₂))) / samples J := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun ω _ => by ring
  rw [e, le_div_iff₀ hS]
  linarith only [hhom]

/-- The type-3 gain in the union case with the optional witness. -/
theorem gain_double_union_ofP (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type}
    [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (P : ∀ ω, D.DescentA (Tf ω)) (acc : D.AcceptAllP w Tf) {j : J} (h : D.Doubled j)
    {k₁ k₂ k₃ : J} {c₁ c₂ c₃ : Bool} (hk₁ : D.ht k₁ ≤ D.ht h.i)
    (hlt : D.ht k₂ < D.ht k₁) (hk₃ : D.ht k₃ ≤ D.ht h.i)
    (hW : ∀ ω, D.value k₁ c₁ ∈ (Tf ω).wit j true ∧ D.value k₂ c₂ ∈ (Tf ω).wit j true)
    (hd₁ : ∀ ω x s, ¬(D.FallsR (D.paperRule (Tf ω)) x s (D.value k₃ c₃) ∧
      D.FallsR (D.paperRule (Tf ω)) x s (D.value k₁ c₁)))
    (hd₂ : ∀ ω x s, ¬(D.FallsR (D.paperRule (Tf ω)) x s (D.value k₃ c₃) ∧
      D.FallsR (D.paperRule (Tf ω)) x s (D.value k₂ c₂)))
    (hhom : D.HomBoundP w Tf k₂ c₂ (D.mark k₁))
    (hopt : (5/16) * (15/128) ≤ ∑ ω, w ω * (ind (D.value k₃ c₃ ∈ (Tf ω).wit j true) *
      D.pickedR (D.paperRule (Tf ω)) k₃ c₃)) :
    (60/256 : ℝ) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j :=
  D.gain_double_mixP hh complete w Tf hw (fun ω => (P ω).toDescentM) (fun ω => (P ω).hopp) acc h
    (D.cfg_unionP h w Tf hk₁ hlt hk₃ hW hd₁ hd₂ hhom hopt)

end System
end Reservations.Selection
