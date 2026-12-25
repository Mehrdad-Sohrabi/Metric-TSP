import CloudSecondSampler
import CloudSecondBridgeMean
import CloudSecondSamplerTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Averaging over the compressed final population selects one of the computed quotient joins. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

namespace Select

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}
    {π : Reduction} {C : Source D} {f : Compression} {L : Pool}
variable {solve : JoinSolver} {u : I → ℝ} {t m₀ : J → ℝ}

attribute [local irreducible] sampler catalog paperPair

theorem outputs_spec
    (h : Reads p D e B edge (D.ordinary u r t) m₀ row own)
    (hs : Solves solve) (hg : Cographic G edge D.raw) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i)) (hπ : Reflects π D own C.δ)
    (hm : 0 < mass (sampler f p π)) :
    ∃ z ∈ outputs solve f p π, ∃ y : Mask A, Encoded D row z y ∧
      distribution D own (sampler f p π) (fun z => D.evaluation u r t m₀ (price C z))
        ≤ D.val u r t m₀ y := by
  obtain ⟨s,mem,ge⟩ := mean_witness hm
    (fun s => D.evaluation u r t m₀ (price C (unpack D own s)))
  have hd (j) : s.1.2.2.contains (own j).1.1 = (unpack D own s.1).s j := rfl
  obtain ⟨z,hz,y,hy,le⟩ := h.paperPair_spec hs hg hc hb C.hh hπ
    (flashes (D:=D) (own:=own) s.1) (eval_rows h s.1) hd
  exact ⟨z,List.mem_flatMap.mpr ⟨s,mem,hz⟩,y,hy,ge.trans le⟩

end Select

open Select
attribute [local irreducible] Select.outputs Select.sampler Search.compress exactSolver

theorem second_of_comparison (hcmp : ComparisonBound) :
    SecondGuarantee (Select.outputs exactSolver Search.compress) := by
  intro I J A V _ _ _ _ _ _ D l _ n m k B e p u r t w row own h hg hb hu _ _ π P hπ a cnts
  let C : Source D := ⟨hg.distinct,P.descend⟩
  obtain ⟨hm,H⟩ := sampler_law (C:=C) h hg.regular.complete hb hπ Search.compress_exact
  have hc := hcmp hg.regular hb hg.distinct P a _ H cnts
  obtain ⟨z,hz,y,hy,hv⟩ := outputs_spec (f:=Search.compress) (C:=C) h solver_exact hg.graphic
    hg.regular.complete hb hπ hm
  have hn : 0 ≤ reserve u r t w := by
    unfold reserve buffer
    positivity
  exact ⟨z,hz,y,hy,(H.price_floor hg.regular hc hu r t w).trans
    (hv.trans (le_add_of_nonneg_right hn))⟩

end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Select.outputs_spec
#print axioms Reservations.Paper.Fair.Search.second_of_comparison
