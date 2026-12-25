import CloudKeepClose
import CloudSupportResult
import CloudSignFinal
import CloudJointMateExactTime

namespace Reservations.Paper.Spread
open MetricTSP ShiftMachine Laminar Turing Turing.MultiTapeTM Finset DirectedLP Fair.Search
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

-- This statement has no schedule input. Instantiate the proof-only class locally.
attribute [local instance] Reservations.Bands.Schedules.fallback

noncomputable def completeSolver :=
  solveMetric (portfolio (forSpokes Cable.Mate.branch) PhysicalData.concrete)

attribute [local irreducible] portfolio PhysicalData.concrete forSpokes

theorem completeSolver_time :
    ∃ cert : TM2ComputableInPolyTime matrixEncoding natEncoding completeSolver,
      ∀ i, Finite (cert.tm.Γ i) :=
  compile (solveMetric_poly (portfolio_time (forSpokes_time Cable.Mate.branch_poly)
    PhysicalData.concrete_poly))

theorem completeSolver_spec
    (plain : Reservations.Exterior.PanelChart.Endpoints)
    (mixed : Reservations.Exterior.MixedChart.Endpoints) :
    (∃ cert : TM2ComputableInPolyTime matrixEncoding natEncoding completeSolver,
      ∀ i, Finite (cert.tm.Γ i)) ∧
    ∀ {n : ℕ}, 3 ≤ n → ∀ c : Fin n → Fin n → ℚ,
      (∀ i j, c i j = c j i) → (∀ i j, 0 ≤ c i j) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      ∃ σ : Equiv.Perm (Fin n),
        completeSolver (n, (List.finRange n).flatMap fun i => (List.finRange n).map (c i)) =
          List.ofFn (fun i => (σ i).val) ∧
        ∀ x : Fin n → Fin n → ℝ, (∀ i j, x i j = x j i) →
          (∀ i j, 0 ≤ x i j) → (∀ i, x i i = 0) → (∀ i, (∑ j, x i j) = 2) →
          (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) →
          let C := ∑ i : Fin n, (c (σ i) (σ (finRotate n i)) : ℝ)
          let L := (∑ i, ∑ j, (c i j : ℝ) * x i j) / 2
          C ≤ (1499899562692 / 1000000000000 : ℝ) * L ∧
          (0 < L → C < (1499899562692 / 1000000000000 : ℝ) * L) := by
  exact polynomial_time _ (portfolio_time (forSpokes_time Cable.Mate.branch_poly)
      PhysicalData.concrete_poly)
    (ExcludesFloor.outstanding (portfolio_excludes (select:=Cable.Mate.branch) plain mixed (@Cable.Mate.branch_spec)
      PhysicalData.concrete_verified))

noncomputable def completeRounding :=
  solvePoint (portfolio (forSpokes Cable.Mate.branch) PhysicalData.concrete)

theorem completeRounding_spec
    (plain : Reservations.Exterior.PanelChart.Endpoints)
    (mixed : Reservations.Exterior.MixedChart.Endpoints) :
    (∃ cert : TM2ComputableInPolyTime suppliedEncoding natEncoding completeRounding,
      ∀ i, Finite (cert.tm.Γ i)) ∧
    ∀ {n : ℕ}, 3 ≤ n → ∀ c : Prices n, Metric c → ∀ xs : List ℚ,
      xs.length = (edgePairs n).length → IsHeldKarpFeasible (edgeVec n xs) →
      Delivers c (edgeVec n xs) (completeRounding (input c, xs)) := by
  refine ⟨compile (solvePoint_poly (portfolio_time (forSpokes_time Cable.Mate.branch_poly)
    PhysicalData.concrete_poly)), ?_⟩
  intro n hn c hc xs hl hx
  exact solvePoint_delivers
    (ExcludesFloor.outstanding (portfolio_excludes (select:=Cable.Mate.branch) plain mixed (@Cable.Mate.branch_spec)
      PhysicalData.concrete_verified)) hn hc hl hx

end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.completeSolver_spec

#print axioms Reservations.Paper.Spread.completeSolver_time
#print axioms Reservations.Paper.Spread.completeRounding_spec
