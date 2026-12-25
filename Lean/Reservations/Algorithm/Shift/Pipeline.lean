import Shift.Timeline

/-!
# Deterministic compilation from rational input to all pair schedules

The same machine handles the zero-cost return and all positive-cost
instances. When the input omits an LP point, the first step uses the
verified LP solver. Its optimal vector is retained in the output.
-/

namespace Reservations.ShiftMachine
open MetricTSP Turing Turing.MultiTapeTM

abbrev Output := Result × Layout
abbrev outputEnc := encPair resultEnc layoutEnc

def runPlans (p : Raw) : Output :=
  let out := setup p
  (out,if out.1 then [] else schedules (out.2.2.1,p.2) out.2.2.2.2)

def pipeline (p : MatrixInput) := (lpVector p,runPlans (p,lpVector p))

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair setup schedules

theorem runPlans_poly : ComputableInPolyTime runPlans suppliedEncoding outputEnc := by
  have ho := setup_poly.snd'.snd'
  have hp := ho.fst'.prod (snd matrixEncoding vectorEncoding)
  have hd := schedules_poly.comp (hp.prod ho.snd'.snd')
  exact setup_poly.prod (ComputableInPolyTime.ite setup_poly.fst' (const []) hd)

theorem pipeline_poly : ComputableInPolyTime pipeline matrixEncoding
    (encPair vectorEncoding outputEnc) :=
  lpVector_poly.prod (runPlans_poly.comp (id'.prod lpVector_poly))

end

variable {n : ℕ} {c : Prices n} {xs : List ℚ}

def Planned (hn : 3 ≤ n) (c : Prices n) (xs : List ℚ)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (result : Output) : Prop :=
  let out := result.1
  if out.1 then
    TSPGap.lpCost (realCost c) (edgeVec n xs) = 0 ∧ Delivers c (edgeVec n xs) out.2.1 ∧
      result.2 = []
  else
    ∃ z : ℚ, 0 < z ∧ (z : ℝ) = TSPGap.lpCost (realCost c) (edgeVec n xs) ∧
      out.2.2.1 = input (divided c z) ∧
      ∃ hd : Metric (divided c z),
      ∃ hu : TSPGap.lpCost (realCost (divided c z)) (edgeVec n xs) = 1,
      ∃ T, Prim.Optimal c out.2.2.2.1 T ∧
      ∃ ht : TSPGap.IsKruskal (-(realCost (divided c z))) T,
      ∃ ok : Qualifies hn hd hx hu ht out.2.2.2.2,
        HasSchedules result.2 (Bands.fromShift (realCost (divided c z))
          (edgeVec n xs) out.2.2.2.2 ok.1) hx

theorem runPlans_spec (hn : 3 ≤ n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) :
    Planned hn c xs hx (runPlans (input c,xs)) := by
  have h := setup_spec hn hc hl hx
  unfold Prepared at h
  dsimp only [Planned,runPlans]
  split at h <;> rename_i he
  · simp only [ite_eq_left he]
    exact ⟨h.1,h.2,trivial⟩
  · simp only [ite_eq_right he]
    obtain ⟨z,hz,hz',hm,hd,hu,T,hT,ht,ok⟩ := h
    refine ⟨z,hz,hz',hm,hd,hu,T,hT,ht,ok,?_⟩
    rw [hm]
    exact schedules_spec (by omega) hd hl hx rfl

theorem runPlans_machine :
    Machine suppliedEncoding outputEnc runPlans ∧
    ∀ {k : ℕ} (hn : 3 ≤ k) (d : Prices k), Metric d → ∀ ys : List ℚ,
      ys.length = (edgePairs k).length → ∀ hx : IsHeldKarpFeasible (edgeVec k ys),
      Planned hn d ys hx (runPlans (input d,ys)) :=
  ⟨compile runPlans_poly,fun hn _ hd _ hl hx => runPlans_spec hn hd hl hx⟩

theorem pipeline_machine :
    Machine matrixEncoding (encPair vectorEncoding outputEnc) pipeline ∧
    ∀ {k : ℕ} (hn : 3 ≤ k) (d : Prices k), Metric d →
    let out := pipeline (input d)
    out.1.length = (edgePairs k).length ∧
    ∃ ho : IsHeldKarpOptimal (realCost d) (edgeVec k out.1), Planned hn d out.1 ho.1 out.2 := by
  refine ⟨compile pipeline_poly,?_⟩
  intro k hn d hd
  obtain ⟨hl,ho⟩ := lp_machine.2 hn d hd
  exact ⟨hl,ho,runPlans_spec hn hd hl ho.1⟩

end Reservations.ShiftMachine
