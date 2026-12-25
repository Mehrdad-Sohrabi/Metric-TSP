import Shift.Full
import Shift.Rebuild

/-! # Building the full and positive-list tours in one deterministic run -/
namespace Reservations.ShiftMachine
open MetricTSP Turing Turing.MultiTapeTM

def shortTrial (xs : List ℚ) (out : Construction) : Price.Trial :=
  let m := out.1.2.2.1
  let p := ((m,out.1.2.2.2.2),xs)
  proposal m (positiveBundle p out.2.1)

def bothTrials (p : Raw) : Price.Trials :=
  let out := constructForest p
  [firstTrial out,shortTrial p.2 out]

def bothSolve (p : Raw) := Price.select (p.1,bothTrials p)
def bothCosts (m : MatrixInput) := bothSolve (m,lpVector m)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair proposal positiveBundle
  constructForest firstTrial Price.select

theorem shortTrial_poly :
    ComputableInPolyTime (fun p : List ℚ × Construction => shortTrial p.1 p.2)
      (encPair vectorEncoding constructionEnc) trialEnc := by
  have hx := fst vectorEncoding constructionEnc
  have ho := snd vectorEncoding constructionEnc
  have hm := ho.fst'.snd'.snd'.fst'
  have hs := ho.fst'.snd'.snd'.snd'.snd'
  have hp := (hm.prod hs).prod hx
  have hnew := positiveBundle_poly.comp (hp.prod ho.snd'.fst')
  exact proposal_poly.comp (hm.prod hnew)

attribute [local irreducible] shortTrial

theorem bothTrials_poly : ComputableInPolyTime bothTrials suppliedEncoding Price.batchEnc := by
  have ha := firstTrial_poly.comp constructForest_poly
  have hb := shortTrial_poly.comp ((snd matrixEncoding vectorEncoding).prod constructForest_poly)
  have hc := ComputableInPolyTime.cons trialEnc
  exact hc.comp (ha.prod (hc.comp (hb.prod (const []))))

theorem bothSolve_poly : ComputableInPolyTime bothSolve suppliedEncoding natEncoding :=
  Price.select_poly.comp ((fst matrixEncoding vectorEncoding).prod bothTrials_poly)

theorem bothCosts_poly : ComputableInPolyTime bothCosts matrixEncoding natEncoding :=
  bothSolve_poly.comp (id'.prod lpVector_poly)

end

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {z : ℚ}
  {d : Bands (realCost (divided c z)) (edgeVec n xs)}
  {hx : IsHeldKarpFeasible (edgeVec n xs)} {b : Bundle} {ts : Price.Trials}

theorem scaled_expense (hn : 3 ≤ n) (hc : Metric c)
    (hz : 0 < z) (hz' : (z:ℝ) = TSPGap.lpCost (realCost c) (edgeVec n xs))
    (v : Built d hx b) {m : ℕ} (t : Decoded v m)
    (hin : proposal (input (divided c z)) b ∈ ts)
    (ht : IsTour n (Price.select (input c,ts))) {r : ℝ}
    (hcost : expense (divided c z) (edgeVec n xs) v.choice.kept t.profile ≤ r) :
    cycleCost c ht ≤ (r + 1/2) * TSPGap.lpCost (realCost c) (edgeVec n xs) := by
  rw [proposal,t.raw] at hin
  have hh := candidate_bound hn hc (Near.feasible_gap hx) hin v.forest t.conditions ht
  rw [expense_scaled] at hcost
  have hle := (div_le_iff₀ (Rat.cast_pos.mpr hz)).mp hcost
  rw [hz'] at hle
  exact hh.trans (by linarith only [hle])

end Reservations.ShiftMachine
