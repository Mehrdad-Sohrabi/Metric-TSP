import Shift.Comparison
import JoinRepairSelection

/-!
# Comparing a generated test family against the baseline in the original prices

A reservation is computed after normalization. Its shore tests can then
be used directly on the original input. This transfer works for every
subsequent batch of trials that includes the generated candidate.
-/
namespace Reservations.ShiftMachine
open MetricTSP Finset Turing Turing.MultiTapeTM
open RecursiveTSP.Pricing hiding Edges

def proposal (m : MatrixInput) (b : Bundle) : Price.Trial := (b.2.2.2,tests m b)
def firstTrial (out : Construction) := proposal out.1.2.2.1 out.2
def fullCandidate (p : Raw) := firstTrial (constructForest p)
def pairSolve (p : Raw) := Price.select (p.1,[fullCandidate p])
def pairCosts (m : MatrixInput) := pairSolve (m,lpVector m)

abbrev trialEnc := encPair edgesEncoding (encList Price.sourceEnc)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encPair encList tests Price.select
  constructForest

theorem proposal_poly :
    ComputableInPolyTime (fun p : MatrixInput × Bundle => proposal p.1 p.2) finishEnc trialEnc :=
  (snd matrixEncoding bundleEnc).snd'.snd'.snd'.prod tests_poly

theorem firstTrial_poly : ComputableInPolyTime firstTrial constructionEnc trialEnc :=
  proposal_poly.comp ((fst resultEnc bundleEnc).snd'.snd'.fst'.prod (snd resultEnc bundleEnc))

theorem fullCandidate_poly : ComputableInPolyTime fullCandidate suppliedEncoding trialEnc :=
  firstTrial_poly.comp constructForest_poly

theorem pairSolve_poly : ComputableInPolyTime pairSolve suppliedEncoding natEncoding := by
  have hl := (ComputableInPolyTime.cons trialEnc).comp (fullCandidate_poly.prod (const []))
  exact Price.select_poly.comp ((fst matrixEncoding vectorEncoding).prod hl)

theorem pairCosts_poly : ComputableInPolyTime pairCosts matrixEncoding natEncoding :=
  pairSolve_poly.comp (id'.prod lpVector_poly)

end

variable {n m : ℕ} {c : Prices n} {x : Vec n} {F : Multiset (Sym2 (Fin n))}
  {es : Edges} {a : Price.TestsAt n m} {ts : Price.Trials} {z : ℚ}

lemma expense_scaled (c : Prices n) (z : ℚ) (x : Vec n)
    (F : Multiset (Sym2 (Fin n))) (a : Price.TestsAt n m) :
    expense (divided c z) x F a = expense c x F a / (z:ℝ) := by
  have hF : cost (realCost (divided c z)) F = cost (realCost c) F / (z:ℝ) := by
    induction F using Multiset.induction_on with
    | empty => simp [cost]
    | cons e F ih =>
      simp only [cost,Multiset.map_cons,Multiset.sum_cons,add_div] at ih ⊢
      rw [ih]
      exact congrArg (· + _) (Rat.cast_div _ _)
  rw [expense,expense,hF,add_div,Finset.sum_div]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  rw [← div_mul_eq_mul_div]
  exact congrArg (· * _) (Rat.cast_div _ _)

lemma candidate_bound (hn : 3 ≤ n) (hc : Metric c) (hx : x ∈ TSPGap.subtourLP n)
    (hin : (es,a.raw) ∈ ts) (hr : Represents es F) (ha : Price.Conditions a F)
    (ht : IsTour n (Price.select (input c,ts))) :
    cycleCost c ht ≤ expense c x F a + TSPGap.lpCost (realCost c) x / 2 := by
  obtain ⟨hv,hb⟩ := Price.solve_spec hn hc hx hr ha.admissible
  have hu : IsTour n (Price.run (input c,es,a.raw)) := by rw [a.run_input]; exact hv
  have hm := Price.candidate_mem hin hu
  have h := (Price.select_spec hn hc ts).choose_spec _ hm hu
  have hsame : cycleCost c hu = cycleCost c hv := by
    have he := a.run_input c es
    generalize Price.run (input c,es,a.raw) = u at hu he
    subst u
    rfl
  rw [hsame] at h
  rw [expense,add_right_comm]
  exact h.trans hb

variable {xs : List ℚ} {d : Bands (realCost (divided c z)) (edgeVec n xs)}
  {hx : IsHeldKarpFeasible (edgeVec n xs)} {b : Bundle}
  {K : Prim.Links n}

theorem proposal_bound (hn : 3 ≤ n) (hc : Metric c)
    (hz : 0 < z) (hz' : (z:ℝ) = TSPGap.lpCost (realCost c) (edgeVec n xs))
    (hd : Metric (divided c z))
    (hu : TSPGap.lpCost (realCost (divided c z)) (edgeVec n xs) = 1)
    (hK : TSPGap.IsKruskal (-(realCost (divided c z))) K)
    (v : Built d hx b) (hin : proposal (input (divided c z)) b ∈ ts)
    (ht : IsTour n (Price.select (input c,ts))) :
    cycleCost c ht ≤ (pairLimit hn hd hu hK v + 1/2) * TSPGap.lpCost (realCost c) (edgeVec n xs) := by
  obtain ⟨_,⟨t⟩⟩ := decode_tests hd v
  rw [proposal,t.raw] at hin
  have hh := candidate_bound hn hc (Near.feasible_gap hx) hin v.forest t.conditions ht
  have he := t.comparison hn hd hu hK
  rw [expense_scaled] at he
  have hle := (div_le_iff₀ (Rat.cast_pos.mpr hz)).mp he
  rw [hz'] at hle
  exact hh.trans (by linarith only [hle])

end Reservations.ShiftMachine
