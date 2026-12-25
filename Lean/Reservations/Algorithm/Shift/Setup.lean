import Shift.Correct
import Shift.Normalize

/-!
# Dispatch on the exact LP cost

At zero cost the program returns the city-order tour. At positive cost
it returns the normalized matrix, a certified minimum tree and one
simultaneous shift. Both the supplied-point and cost-only interfaces
use the same deterministic procedure.
-/

namespace Reservations.ShiftMachine
open MetricTSP Turing Turing.MultiTapeTM

abbrev Result := Bool × List ℕ × MatrixInput × Edges × ℚ
abbrev resultEnc := encPair encBool
  (encPair natEncoding (encPair matrixEncoding (encPair edgesEncoding encRat)))

def setup (p : Raw) : Result :=
  if objective p = 0 then (true,cityOrder p.1,p.1,[],1)
  else (false,[],(rescale p).1,chooseWithTree (rescale p))

def fromCosts (p : MatrixInput) := (lpVector p,setup (p,lpVector p))

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair objective rescale chooseWithTree

theorem setup_poly : ComputableInPolyTime setup suppliedEncoding resultEnc := by
  have hp := fst matrixEncoding vectorEncoding
  have ho := baseline_poly.comp (normalize_poly.comp hp)
  have ht := chooseWithTree_poly.comp rescale_poly
  have hzero : ComputableInPolyTime (fun p : Raw =>
      (true,cityOrder p.1,p.1,([] : Edges),(1:ℚ))) suppliedEncoding resultEnc :=
    (const true).prod (ho.prod (hp.prod (const ([],1))))
  have hpos : ComputableInPolyTime (fun p : Raw =>
      (false,([] : List ℕ),(rescale p).1,chooseWithTree (rescale p))) suppliedEncoding resultEnc :=
    (const false).prod ((const []).prod (rescale_poly.fst'.prod ht))
  exact ite_decide (rat_isZero' objective_poly) hzero hpos

theorem fromCosts_poly : ComputableInPolyTime fromCosts matrixEncoding
    (encPair vectorEncoding resultEnc) :=
  lpVector_poly.prod (setup_poly.comp (id'.prod lpVector_poly))

end

variable {n : ℕ} {c : Prices n} {xs : List ℚ}

lemma optimal_unscale {z : ℚ} (hz : 0 < z) {es : Edges} {F : Prim.Links n}
    (h : Prim.Optimal (divided c z) es F) : Prim.Optimal c es F := by
  have hsum (T : Prim.Links n) :
      ∑ e ∈ T, realCost (divided c z) e = (∑ e ∈ T, realCost c e) / (z:ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ => Rat.cast_div _ _
  refine ⟨h.repr,h.spanning,fun T hT => ?_⟩
  have hle := h.minimal T hT
  rw [hsum,hsum] at hle
  exact (div_le_div_iff_of_pos_right (Rat.cast_pos.mpr hz)).mp hle

def Prepared (hn : 3 ≤ n) (c : Prices n) (xs : List ℚ)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (out : Result) : Prop :=
  if out.1 then
    TSPGap.lpCost (realCost c) (edgeVec n xs) = 0 ∧ Delivers c (edgeVec n xs) out.2.1
  else
    ∃ z : ℚ, 0 < z ∧ (z : ℝ) = TSPGap.lpCost (realCost c) (edgeVec n xs) ∧
      out.2.2.1 = input (divided c z) ∧
      ∃ hd : Metric (divided c z),
      ∃ hu : TSPGap.lpCost (realCost (divided c z)) (edgeVec n xs) = 1,
      ∃ T, Prim.Optimal c out.2.2.2.1 T ∧
      ∃ ht : TSPGap.IsKruskal (-(realCost (divided c z))) T,
        Qualifies hn hd hx hu ht out.2.2.2.2

theorem setup_spec (hn : 3 ≤ n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) :
    Prepared hn c xs hx (setup (input c,xs)) := by
  have h := objective_correct hc hl
  unfold setup
  split <;> rename_i hz
  · have h0 : TSPGap.lpCost (realCost c) (edgeVec n xs) = 0 := by
      rw [← h,hz,Rat.cast_zero]
    refine ⟨h0,zero_machine.2 hn c hc _ hx ?_⟩
    rw [← Near.prices_agree]
    exact h0
  · have hp : 0 < TSPGap.lpCost (realCost c) (edgeVec n xs) := by
      have hn' := lp_nn (metric_gap hc) (Near.feasible_gap hx)
      exact lt_of_le_of_ne hn' (fun he => hz (Rat.cast_injective
        (h.trans (he.symm.trans Rat.cast_zero.symm))))
    have hq : 0 < objective (input c,xs) := Rat.cast_pos.mp (h.symm ▸ hp : (0 : ℝ) < _)
    have hd := divided_metric hc hq
    have hu := divided_unit hc hl hp
    obtain ⟨T,hT,ht,hgood⟩ := shift_machine.2 hn _ hd xs hl hx hu
    rw [rescale_correct]
    exact ⟨_,hq,h,rfl,hd,hu,T,optimal_unscale hq hT,ht,hgood⟩

theorem setup_machine :
    Machine suppliedEncoding resultEnc setup ∧
    ∀ {k : ℕ} (hn : 3 ≤ k) (d : Prices k), Metric d → ∀ ys : List ℚ,
      ys.length = (edgePairs k).length → ∀ hx : IsHeldKarpFeasible (edgeVec k ys),
      Prepared hn d ys hx (setup (input d,ys)) :=
  ⟨compile setup_poly,fun hn _ hd _ hl hx => setup_spec hn hd hl hx⟩

theorem fromCosts_machine :
    Machine matrixEncoding (encPair vectorEncoding resultEnc) fromCosts ∧
    ∀ {k : ℕ} (hn : 3 ≤ k) (d : Prices k), Metric d →
    let out := fromCosts (input d)
    out.1.length = (edgePairs k).length ∧
    ∃ ho : IsHeldKarpOptimal (realCost d) (edgeVec k out.1), Prepared hn d out.1 ho.1 out.2 := by
  refine ⟨compile fromCosts_poly,?_⟩
  intro k hn d hd
  obtain ⟨hl,ho⟩ := lp_machine.2 hn d hd
  exact ⟨hl,ho,setup_spec hn hd hl ho.1⟩

end Reservations.ShiftMachine
