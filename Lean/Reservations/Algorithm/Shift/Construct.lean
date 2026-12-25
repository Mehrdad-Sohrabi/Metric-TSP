import Shift.Build

/-! # The common shift, greedy tree and odd-shore forest directly from rational data -/

namespace Reservations.ShiftMachine
open MetricTSP Turing Turing.MultiTapeTM

abbrev Construction := Result × Bundle
abbrev constructionEnc := encPair resultEnc bundleEnc

def constructForest (p : Raw) : Construction :=
  let out := setup p
  (out,if out.1 then default else buildForest ((out.2.2.1,out.2.2.2.2),p.2))

def forestFromCosts (p : MatrixInput) := (lpVector p,constructForest (p,lpVector p))

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair setup buildForest

theorem constructForest_poly : ComputableInPolyTime constructForest suppliedEncoding constructionEnc := by
  have ho := setup_poly.snd'.snd'
  have hp := ho.fst'.prod ho.snd'.snd'
  have hd := buildForest_poly.comp (hp.prod (snd matrixEncoding vectorEncoding))
  exact setup_poly.prod (ComputableInPolyTime.ite setup_poly.fst' (const default) hd)

theorem forestFromCosts_poly : ComputableInPolyTime forestFromCosts matrixEncoding
    (encPair vectorEncoding constructionEnc) :=
  lpVector_poly.prod (constructForest_poly.comp (id'.prod lpVector_poly))

end

variable {n : ℕ} {c : Prices n} {xs : List ℚ}

def Constructed (hn : 3 ≤ n) (c : Prices n) (xs : List ℚ)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (result : Construction) : Prop :=
  let out := result.1
  if out.1 then
    TSPGap.lpCost (realCost c) (edgeVec n xs) = 0 ∧ Delivers c (edgeVec n xs) out.2.1 ∧
      result.2 = default
  else
    ∃ z : ℚ, 0 < z ∧ (z : ℝ) = TSPGap.lpCost (realCost c) (edgeVec n xs) ∧
      out.2.2.1 = input (divided c z) ∧
      ∃ hd : Metric (divided c z),
      ∃ hu : TSPGap.lpCost (realCost (divided c z)) (edgeVec n xs) = 1,
      ∃ T, Prim.Optimal c out.2.2.2.1 T ∧
      ∃ ht : TSPGap.IsKruskal (-(realCost (divided c z))) T,
      ∃ ok : Qualifies hn hd hx hu ht out.2.2.2.2,
        Exhaustive (Bands.fromShift (realCost (divided c z))
          (edgeVec n xs) out.2.2.2.2 ok.1) hx result.2

theorem constructForest_spec (hn : 3 ≤ n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) :
    Constructed hn c xs hx (constructForest (input c,xs)) := by
  have h := setup_spec hn hc hl hx
  unfold Prepared at h
  dsimp only [Constructed,constructForest]
  split at h <;> rename_i he
  · simp only [ite_eq_left he]
    exact ⟨h.1,h.2,trivial⟩
  · simp only [ite_eq_right he]
    obtain ⟨z,hz,hz',hm,hd,hu,T,hT,ht,ok⟩ := h
    refine ⟨z,hz,hz',hm,hd,hu,T,hT,ht,ok,?_⟩
    rw [hm]
    exact buildForest_spec (by omega) hd hl hx rfl

theorem constructForest_machine :
    Machine suppliedEncoding constructionEnc constructForest ∧
    ∀ {k : ℕ} (hn : 3 ≤ k) (d : Prices k), Metric d → ∀ ys : List ℚ,
      ys.length = (edgePairs k).length → ∀ hx : IsHeldKarpFeasible (edgeVec k ys),
      Constructed hn d ys hx (constructForest (input d,ys)) :=
  ⟨compile constructForest_poly,fun hn _ hd _ hl hx => constructForest_spec hn hd hl hx⟩

theorem forestFromCosts_machine :
    Machine matrixEncoding (encPair vectorEncoding constructionEnc) forestFromCosts ∧
    ∀ {k : ℕ} (hn : 3 ≤ k) (d : Prices k), Metric d →
    let out := forestFromCosts (input d)
    out.1.length = (edgePairs k).length ∧
    ∃ ho : IsHeldKarpOptimal (realCost d) (edgeVec k out.1), Constructed hn d out.1 ho.1 out.2 := by
  refine ⟨compile forestFromCosts_poly,?_⟩
  intro k hn d hd
  obtain ⟨hl,ho⟩ := lp_machine.2 hn d hd
  exact ⟨hl,ho,constructForest_spec hn hd hl ho.1⟩

end Reservations.ShiftMachine
