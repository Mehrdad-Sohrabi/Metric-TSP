import Parity

/-!
# Standalone rational minimum-tree and minimum-join machines
-/

namespace Reservations
open MetricTSP Turing Turing.MultiTapeTM

variable {n : ℕ} {c : Prices n}

theorem sum_symCost_scaled (hc : Metric c) (F : Prim.Links n) :
    ∑ e ∈ F, symCost (intMatrix c) e =
      (multiplier (table c) : ℝ) * ∑ e ∈ F, realCost c e := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => symCost_scaled hc e

theorem unscale_sum (hc : Metric c) {F G : Prim.Links n}
    (h : ∑ e ∈ F, symCost (intMatrix c) e ≤ ∑ e ∈ G, symCost (intMatrix c) e) :
    ∑ e ∈ F, realCost c e ≤ ∑ e ∈ G, realCost c e := by
  rw [sum_symCost_scaled hc, sum_symCost_scaled hc] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr (multiplier_pos _))

namespace Prim

def rationalTree (p : MatrixInput) : Edges := tree (normalize p)

structure Optimal (c : Prices n) (es : Edges) (F : Links n) : Prop where
  repr : Represents es F.val
  spanning : IsSpanningTree (completeEdges (Fin n)) F
  minimal : ∀ T, (graph T).Connected → ∑ e ∈ F, realCost c e ≤ ∑ e ∈ T, realCost c e

theorem rationalTree_spec (hc : Metric c) (hn : 0 < n) :
    ∃ F, Optimal c (rationalTree (input c)) F := by
  obtain ⟨F,h⟩ := tree_spec (intMatrix_metric hc) hn
  rw [rationalTree, normalize_input]
  exact ⟨F,h.repr,h.spanning hn,fun T hT => unscale_sum hc (h.minimal T hT)⟩

theorem rationalTree_machine :
    Machine matrixEncoding edgesEncoding rationalTree ∧
    ∀ {k : ℕ}, 0 < k → ∀ b : Prices k, Metric b → ∃ F, Optimal b (rationalTree (input b)) F :=
  ⟨compile (tree_poly.comp normalize_poly), fun hn _ hc => rationalTree_spec hc hn⟩

end Prim

namespace Parity

def rationalJoin (p : MatrixInput × List ℕ) : Edges :=
  minMatching (normalize p.1) p.2

theorem rationalJoin_poly : ComputableInPolyTime rationalJoin
    (encPair matrixEncoding natEncoding) edgesEncoding := by
  have hp := normalize_poly.comp (ComputableInPolyTime.fst matrixEncoding natEncoding)
  exact minMatching_polyTime.comp (hp.prod (ComputableInPolyTime.snd matrixEncoding natEncoding))

theorem rationalJoin_spec (hc : Metric c)
    {O : Finset (Fin n)} (heven : Even O.card) {l : List (Fin n)}
    (hnd : l.Nodup) (hO : l.toFinset = O) :
    let es := rationalJoin (input c, l.map Fin.val)
    Minimum (realCost c) O es (matchingEdges n es) := by
  have h := minimum_spec (intMatrix_metric hc) heven hnd hO
  dsimp only [rationalJoin]
  rw [normalize_input]
  exact ⟨h.repr, h.matching, h.join, fun J hJ => unscale_sum hc (h.minimal J hJ)⟩

theorem rationalJoin_machine :
    Machine (encPair matrixEncoding natEncoding) edgesEncoding rationalJoin ∧
    ∀ {k : ℕ} (b : Prices k), Metric b → ∀ O : Finset (Fin k), Even O.card →
      ∀ l : List (Fin k), l.Nodup → l.toFinset = O →
        let es := rationalJoin (input b, l.map Fin.val)
        Minimum (realCost b) O es (matchingEdges k es) :=
  ⟨compile rationalJoin_poly, fun _ hc _ he _ hd ho => rationalJoin_spec hc he hd ho⟩

end Parity
end Reservations
