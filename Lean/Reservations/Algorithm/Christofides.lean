import ParityMachine
import MetricTSP.Algorithm.EulerPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# The executable Christofides–Serdyukov branch

Prim's algorithm, minimum parity correction and Euler shortcutting are
composed without random input. All three programs run on binary encodings.
The repair routine also works on a connected spanning simple graph other
than the particular minimum spanning tree.
-/

namespace Reservations.Christofides
open MetricTSP Turing Turing.MultiTapeTM
variable {n : ℕ} {c : Fin n → Fin n → ℕ}

def repair (p : List ℕ) (es : Edges) : Edges := es ++ Parity.correction p es

def plan (p : List ℕ) := repair p (Prim.tree p)

def run (p : List ℕ) : List ℕ := eulerShortcut (p.headD 0) (plan p)

def solve (p : MatrixInput) : List ℕ := run (normalize p)

theorem repair_poly : ComputableInPolyTime (fun p : List ℕ × Edges => repair p.1 p.2)
    (encPair natEncoding edgesEncoding) edgesEncoding := by
  have he := ComputableInPolyTime.snd natEncoding edgesEncoding
  exact (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
    (he.prod Parity.correction_poly)

theorem plan_poly : ComputableInPolyTime plan natEncoding edgesEncoding :=
  repair_poly.comp (ComputableInPolyTime.id'.prod Prim.tree_poly)

theorem run_poly : ComputableInPolyTime run natEncoding natEncoding :=
  eulerShortcut_polyTime.comp (header_poly.prod plan_poly)

theorem solve_poly : ComputableInPolyTime solve matrixEncoding natEncoding :=
  run_poly.comp normalize_poly

theorem repair_spec (hc : IsMetric c) {es : Edges} {F : Prim.Links n}
    (h : Represents es F.val) (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n)
    (hF : F ⊆ completeEdges (Fin n)) (hcon : (Prim.graph F).Connected) :
    ∃ M : Prim.Links n,
      Parity.Minimum (symCost c) (oddVertices F) (Parity.correction (instanceList c) es) M ∧
      Repaired (repair (instanceList c) es) (F.val + M.val) := by
  have hm := Parity.correction_spec hc h hb hF
  let M := matchingEdges n (Parity.correction (instanceList c) es)
  refine ⟨M, hm, ?_, ?_, even_mdeg_tree_add_matching hm.matching, ?_⟩
  · have hr := hm.repr
    unfold Represents at h hr ⊢
    rw [repair, List.map_append, ← Multiset.coe_add, h, hr, Multiset.map_add]
  · intro e he
    rcases Multiset.mem_add.mp he with hf | hj
    · exact mem_completeEdges.mp (hF (Finset.mem_val.mp hf))
    · exact (hm.matching.1 e (Finset.mem_val.mp hj)).1
  · exact hcon.mono (SimpleGraph.fromEdgeSet_mono
      (fun _ hf => Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr hf))))

theorem plan_spec (hc : IsMetric c) (hn : 0 < n) :
    ∃ F M : Prim.Links n, Prim.Result c F ∧
      Parity.Minimum (symCost c) (oddVertices F)
        (Parity.correction (instanceList c) (Prim.tree (instanceList c))) M ∧
      Repaired (plan (instanceList c)) (F.val + M.val) := by
  obtain ⟨F,hF⟩ := Prim.tree_spec hc hn
  obtain ⟨M,hM,hr⟩ := repair_spec hc hF.repr hF.bounds (hF.spanning hn).1 hF.connected
  exact ⟨F,M,hF,hM,hr⟩

theorem edge_cost (d : Prim.Cost n) (F M : Prim.Links n) :
    ((F.val + M.val).map d).sum = (∑ e ∈ F, d e) + ∑ e ∈ M, d e := by
  rw [Multiset.map_add, Multiset.sum_add]
  rfl

theorem run_spec (hc : IsMetric c) (hn : 2 ≤ n) :
    IsTour n (run (instanceList c)) ∧
    ∃ F M : Prim.Links n, Prim.Result c F ∧
      Parity.Minimum (symCost c) (oddVertices F)
        (Parity.correction (instanceList c) (Prim.tree (instanceList c))) M ∧
      (tourCost c (run (instanceList c)) : ℝ) ≤
        (∑ e ∈ F, symCost c e) + ∑ e ∈ M, symCost c e := by
  obtain ⟨F,M,hF,hM,hr⟩ := plan_spec hc (by omega)
  obtain ⟨ht,hcost⟩ := shortcut_repaired hn hc hr
  rw [edge_cost] at hcost
  exact ⟨ht,F,M,hF,hM,hcost⟩

theorem solve_spec {b : Prices n} (hb : Metric b) (hn : 3 ≤ n) :
    ∃ ht : IsTour n (solve (input b)), ∃ F M : Prim.Links n,
      Prim.Optimal b (Prim.rationalTree (input b)) F ∧
      Parity.Minimum (realCost b) (oddVertices F)
        (Parity.correction (normalize (input b)) (Prim.rationalTree (input b))) M ∧
      cycleCost b ht ≤ (∑ e ∈ F, realCost b e) + ∑ e ∈ M, realCost b e := by
  obtain ⟨ht,F,M,hF,hM,hcost⟩ := run_spec (intMatrix_metric hb) (by omega)
  rw [solve,Prim.rationalTree,normalize_input]
  refine ⟨ht,F,M,⟨hF.repr,hF.spanning (by omega),fun T hT => unscale_sum hb (hF.minimal T hT)⟩,
    ⟨hM.repr,hM.matching,hM.join,fun J hJ => unscale_sum hb (hM.minimal J hJ)⟩,?_⟩
  rw [tourCost_scaled hn hb ht, sum_symCost_scaled hb, sum_symCost_scaled hb, ← mul_add] at hcost
  exact le_of_mul_le_mul_left hcost (Nat.cast_pos.mpr (multiplier_pos _))

end Reservations.Christofides
