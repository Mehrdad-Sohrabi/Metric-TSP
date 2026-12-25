import PrimGridMass

/-!
# Computing G(a) and the LP mass of each priced failure set

All labels of price at least a are charged, even those whose two
endpoints were already connected by cheaper edges.
-/

namespace Reservations.Cells
open MetricTSP Finset Turing Turing.MultiTapeTM

abbrev Sample := Query × List ℚ
abbrev sampleEnc := encPair queryEnc vectorEncoding

def heavy (p : Query) (e : Prim.Pair) := !(edge p e.1 e.2)
def heavyMass (p : Sample) := mass (count p.1) p.2 (heavy p.1)
def gap (p : Sample) : ℚ := heavyMass p - ((partition p.1).length - 1 : ℚ)
def measure (p : (MatrixInput × List ℚ) × Price.Source) :=
  mass (Prim.cities (normalize p.1.1)) p.1.2 (Price.denied p.2)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair edge

theorem heavy_poly :
    ComputableInPolyTime (fun p : Sample × Prim.Pair => heavy p.1.1 p.2)
      (encPair sampleEnc Price.pairEnc) encBool := by
  have hp := (fst sampleEnc Price.pairEnc).fst'
  have he := snd sampleEnc Price.pairEnc
  have h := edge_poly.comp ((hp.prod he.fst').prod he.snd')
  exact (bool_not.comp h).of_enc_eq fun p => by
    simp only [Function.comp_apply,heavy]

theorem heavyMass_poly : ComputableInPolyTime heavyMass sampleEnc encRat :=
  mass_poly (f := fun p : Sample => heavy p.1)
    (count_poly.comp (fst queryEnc vectorEncoding)) (snd queryEnc vectorEncoding) heavy_poly

theorem gap_poly : ComputableInPolyTime gap sampleEnc encRat := by
  have hp := partition_poly.comp (fst queryEnc vectorEncoding)
  have hl := unary_to_binary.comp ((length_list natEncoding).comp hp)
  exact rat_sub' heavyMass_poly (rat_sub' (rat_natCast.comp hl) (const 1))

theorem measure_poly : ComputableInPolyTime measure (encPair suppliedEncoding Price.sourceEnc) encRat := by
  let E := encPair suppliedEncoding Price.sourceEnc
  have hp := fst suppliedEncoding Price.sourceEnc
  have ht := (snd suppliedEncoding Price.sourceEnc).comp (fst E Price.pairEnc)
  exact mass_poly (f := fun p : (MatrixInput × List ℚ) × Price.Source => Price.denied p.2)
    (Prim.cities_poly.comp (normalize_poly.comp hp.fst')) hp.snd' (Price.denied_poly.comp (ht.prod (snd E Price.pairEnc)))

end

variable {n m : ℕ} {c : Prices n} {xs : List ℚ}

lemma heavy_iff (hc : Metric c) (a : ℚ) (i j : Fin n) (hne : i ≠ j) :
    heavy (input c,a) (i.val,j.val) = true ↔ (a : ℝ) ≤ realCost c s(i,j) := by
  rw [heavy,Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ edge (input c,a) i.val j.val = true) ↔ _
  rw [edge_iff hc,TSPGap.edgeGraph_adj,RecursiveTSP.Price.low,mem_filter]
  simp [TSPGap.edgeFinset,hne]

theorem gap_correct (hc : Metric c) (a : ℚ)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) :
    (gap ((input c,a),xs) : ℝ) =
      RecursiveTSP.Price.defect (realCost c) (edgeVec n xs) (a : ℝ) := by
  dsimp only [gap,heavyMass]
  rw [count_input, Rat.cast_sub, Rat.cast_sub,Rat.cast_natCast,Rat.cast_one,
    partition_size hc, mass_correct hl hx _ (fun e => (a : ℝ) ≤ realCost c e) (heavy_iff hc a),
    RecursiveTSP.Price.defect,TSPGap.levelSet,Finset.sum_filter]
  rfl

theorem measure_correct (c : Prices n)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (a : Price.TestsAt n m) (i : Fin m) :
    (measure ((input c,xs),a.source i) : ℝ) =
      ∑ e ∈ TSPGap.cutEdges (a.U i) \ a.S i, edgeVec n xs e := by
  dsimp only [measure]
  rw [normalize_input, Prim.cities_correct, mass_correct hl hx _ (fun e => e ∈ a.rules.B i)
    (fun u v _ => (a.mem_bad i u v).symm),← Finset.sum_filter,Finset.filter_mem_eq_inter,
    ← a.bad_exact]
  have hsub : a.rules.B i ⊆ completeEdges (Fin n) := by
    rw [a.bad_exact, Near.cuts_agree]
    exact sdiff_subset.trans (filter_subset _ _)
  rw [inter_eq_right.mpr hsub]

theorem gap_machine :
    Machine sampleEnc encRat gap ∧
    ∀ {k : ℕ}, 1 ≤ k → ∀ d : Prices k, Metric d → ∀ a : ℚ, ∀ ys : List ℚ,
      ys.length = (edgePairs k).length → IsHeldKarpFeasible (edgeVec k ys) →
      (gap ((input d,a),ys) : ℝ) = RecursiveTSP.Price.defect (realCost d) (edgeVec k ys) a ∧
      0 ≤ gap ((input d,a),ys) := by
  refine ⟨compile gap_poly,?_⟩
  intro k hn d hd a ys hl hx
  have he := gap_correct hd a hl hx
  refine ⟨he,Rat.cast_nonneg (K := ℝ) |>.mp ?_⟩
  rw [he]
  exact RecursiveTSP.Price.defect_nonneg (Near.feasible_gap hx) ⟨0,hn⟩ _ _

end Reservations.Cells
