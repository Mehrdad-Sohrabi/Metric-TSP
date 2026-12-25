import Shift.Rows

/-!
# Computing and normalizing by the exact LP objective

The supplied vector is in lexicographic undirected edge order and the
matrix is in row-major order. Compute the dot product on the diagonal-free
edge list, once per label.
-/

namespace Reservations.ShiftMachine
open MetricTSP Finset Turing Turing.MultiTapeTM

def dotTerm (p : MatrixInput) (y : Prim.Pair × ℚ) : ℚ := value p y.1 * y.2

def objective (p : Raw) : ℚ :=
  (((edgePairs (Prim.cities (normalize p.1))).zip p.2).map (dotTerm p.1)).sum

def rescale (p : Raw) : Raw :=
  ((p.1.1,p.1.2.map (fun q => q / objective p)),p.2)

def divided {n : ℕ} (c : Prices n) (z : ℚ) : Prices n := fun e => c e / z

variable {n : ℕ} {c : Prices n} {xs : List ℚ}

lemma objective_correct (hc : Metric c) (hl : xs.length = (edgePairs n).length) :
    (objective (input c,xs) : ℝ) = TSPGap.lpCost (realCost c) (edgeVec n xs) := by
  have he : ((edgePairs n).zip xs).map (dotTerm (input c)) =
      List.ofFn (fun j : Fin (edgePairs n).length =>
        dotTerm (input c) ((edgePairs n)[j.val],xs.getD j.val 0)) := by
    refine List.ext_getElem (by simp [hl]) (fun i hi hj => ?_)
    rw [List.getElem_map,List.getElem_ofFn,List.getElem_zip]
    have hlt : i < xs.length := by simpa [hl] using hj
    simp only [List.getD_eq_getElem xs 0 hlt]
  dsimp only [objective]
  rw [normalize_input,Prim.cities_correct,he,cast_sum,List.map_ofFn,List.sum_ofFn,
    Near.prices_agree,MetricTSP.lpCost,sum_completeEdges_eq_sum_fin_edgePairs]
  refine sum_congr rfl fun j _ => ?_
  let e := (edgePairs n)[j.val]
  have hm := mem_edgePairs_prod.mp (List.getElem_mem (l := edgePairs n) j.isLt)
  let i : Fin n := ⟨e.1,hm.1.trans hm.2⟩
  let k : Fin n := ⟨e.2,hm.2⟩
  rw [edgeVec_edgeOfIdx]
  change ((value (input c) (i.val,k.val) * xs.getD j.val 0 : ℚ) : ℝ) =
    _ * (c s(i,k) : ℝ)
  rw [value_correct hc,Rat.cast_mul,mul_comm]

lemma divided_metric (hc : Metric c) {z : ℚ} (hz : 0 < z) : Metric (divided c z) := by
  refine ⟨fun e => div_nonneg (hc.nonneg e) hz.le,fun v => ?_,fun i j k => ?_⟩
  · simp [divided,hc.diag]
  · unfold divided
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hc.triangle _ _ _) hz.le

lemma rescale_correct (c : Prices n) (xs : List ℚ) :
    rescale (input c,xs) = (input (divided c (objective (input c,xs))),xs) := by
  simp only [rescale,input,table,List.map_flatMap,List.map_map,Function.comp_def,divided]

lemma divided_unit (hc : Metric c) (hl : xs.length = (edgePairs n).length)
    (hp : 0 < TSPGap.lpCost (realCost c) (edgeVec n xs)) :
    TSPGap.lpCost (realCost (divided c (objective (input c,xs)))) (edgeVec n xs) = 1 := by
  have h := objective_correct hc hl
  have hk (e : Sym2 (Fin n)) :
      realCost (divided c (objective (input c,xs))) e =
        realCost c e / TSPGap.lpCost (realCost c) (edgeVec n xs) := by
    rw [realCost,divided,Rat.cast_div,h]
    rfl
  conv_lhs =>
    rw [TSPGap.lpCost]
    simp only [hk, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_self hp.ne'

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair value

theorem dotTerm_poly :
    ComputableInPolyTime (fun p : MatrixInput × Prim.Pair × ℚ => dotTerm p.1 p.2)
      (encPair matrixEncoding (encPair Price.pairEnc encRat)) encRat := by
  have hp := fst matrixEncoding (encPair Price.pairEnc encRat)
  have hy := snd matrixEncoding (encPair Price.pairEnc encRat)
  exact rat_mul' (value_poly.comp (hp.prod hy.fst')) hy.snd'

theorem objective_poly : ComputableInPolyTime objective suppliedEncoding encRat := by
  have hp := fst matrixEncoding vectorEncoding
  have hxs := snd matrixEncoding vectorEncoding
  have hn := Prim.cities_poly.comp (normalize_poly.comp hp)
  have hz := (ComputableInPolyTime.zip Price.pairEnc encRat).comp ((Join.labels_poly.comp hn).prod hxs)
  exact sum_poly.comp (mapWith dotTerm_poly hp hz)

attribute [local irreducible] objective

theorem rescale_poly : ComputableInPolyTime rescale suppliedEncoding suppliedEncoding := by
  have hp := fst matrixEncoding vectorEncoding
  have hx := snd matrixEncoding vectorEncoding
  have hdiv := rat_div' (snd encRat encRat) (fst encRat encRat)
  have ht := mapWith hdiv objective_poly hp.snd'
  exact (hp.fst'.prod ht).prod hx

end
end Reservations.ShiftMachine
