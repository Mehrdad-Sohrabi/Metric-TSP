import PrimGridPartition
import JoinRepairTests

/-!
# Exact masses, including every heavy edge and every forbidden label

The LP entries have separate denominators. Clear them once, filter using
the test under consideration and divide the integer numerator by the
positive product of denominators. This gives a uniform polynomial
certificate for several kinds of tests.
-/

namespace Reservations.Cells
open MetricTSP Finset Turing Turing.MultiTapeTM

def numerator (n : ℕ) (xs : List ℚ) (test : Prim.Pair → Bool) :=
  (((edgePairs n).zip xs).map fun y =>
    if test y.1 then clearEntry (multiplier xs) y.2 else 0).sum

def mass (n : ℕ) (xs : List ℚ) (test : Prim.Pair → Bool) : ℚ :=
  (numerator n xs test : ℚ) / multiplier xs

variable {n : ℕ} {xs : List ℚ}

lemma mass_correct (hl : xs.length = (edgePairs n).length)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (test : Prim.Pair → Bool)
    (P : Sym2 (Fin n) → Prop) [DecidablePred P]
    (h : ∀ i j : Fin n, i ≠ j → (test (i.val,j.val) = true ↔ P s(i,j))) :
    (mass n xs test : ℝ) =
      ∑ e ∈ completeEdges (Fin n), if P e then edgeVec n xs e else 0 := by
  let g := fun y : Prim.Pair × ℚ => if test y.1 then clearEntry (multiplier xs) y.2 else 0
  have he : ((edgePairs n).zip xs).map g =
      List.ofFn (fun j : Fin (edgePairs n).length =>
        g ((edgePairs n)[j.val],xs.getD j.val 0)) := by
    refine List.ext_getElem (by simp [hl]) (fun i hi hj => ?_)
    rw [List.getElem_map,List.getElem_ofFn,List.getElem_zip]
    have hlen : i < xs.length := by simpa [hl] using hj
    simp only [List.getD_eq_getElem xs 0 hlen]
  have hp : (0 : ℝ) < multiplier xs := Nat.cast_pos.mpr (multiplier_pos _)
  unfold mass numerator
  rw [he,List.sum_ofFn,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Nat.cast_sum,
    div_eq_iff hp.ne',sum_completeEdges_eq_sum_fin_edgePairs,mul_comm,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  let e := (edgePairs n)[j.val]
  have hm := mem_edgePairs_prod.mp (List.getElem_mem (l := edgePairs n) j.isLt)
  let i : Fin n := ⟨e.1,hm.1.trans hm.2⟩
  let k : Fin n := ⟨e.2,hm.2⟩
  have hne : i ≠ k := fun hh => hm.1.ne (congrArg Fin.val hh)
  have ht : test e = true ↔ P (edgeOfIdx n j) := h i k hne
  rw [edgeVec_edgeOfIdx]
  let q := xs.getD j.val 0
  have hq : q ∈ xs := by
    have hlt : j.val < xs.length := by rw [hl]; exact j.isLt
    rw [show q = xs[j.val] from List.getD_eq_getElem xs 0 hlt]
    exact List.getElem_mem hlt
  have hnonneg : 0 ≤ q := by
    have hy := hx.2.2.1 (edgeOfIdx n j)
    rw [edgeVec_edgeOfIdx] at hy
    exact Rat.cast_nonneg.mp hy
  have hclear := congrArg (fun z : ℚ => (z : ℝ)) (clearEntry_spec hnonneg hq)
  change ((if test e then clearEntry (multiplier xs) q else 0 : ℕ) : ℝ) = _
  simp only [ht]
  split
  · simpa only [Rat.cast_natCast,Rat.cast_mul] using hclear
  · simp

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem mass_poly {α : Type} {enc : α ↪ List Bool} {k : α → ℕ}
    {ys : α → List ℚ} {f : α → Prim.Pair → Bool}
    (hk : ComputableInPolyTime k enc encUnary)
    (hy : ComputableInPolyTime ys enc vectorEncoding)
    (hf : ComputableInPolyTime (fun p : α × Prim.Pair => f p.1 p.2)
      (encPair enc Price.pairEnc) encBool) :
    ComputableInPolyTime (fun p => mass (k p) (ys p) (f p)) enc encRat := by
  have hl := (ComputableInPolyTime.zip Price.pairEnc encRat).comp ((Join.labels_poly.comp hk).prod hy)
  have hd := multiplier_poly.comp hy
  have hp := fst enc (encPair Price.pairEnc encRat)
  have hv := snd enc (encPair Price.pairEnc encRat)
  have hb := hf.comp (hp.prod hv.fst')
  have hq := clearEntry_poly.comp ((hd.comp hp).prod hv.snd')
  have hi := ComputableInPolyTime.ite hb hq (const 0)
  have hm := mapWith hi id' hl
  exact rat_div' (rat_natCast.comp (binary_sum.comp hm)) (rat_natCast.comp hd)

end

end Reservations.Cells
