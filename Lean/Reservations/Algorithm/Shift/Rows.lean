import Shift.Reduce
import Shift.Levels
import Shift.Truncate

/-! # Signed rows of the finite grid representation -/

namespace Reservations.ShiftMachine
open MetricTSP Turing Turing.MultiTapeTM

abbrev Raw := MatrixInput × List ℚ
abbrev Row := ℚ × ℚ × ℚ × ℚ
abbrev Rows := List Row
abbrev rowEnc := encPair encRat (encPair encRat (encPair encRat encRat))
abbrev rowsEnc := encList rowEnc

def endpoint (lower : Bool) (p : Raw) (t : ℚ) :=
  if lower then prev (levels p.1) t else t

def sign (lower : Bool) (q : ℚ) := if lower then -q else q

def row (lower : Bool) (p : Raw) (t : ℚ) : Row :=
  let b := endpoint lower p t
  let z := sign lower b
  let s := ((p.1,t),p.2)
  (reduce b, z * Cells.gap s, z * Cells.heavyMass s, z * truncated s)

def rows (p : Raw) : Rows :=
  (levels p.1).map (row false p) ++ (levels p.1).map (row true p)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair prev levels

theorem endpoint_poly (lower : Bool) :
    ComputableInPolyTime (fun p : Raw × ℚ => endpoint lower p.1 p.2)
      (encPair suppliedEncoding encRat) encRat := by
  have hp := (fst suppliedEncoding encRat).fst'
  have ht := snd suppliedEncoding encRat
  cases lower
  · exact ht
  · exact (prev_poly.comp ((levels_poly.comp hp).prod ht)).of_enc_eq fun p => by
      simp only [Function.comp_apply, endpoint, ite_true]

theorem sign_poly (lower : Bool) :
    ComputableInPolyTime (sign lower) encRat encRat := by
  cases lower
  · exact id'
  · exact rat_neg

attribute [local irreducible] endpoint sign

theorem row_poly (lower : Bool) :
    ComputableInPolyTime (fun p : Raw × ℚ => row lower p.1 p.2)
      (encPair suppliedEncoding encRat) rowEnc := by
  have hp := fst suppliedEncoding encRat
  have ht := snd suppliedEncoding encRat
  have hs := (hp.fst'.prod ht).prod hp.snd'
  have hb := endpoint_poly lower
  have hz := (sign_poly lower).comp hb
  have hd := rat_mul' hz (Cells.gap_poly.comp hs)
  have hm := rat_mul' hz (Cells.heavyMass_poly.comp hs)
  have hu := rat_mul' hz (truncated_poly.comp hs)
  exact (reduce_poly.comp hb).prod (hd.prod (hm.prod hu))

attribute [local irreducible] row

theorem rows_poly : ComputableInPolyTime rows suppliedEncoding rowsEnc := by
  have hl := levels_poly.comp (fst matrixEncoding vectorEncoding)
  have hu := mapWith (row_poly false) id' hl
  have hd := mapWith (row_poly true) id' hl
  exact (listAppend rowEnc).comp (hu.prod hd)

end

abbrev RRow := ℝ × ℝ × ℝ × ℝ

def embed (r : Row) : RRow :=
  ((r.1 : ℝ),(r.2.1 : ℝ),(r.2.2.1 : ℝ),(r.2.2.2 : ℝ))

variable {n : ℕ} {c : Prices n} {xs : List ℚ}

noncomputable def realRow (lower : Bool) (hc : Metric c) (x : Vec n) (t : ℝ) : RRow :=
  let b := if lower then t - Grid.width (metric_gap hc) t else t
  let z := if lower then -b else b
  (Grid.reduced b,z * RecursiveTSP.Price.defect (realCost c) x t,
    z * ∑ e ∈ TSPGap.levelSet (realCost c) t, x e,
    z * Grid.truncatedAt (realCost c) x t)

lemma endpoint_correct (lower : Bool) (hc : Metric c) (xs : List ℚ) {t : ℚ}
    (ht : t ∈ levels (input c)) :
    (endpoint lower (input c,xs) t : ℝ) =
      if lower then (t:ℝ) - Grid.width (metric_gap hc) t else (t:ℝ) := by
  cases lower
  · rfl
  · exact left_endpoint hc ht

lemma heavy_correct (hc : Metric c) (t : ℚ)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) :
    (Cells.heavyMass ((input c,t),xs) : ℝ) =
      ∑ e ∈ TSPGap.levelSet (realCost c) t, edgeVec n xs e := by
  dsimp only [Cells.heavyMass]
  rw [Cells.count_input,Cells.mass_correct hl hx _ (fun e => (t:ℝ) ≤ realCost c e)
    (Cells.heavy_iff hc t),TSPGap.levelSet,Finset.sum_filter]
  rfl

theorem row_correct (lower : Bool) (hn : 0 < n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    {t : ℚ} (ht : t ∈ levels (input c)) :
    embed (row lower (input c,xs) t) = realRow lower hc (edgeVec n xs) t := by
  have he := endpoint_correct lower hc xs ht
  have hs (b : ℚ) : (sign lower b : ℝ) = if lower then -(b:ℝ) else (b:ℝ) := by
    cases lower <;> simp [sign]
  dsimp only [embed,row,realRow]
  simp only [Rat.cast_mul,hs,reduce_correct,Cells.gap_correct hc _ hl hx,heavy_correct hc _ hl hx,
    truncated_correct hn hc _ hl hx,he]

end Reservations.ShiftMachine
