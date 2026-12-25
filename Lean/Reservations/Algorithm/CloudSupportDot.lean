import CloudSupportInstance
import Mathlib.Data.List.GetD

/-!
# A standalone binary input reduction

Read the nonloop costs directly from the row-major rational table.
The number of cities used to enumerate entries is capped by the
length of that table. On a valid input the cap is inactive.
-/
namespace Reservations.Paper.Spread
open Finset MetricTSP
set_option maxHeartbeats 1000000

def width (m : MatrixInput) := min m.2.length m.1

def rowTerm (m : MatrixInput) (z : (ℕ × ℕ) × ℚ) : ℚ :=
  m.2.getD (z.1.1*m.1 + z.1.2) 0 * z.2

def dot (p : Packed) : ℚ :=
  (((edgePairs (width p.1)).zip p.2).map (rowTerm p.1)).sum

def ordered (m : MatrixInput) : List ℕ := List.range (width m)

def direct (next : Packed → List ℕ) : Packed → List ℕ := dispatch dot next ordered

variable {n : ℕ}

theorem width_input (d : Prices n) : width (input d) = n := by
  unfold width input
  simp only [table_size,Nat.min_eq_right (Nat.le_mul_self _)]

theorem row_entry (d : Prices n) (u v : Fin n) :
    (table d).getD (u.val*n+v.val) 0 = d s(u,v) := by
  let row (a : Fin n) := (List.finRange n).map fun b => d s(a,b)
  have read (L : List (Fin n)) (i : ℕ) (hi : i < L.length) :
      (L.flatMap row).getD (i*n+v.val) 0 = d s(L[i],v) := by
    induction L generalizing i with
    | nil => simp at hi
    | cons a l ih =>
      have hrow : (row a).length = n := by simp [row]
      rw [List.flatMap_cons]
      cases i with
      | zero =>
        rw [Nat.zero_mul,zero_add,List.getD_append _ _ _ _ (by rw [hrow]; exact v.isLt),
          List.getD_eq_getElem _ _ (by rw [hrow]; exact v.isLt)]
        simp [row]
      | succ i =>
        rw [Nat.succ_mul,List.getD_append_right _ _ _ _ (by rw [hrow]; omega),hrow,
          show i*n+n+v.val-n = i*n+v.val by omega,ih i (by simpa using hi)]
        rfl
  have hh := read (List.finRange n) u.val (by simp)
  rw [List.getElem_finRange] at hh
  exact hh

theorem dot_scores : Scores dot := by
  intro n d _ xs hl
  have eq : ((edgePairs n).zip xs).map (rowTerm (input d)) =
      List.ofFn (fun j : Fin (edgePairs n).length =>
        rowTerm (input d) ((edgePairs n)[j.val],xs.getD j.val 0)) := by
    refine List.ext_getElem (by simp [hl]) (fun i hi hj => ?_)
    rw [List.getElem_map,List.getElem_ofFn,List.getElem_zip]
    have hlt : i < xs.length := by simpa [hl] using hj
    simp only [List.getD_eq_getElem xs 0 hlt]
  have cost : TSPGap.lpCost (realCost d) (edgeVec n xs) =
      ∑ e ∈ completeEdges (Fin n), realCost d e * edgeVec n xs e := rfl
  dsimp only [dot]
  rw [width_input,eq,List.sum_ofFn,Rat.cast_sum,cost,sum_completeEdges_eq_sum_fin_edgePairs]
  refine sum_congr rfl fun j _ => ?_
  let e := (edgePairs n)[j.val]
  have hm := mem_edgePairs_prod.mp (List.getElem_mem (l := edgePairs n) j.isLt)
  let i : Fin n := ⟨e.1,hm.1.trans hm.2⟩
  let k : Fin n := ⟨e.2,hm.2⟩
  rw [edgeVec_edgeOfIdx]
  change (((table d).getD (i.val*n+k.val) 0 * xs.getD j.val 0 : ℚ) : ℝ) =
    (d s(i,k) : ℝ) * _
  rw [row_entry,Rat.cast_mul]

theorem ordered_tour (d : Prices n) : IsTour n (ordered (input d)) := by
  rw [ordered,width_input]
  exact List.Perm.refl _

theorem input_cut (S : Finset (Fin n)) :
    TSPGap.cutEdges S = cut (completeEdges (Fin n)) S := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_cut, mem_completeEdges_mk, TSPGap.cutEdges, Finset.mem_filter]
    constructor
    · rintro ⟨_, i, hi, j, hj, he⟩
      have hj' := Finset.mem_compl.mp hj
      have hne : i ≠ j := fun h => hj' (h ▸ hi)
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨hne, Or.inl ⟨hi, hj'⟩⟩
      · exact ⟨hne.symm, Or.inr ⟨hi, hj'⟩⟩
    · rintro ⟨_, ⟨hu,hv⟩ | ⟨hv,hu⟩⟩
      · exact ⟨Finset.mem_univ _, u, hu, v, Finset.mem_compl.mpr hv, rfl⟩
      · exact ⟨Finset.mem_univ _, v, hv, u, Finset.mem_compl.mpr hu, Sym2.eq_swap⟩

theorem direct_delivers {next : Packed → List ℕ} (solver : PositiveGuarantee next)
    {a : List ℚ} {d : Prices n} (hn : 3 ≤ n) (hd : Metric d)
    (hl : a.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n a)) :
    Delivers d (edgeVec n a) (direct next (input d,a)) :=
  supplied_delivers input_cut dot_scores solver ordered (ordered_tour d) hn hd hl hx

end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.dot_scores
#print axioms Reservations.Paper.Spread.direct_delivers
