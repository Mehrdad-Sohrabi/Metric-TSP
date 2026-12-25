import Shift.Rationals

/-! # The truncated excess at a given price, summed over distinct cells -/

namespace Reservations.ShiftMachine
open MetricTSP Turing Turing.MultiTapeTM Finset Column

theorem sum_nodup {α : Type} [DecidableEq α] {l : List α} (hd : l.Nodup)
    (g : α → ℝ) : (l.map g).sum = ∑ i ∈ l.toFinset, g i := by
  rw [Finset.sum_eq_multiset_sum,List.toFinset_val,List.dedup_eq_self.mpr hd,Multiset.map_coe]
  rfl

theorem cast_sum (l : List ℚ) : ((l.sum : ℚ) : ℝ) = (l.map (fun q : ℚ => (q:ℝ))).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

def chargeCell (p : MatrixInput × List ℚ) (us : List ℕ) : ℚ :=
  if us.length = p.1.1 then 0 else
    min (Cells.measure (p,((0,0),us,[])) - 2) hp

def truncated (p : Cells.Sample) :=
  ((Cells.partition p.1).map (chargeCell (p.1.1,p.2))).sum

variable {n : ℕ} {c : Prices n} {xs : List ℚ}

lemma full_iff {us : List ℕ} (h : us.Sublist (List.range n)) :
    us.length = n ↔ Join.terminals n us = Finset.univ := by
  constructor
  · intro hlen
    have hu := h.eq_of_length (by simpa using hlen)
    rw [hu]
    exact Finset.eq_univ_of_forall (fun v =>
      mem_filter.mpr ⟨mem_univ _,List.mem_range.mpr v.isLt⟩)
  intro hfull
  have hsub : (List.range n).toFinset ⊆ us.toFinset := by
    intro i hi
    let v : Fin n := ⟨i,List.mem_range.mp (List.mem_toFinset.mp hi)⟩
    have hm : v ∈ Join.terminals n us := by rw [hfull]; exact mem_univ _
    exact List.mem_toFinset.mpr (mem_filter.mp hm).2
  have hl := card_le_card hsub
  rw [List.toFinset_card_of_nodup (List.nodup_range),List.toFinset_card_of_nodup
    (List.nodup_range.sublist h),List.length_range] at hl
  exact le_antisymm (by simpa using h.length_le) hl

lemma shore_mass (hn : 0 < n) (c : Prices n) (us : List ℕ)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) :
    (Cells.measure ((input c,xs),((0,0),us,[])) : ℝ) =
      TSPGap.cutSum (edgeVec n xs) (Join.terminals n us) := by
  let a : Price.TestsAt n 1 :=
    ⟨fun _ => ⟨0,hn⟩,fun _ => ⟨0,hn⟩,fun _ => us,fun _ => []⟩
  have h := Cells.measure_correct c hl hx a 0
  have he : a.S 0 = ∅ := by ext; simp [Price.TestsAt.S,a]
  rw [he,sdiff_empty] at h
  exact h

lemma charge_correct (hn : 0 < n) (hc : Metric c) (t : ℚ)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) (r : Fin n) :
    let C := (TSPGap.edgeGraph (RecursiveTSP.Price.low (realCost c) t)).connectedComponentMk r
    (chargeCell (input c,xs) (Cells.search (input c,t) r.val) : ℝ) =
      if TSPGap.compVerts C = univ then 0 else
        min (TSPGap.cutSum (edgeVec n xs) (TSPGap.compVerts C) - 2) (hp : ℝ) := by
  intro C
  let us := Cells.search (input c,t) r.val
  have hcell := Cells.search_describes hc t r
  have he : Join.terminals n us = TSPGap.compVerts C := by
    ext v
    rw [Join.terminals,mem_filter,and_iff_right (mem_univ _)]
    exact hcell.2 v
  have hfull : us.length = n ↔ TSPGap.compVerts C = univ := by
    rw [full_iff hcell.1,he]
  have h := shore_mass hn c us hl hx
  rw [he] at h
  change ((if us.length = n then 0 else min _ hp : ℚ) : ℝ) = _
  by_cases hu : us.length = n
  · rw [ite_eq_left hu,ite_eq_left (hfull.mp hu),Rat.cast_zero]
  rw [ite_eq_right hu,ite_eq_right (hfull.not.mp hu),Rat.cast_min,Rat.cast_sub,h]
  norm_num

theorem truncated_correct (hn : 0 < n) (hc : Metric c) (t : ℚ)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) :
    (truncated ((input c,t),xs) : ℝ) = Grid.truncatedAt (realCost c) (edgeVec n xs) t := by
  classical
  let G := TSPGap.edgeGraph (RecursiveTSP.Price.low (realCost c) t)
  let S := (Cells.reps c t).toFinset
  have hinj : Set.InjOn G.connectedComponentMk S := by
    intro i hi j hj hij
    exact (Cells.unique_root hc t (G.connectedComponentMk j)).unique
      ⟨List.mem_toFinset.mp hi,hij⟩ ⟨List.mem_toFinset.mp hj,rfl⟩
  have hfull : S.image G.connectedComponentMk = univ := by
    apply eq_univ_of_forall
    intro C
    obtain ⟨i,⟨hi,hC⟩,_⟩ := Cells.unique_root hc t C
    exact mem_image.mpr ⟨i,List.mem_toFinset.mpr hi,hC⟩
  have hd : (Cells.reps c t).Nodup := (List.nodup_finRange _).filter _
  dsimp only [truncated,Cells.partition]
  rw [Cells.roots_eq,cast_sum,List.map_map,List.map_map,List.map_map,sum_nodup hd,Grid.truncatedAt,
    ← hfull,sum_image hinj]
  exact sum_congr rfl (fun i _ => charge_correct hn hc t hl hx i)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem charge_poly :
    ComputableInPolyTime (fun p : (MatrixInput × List ℚ) × List ℕ => chargeCell p.1 p.2)
      (encPair suppliedEncoding natEncoding) encRat := by
  have hp := fst suppliedEncoding natEncoding
  have hus := snd suppliedEncoding natEncoding
  have hl := unary_to_binary.comp ((length_list encNat).comp hus)
  have he := decide_eq' hl hp.fst'.fst'
  have hms := Cells.measure_poly.comp
    (hp.prod ((const (0,0)).prod (hus.prod (const []))))
  have hd := rat_sub' hms (const 2)
  have hmin := ite_decide (rat_le' hd (const Column.hp)) hd (const Column.hp)
  exact (ite_decide he (const 0) hmin).of_enc_eq fun p => by
    simp only [Function.comp_apply,chargeCell,min_def]

theorem truncated_poly : ComputableInPolyTime truncated Cells.sampleEnc encRat := by
  have hp := fst Cells.queryEnc vectorEncoding
  have hy := snd Cells.queryEnc vectorEncoding
  exact sum_poly.comp (mapWith charge_poly (hp.fst'.prod hy) (Cells.partition_poly.comp hp))

end
end Reservations.ShiftMachine
