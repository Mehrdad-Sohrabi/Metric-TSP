import Shift.Rows

/-! # Identifying the computed rows with the finite layer coefficients -/

namespace Reservations.ShiftMachine
open MetricTSP Finset

variable {ι : Type} [Fintype ι] {Δ : ℝ}

noncomputable def analytic (d : Grid.Data ι Δ) (i : ι) : RRow :=
  (d.a i,d.defect i,d.mass i,d.truncated i)

def Matches (rs : Rows) (d : Grid.Data ι Δ) : Prop :=
  ∀ f : RRow → ℝ, (rs.map (fun r => f (embed r))).sum = ∑ i, f (analytic d i)

lemma indicator (rs : Rows) (s : ℚ) :
    (rs.map (fun r => if (r.1:ℝ) = (s:ℝ) then (1:ℝ) else 0)).sum = 0 ↔
      s ∉ rs.map Prod.fst := by
  let f : Row → ℝ := fun r => if (r.1:ℝ) = (s:ℝ) then 1 else 0
  have hnn (l : Rows) : 0 ≤ (l.map f).sum := by
    induction l with
    | nil => simp
    | cons r rs ih =>
      rw [List.map_cons,List.sum_cons]
      exact add_nonneg (by unfold f; split <;> norm_num) ih
  change (rs.map f).sum = 0 ↔ _
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.mem_cons]
    by_cases h : r.1 = s
    · rw [show f r = 1 by simp [f,h]]
      exact iff_of_false (by linarith only [hnn rs]) (fun h' => h' (.inl h.symm))
    · rw [show f r = 0 by simp [f,h],zero_add,ih]
      simp [Ne.symm h]

theorem Matches.events {rs : Rows} {d : Grid.Data ι Δ} (h : Matches rs d) (s : ℚ) :
    s ∉ rs.map Prod.fst ↔ (s:ℝ) ∉ univ.image d.a := by
  rw [← indicator]
  have ht := h (fun r => if r.1 = (s:ℝ) then 1 else 0)
  dsimp only [analytic,embed] at ht
  refine (congrArg (fun z : ℝ => z = 0) ht).to_iff.trans ?_
  change (∑ i, if d.a i = (s:ℝ) then (1:ℝ) else 0) = 0 ↔ _
  rw [Finset.sum_boole,Nat.cast_eq_zero,card_eq_zero,filter_eq_empty_iff]
  simp

variable {n : ℕ} {c : Prices n} {xs : List ℚ}

lemma half_sum (f : RRow → ℝ) (lower : Bool) (hn : 0 < n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) :
    (((levels (input c)).map (row lower (input c,xs))).map
      (fun r => f (embed r))).sum =
      ∑ t ∈ Grid.levels (realCost c), f (realRow lower hc (edgeVec n xs) t) := by
  rw [List.map_map,sum_nodup (levels_nodup _), ← levels_eq hc, Finset.sum_image]
  · exact sum_congr rfl (fun t ht => congrArg f (row_correct lower hn hc hl hx (List.mem_toFinset.mp ht)))
  · exact (Rat.cast_injective (α := ℝ)).injOn

theorem rows_match (hn : 3 ≤ n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    {T : Prim.Links n} (ht : TSPGap.IsKruskal (-(realCost c)) T) :
    Matches (rows (input c,xs))
      (Grid.metricData hn (metric_gap hc) (Near.feasible_gap hx) hu ht) := by
  intro f
  have hn' : 0 < n := by omega
  dsimp only [rows]
  rw [List.map_append,List.sum_append,half_sum f false hn' hc hl hx,half_sum f true hn' hc hl hx,
    Fintype.sum_sum_type]
  conv_lhs =>
    arg 1
    rw [← Finset.sum_attach,Finset.attach_eq_univ]
  conv_lhs =>
    arg 2
    rw [← Finset.sum_attach,Finset.attach_eq_univ]
  rfl

end Reservations.ShiftMachine
