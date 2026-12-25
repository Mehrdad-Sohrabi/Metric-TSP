import Reservations.CloudSupport
import MetricTSP.Algorithm.Edges

/-!
# Spreading explicit arrays in the supplied-point encoding

The array contains one entry per nonloop edge. Its decoded vector is zero on
loops, even when the mathematical interpolation gives positive loop entries.
Only the nonloop coordinates enter the constraints, objective or tour bound.
-/

namespace Reservations.Paper.Spread
open Finset MetricTSP Manuscript Manuscript.FullSupport
set_option maxHeartbeats 900000

def common (n : ℕ) : ℚ := 2 / ((n:ℚ)-1)

def flatArray (n : ℕ) (a : List ℚ) := a.map fun _ => common n

def blend (n : ℕ) (t : ℚ) (a : List ℚ) :=
  a.map fun q => (1-t)*q + t*common n

variable {n : ℕ} {a : List ℚ} {c : Vec n}

theorem common_cast (n : ℕ) (e : Label n) : (common n:ℝ) = flat n e := by
  simp [common,flat]

theorem array_map (hl : a.length = (edgePairs n).length)
    {e : Label n} (he : ¬ e.IsDiag) (f : ℚ → ℚ) :
    ∃ q : ℚ, edgeVec n a e = q ∧ edgeVec n (a.map f) e = f q := by
  have hm : e ∈ completeEdges (Fin n) := mem_filter.mpr ⟨mem_univ _,he⟩
  obtain ⟨j,rfl⟩ := exists_edgeOfIdx_eq hm
  have hj : j.val < a.length := hl.symm ▸ j.isLt
  rw [edgeVec_edgeOfIdx,edgeVec_edgeOfIdx,List.getD_eq_getElem a 0 hj,
      List.getD_eq_getElem (a.map f) 0 (by simpa using hj),List.getElem_map]
  exact ⟨_,rfl,rfl⟩

theorem flat_array (hl : a.length = (edgePairs n).length)
    {e : Label n} (he : ¬ e.IsDiag) :
    edgeVec n (flatArray n a) e = flat n e := by
  obtain ⟨_,_,h⟩ := array_map hl he (fun _ => common n)
  exact h.trans (common_cast n e)

theorem blend_array (hl : a.length = (edgePairs n).length)
    {e : Label n} (he : ¬ e.IsDiag) (t : ℚ) :
    edgeVec n (blend n t a) e = spreadLP (edgeVec n a) (t:ℝ) e := by
  obtain ⟨q,h,h'⟩ := array_map hl he (fun x => (1-t)*x + t*common n)
  rw [blend,h',spreadLP,h,← common_cast]
  push_cast
  rfl

theorem cost_congr {x y : Vec n} (h : ∀ e, ¬ e.IsDiag → x e = y e) :
    TSPGap.lpCost c x = TSPGap.lpCost c y :=
  sum_congr rfl fun e he => congrArg (c e * ·) (h e (mem_filter.mp he).2)

theorem flat_array_cost (hl : a.length = (edgePairs n).length) :
    TSPGap.lpCost c (edgeVec n (flatArray n a)) = TSPGap.lpCost c (flat n) :=
  cost_congr fun _ he => flat_array hl he

theorem cut_congr {x y : Vec n} (h : ∀ e, ¬ e.IsDiag → x e = y e) (S : Finset (Fin n)) :
    TSPGap.cutSum x S = TSPGap.cutSum y S := by
  apply sum_congr rfl
  intro e he
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  exact h _ (fun hd => (mem_compl.mp hv) ((Sym2.mk_isDiag_iff.mp hd) ▸ hu))

theorem blend_spec (hn : 3 ≤ n) (hc : TSPGap.IsMetric c)
    (hl : a.length = (edgePairs n).length)
    (hx : edgeVec n a ∈ TSPGap.subtourLP n) (hp : 0 < TSPGap.lpCost c (edgeVec n a))
    {t : ℚ} (ht : (t:ℝ) = weight c (edgeVec n a)) :
    let y := edgeVec n (blend n t a)
    y ∈ TSPGap.subtourLP n ∧ (∀ e, ¬ e.IsDiag → 0 < y e) ∧
    0 < TSPGap.lpCost c y ∧
    TSPGap.lpCost c y ≤ (1+(radius:ℝ))*TSPGap.lpCost c (edgeVec n a) := by
  intro y
  have h (e : Label n) (he : ¬ e.IsDiag) : y e = point c (edgeVec n a) e := by
    rw [show y = edgeVec n (blend n t a) from rfl,blend_array hl he,ht]
    rfl
  obtain ⟨feas,pos⟩ := point_feasible hn hc hx hp
  have off (e : Label n) (he : ¬ e.IsDiag) : 0 < y e := by rw [h e he]; exact pos _
  refine ⟨⟨?_,?_,?_⟩,off,?_⟩
  · intro e
    by_cases hd : e.IsDiag
    · exact (edgeVec_of_isDiag n _ hd).ge
    exact (off _ hd).le
  · intro v
    rw [cut_congr h]
    exact feas.2.1 _
  · intro S hS hne
    rw [cut_congr h]
    exact feas.2.2 S hS hne
  · rw [cost_congr h]
    exact point_cost hn hc hp

theorem transfer {z L M : ℝ} (hp : 0 < L)
    (hM : M ≤ (1+(radius:ℝ))*L) (hz : z ≤ uniform * M) : z < advertised * L := by
  have h := hz.trans (mul_le_mul_of_nonneg_left hM uniform_pos.le)
  rw [←mul_assoc] at h
  exact h.trans_lt (mul_lt_mul_of_pos_right margin hp)

end Reservations.Paper.Spread

#print axioms Reservations.Paper.Spread.blend_spec
#print axioms Reservations.Paper.Spread.transfer
