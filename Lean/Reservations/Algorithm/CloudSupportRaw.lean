import CloudSupportArrays

/-!
# Total preprocessing on binary rational arrays

Only the supplied point is changed. The binary dimension is never used to
allocate an array. Both new arrays are maps over the written point. The
objective routine is supplied separately, so its own input bounds apply
even on an inconsistent header. The continuation runs only after the
shape and objective checks pass. In particular a zero-cost feasible
point goes to the separate zero-cost algorithm.
-/
namespace Reservations.Paper.Spread
open Finset MetricTSP Manuscript Manuscript.FullSupport
set_option maxHeartbeats 800000

abbrev Packed := (ℕ × List ℚ) × List ℚ

def shape (p : Packed) : Bool :=
  let n := p.1.1
  decide (3 ≤ n) && decide (p.1.2.length = n*n) &&
    decide (p.2.length = n*(n-1)/2)

variable (score : Packed → ℚ)

def flatScore (p : Packed) : ℚ := score (p.1,flatArray p.1.1 p.2)

def ready (p : Packed) : Bool :=
  shape p && decide (0 < score p) && decide (0 ≤ flatScore score p)

def coefficient (p : Packed) : ℚ :=
  radius * score p / (score p + flatScore score p)

def prepare (p : Packed) : Packed :=
  if ready score p then (p.1,blend p.1.1 (coefficient score p) p.2) else p

def dispatch (next : Packed → List ℕ) (fallback : (ℕ × List ℚ) → List ℕ)
    (p : Packed) : List ℕ :=
  if ready score p then next (prepare score p) else fallback p.1

theorem same_matrix (p : Packed) : (prepare score p).1 = p.1 := by
  unfold prepare
  split <;> rfl

theorem same_size (p : Packed) : (prepare score p).2.length = p.2.length := by
  unfold prepare
  split <;> simp only [blend,List.length_map]

theorem guarded {p : Packed} (ok : ready score p) :
    3 ≤ p.1.1 ∧ p.1.2.length = p.1.1*p.1.1 ∧
    p.2.length = (edgePairs p.1.1).length ∧ 0 < score p ∧
    0 < score p + flatScore score p := by
  simp only [ready,shape,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hn,hm⟩,hl⟩,hp⟩,hf⟩ := ok
  exact ⟨hn,hm,(length_edgePairs _).symm ▸ hl,hp,add_pos_of_pos_of_nonneg hp hf⟩

theorem rejected (next : Packed → List ℕ) (fallback : (ℕ × List ℚ) → List ℕ)
    {p : Packed} (h : shape p = false ∨ score p ≤ 0 ∨ flatScore score p < 0) :
    prepare score p = p ∧ dispatch score next fallback p = fallback p.1 := by
  have hno : ready score p = false := by
    simp only [ready,Bool.and_eq_false_iff,decide_eq_false_iff_not,not_lt,not_le]
    tauto
  simp [dispatch,prepare,hno]

variable {n : ℕ} {a m : List ℚ} {c : Vec n}
variable (hm : m.length = n*n)
variable (correct : ∀ b : List ℚ, b.length = (edgePairs n).length →
  (score ((n,m),b) : ℝ) = TSPGap.lpCost c (edgeVec n b))

include correct in
theorem flatScore_cast (hl : a.length = (edgePairs n).length) :
    (flatScore score ((n,m),a) : ℝ) = TSPGap.lpCost c (flat n) := by
  unfold flatScore
  rw [correct _ (by simpa only [flatArray,List.length_map] using hl),flat_array_cost hl]

include correct in
theorem coefficient_cast (hl : a.length = (edgePairs n).length) :
    (coefficient score ((n,m),a) : ℝ) = weight c (edgeVec n a) := by
  rw [coefficient,Rat.cast_div,Rat.cast_mul,Rat.cast_add,correct _ hl,
      flatScore_cast score correct hl,weight]

include hm correct in
theorem ready_iff (hn : 3 ≤ n) (hc : TSPGap.IsMetric c)
    (hl : a.length = (edgePairs n).length) :
    ready score ((n,m),a) ↔ 0 < TSPGap.lpCost c (edgeVec n a) := by
  have hf : 0 ≤ flatScore score ((n,m),a) :=
    (Rat.cast_nonneg (K := ℝ)).mp (by
      rw [flatScore_cast score correct hl]
      exact lp_nn hc (flat_feasible hn))
  simp only [ready,shape,Bool.and_eq_true,decide_eq_true_eq,hn,hm,hl,
    length_edgePairs,hf,true_and,and_true]
  rw [←correct _ hl,Rat.cast_pos]

include hm correct in
theorem prepared_spec (hn : 3 ≤ n) (hc : TSPGap.IsMetric c)
    (hl : a.length = (edgePairs n).length)
    (hx : edgeVec n a ∈ TSPGap.subtourLP n) (hp : 0 < TSPGap.lpCost c (edgeVec n a)) :
    let b := (prepare score ((n,m),a)).2
    b.length = (edgePairs n).length ∧
    edgeVec n b ∈ TSPGap.subtourLP n ∧ (∀ e, ¬ e.IsDiag → 0 < edgeVec n b e) ∧
    0 < TSPGap.lpCost c (edgeVec n b) ∧
    TSPGap.lpCost c (edgeVec n b) ≤ (1+(radius:ℝ))*TSPGap.lpCost c (edgeVec n a) := by
  refine ⟨(same_size _ _).trans hl,?_⟩
  rw [prepare,ite_eq_left ((ready_iff score hm correct hn hc hl).mpr hp)]
  exact blend_spec hn hc hl hx hp (coefficient_cast score correct hl)

end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.prepared_spec
#print axioms Reservations.Paper.Spread.rejected
