import Reservations.Optimal

/-!
# Fractional Hall for demands with two possible receivers

A demand may be divided arbitrarily between its two endpoints.
The criterion checks the total of the demands confined to each
subset. To prove sufficiency, minimize the sum of squared deviations
from the capacities. Every edge crossing from a positive deviation
to a nonpositive deviation is then charged entirely to the latter.
The set of positive deviations would contradict the subset test.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Routing
open Finset Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [Fintype E]

def load (a b : E → V) (w x : E → ℝ) (v : V) :=
  ∑ e, ((if a e = v then x e else 0) + if b e = v then w e - x e else 0)

def Hall (a b : E → V) (w : E → ℝ) (c : V → ℝ) :=
  ∀ S : Finset V, (∑ e, if a e ∈ S ∧ b e ∈ S then w e else 0) ≤ ∑ v ∈ S, c v

def cost (a b : E → V) (w : E → ℝ) (c : V → ℝ) (x : E → ℝ) :=
  ∑ v, (load a b w x v - c v)^2

variable (a b : E → V) (w : E → ℝ) (c : V → ℝ) {x : E → ℝ}

theorem offset (e : E) (t : ℝ) (v : V) :
    load a b w (Function.update x e (x e + t)) v =
      load a b w x v + (if a e = v then t else 0) - (if b e = v then t else 0) := by
  let old (d : E) := (if a d = v then x d else 0) + (if b d = v then w d - x d else 0)
  let z := Function.update x e (x e + t)
  let new (d : E) := (if a d = v then z d else 0) + (if b d = v then w d - z d else 0)
  have eq : ∑ d, (new d - old d) = new e - old e := by
    apply sum_eq_single_of_mem e (mem_univ e)
    intro d _ ne
    simp [new,old,z,Function.update_of_ne ne]
  rw [sum_sub_distrib] at eq
  change load a b w z v - load a b w x v = _ at eq
  simp only [new,old,z,Function.update_self] at eq
  split_ifs at eq ⊢ <;> linarith only [eq]

theorem difference (e : E) (ne : a e ≠ b e) (t : ℝ) :
    cost a b w c (Function.update x e (x e+t)) - cost a b w c x =
      2*t*(load a b w x (a e) - c (a e) - (load a b w x (b e) - c (b e)) + t) := by
  let z := Function.update x e (x e + t)
  let g (v : V) := (load a b w z v - c v)^2 - (load a b w x v - c v)^2
  have vals : ∑ v, g v = g (a e) + g (b e) := by
    rw [← add_sum_erase _ _ (mem_univ (a e))]
    congr 1
    apply sum_eq_single_of_mem (b e) (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)
    intro v hv he
    simp [g,z,offset a b w e t v,(mem_erase.mp hv).1.symm,he.symm]
  unfold cost
  rw [← sum_sub_distrib]
  change (∑ v, g v) = _
  rw [vals]
  simp only [g,z,offset a b w e t,ne,ne.symm,ite_true,ite_false]
  ring

theorem minimize (nn : 0 ≤ w) :
    ∃ x ∈ Set.Icc (0 : E → ℝ) w, IsMinOn (cost a b w c) (Set.Icc 0 w) x := by
  have ct : Continuous (cost a b w c) := by
    unfold cost load
    apply continuous_finsetSum
    intro v _
    apply Continuous.pow
    apply Continuous.sub _ continuous_const
    apply continuous_finsetSum
    intro e _
    by_cases l : a e = v <;> by_cases r : b e = v <;> simp [l,r] <;> fun_prop
  exact isCompact_Icc.exists_isMinOn ⟨0,le_rfl,nn⟩ ct.continuousOn

theorem slope (hx : x ∈ Set.Icc 0 w) (opt : IsMinOn (cost a b w c) (Set.Icc 0 w) x)
    (e : E) (ne : a e ≠ b e) (t : ℝ) (lo : 0 ≤ x e+t) (hi : x e+t ≤ w e) :
    0 ≤ 2*t*(load a b w x (a e) - c (a e) - (load a b w x (b e) - c (b e)) + t) := by
  have ok : Function.update x e (x e+t) ∈ Set.Icc 0 w := by
    constructor
    · intro d
      by_cases eq : d = e
      · subst d;simpa using lo
      rw [Function.update_of_ne eq]
      exact hx.1 d
    intro d
    by_cases eq : d = e
    · subst d;simpa using hi
    rw [Function.update_of_ne eq]
    exact hx.2 d
  rw [← difference a b w c e ne t]
  exact sub_nonneg.mpr (opt ok)

theorem crossing (hx : x ∈ Set.Icc 0 w) (opt : IsMinOn (cost a b w c) (Set.Icc 0 w) x)
    (e : E) :
    (c (a e) < load a b w x (a e) → load a b w x (b e) ≤ c (b e) → x e = 0) ∧
    (c (b e) < load a b w x (b e) → load a b w x (a e) ≤ c (a e) → x e = w e) := by
  constructor
  · intro l r
    have ne : a e ≠ b e := fun h => (show ¬c (a e) < load a b w x (a e) by
      rw [h];exact r.not_gt) l
    by_contra no
    have pos : 0 < x e := (hx.1 e).lt_of_ne (Ne.symm no)
    let t := min (x e) ((load a b w x (a e) - c (a e))/2)
    have pt : 0 < t := lt_min pos (by linarith only [l])
    have le : t ≤ x e := min_le_left _ _
    have sm : t ≤ (load a b w x (a e) - c (a e))/2 := min_le_right _ _
    have h := slope a b w c hx opt e ne (-t) (by linarith only [le]) (by linarith only [pt,hx.2 e])
    exact (mul_neg_of_neg_of_pos (show 2 * -t < 0 by linarith only [pt])
      (by linarith only [l,r,sm])).not_ge h
  intro r l
  have ne : a e ≠ b e := fun h => (show ¬c (b e) < load a b w x (b e) by
    rw [← h];exact l.not_gt) r
  by_contra no
  have pos := (hx.2 e).lt_of_ne no
  let t := min (w e-x e) ((load a b w x (b e) - c (b e))/2)
  have pt : 0 < t := lt_min (by linarith only [pos]) (by linarith only [r])
  have le : t ≤ w e-x e := min_le_left _ _
  have sm : t ≤ (load a b w x (b e) - c (b e))/2 := min_le_right _ _
  have low : 0 ≤ x e := hx.1 e
  have h := slope a b w c hx opt e ne t (by linarith only [low,pt]) (by linarith only [le])
  exact (mul_neg_of_pos_of_neg (show 0 < 2 * t by linarith only [pt])
    (by linarith only [l,r,sm])).not_ge h

theorem solve (nn : 0 ≤ w) (ok : Hall a b w c) :
    ∃ x ∈ Set.Icc (0 : E → ℝ) w, ∀ v, load a b w x v ≤ c v := by
  obtain ⟨x,hx,opt⟩ := minimize a b w c nn
  refine ⟨x,hx,?_⟩
  intro v
  by_contra! h
  let S := univ.filter (fun t => c t < load a b w x t)
  have mem (t : V) : t ∈ S ↔ c t < load a b w x t := by simp [S]
  have bad : ∑ t ∈ S, c t < ∑ t ∈ S, load a b w x t :=
    sum_lt_sum_of_nonempty ⟨v,(mem v).mpr h⟩ (fun t ht => (mem t).mp ht)
  apply bad.not_ge
  refine le_trans ?_ (ok S)
  unfold load
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq]
  by_cases l : a e ∈ S <;> by_cases r : b e ∈ S
  · simp [l,r]
  · have eq := (crossing a b w c hx opt e).1 ((mem _).mp l) (not_lt.mp (mt (mem _).mpr r))
    simp [l,r,eq]
  · have eq := (crossing a b w c hx opt e).2 ((mem _).mp r) (not_lt.mp (mt (mem _).mpr l))
    simp [l,r,eq]
  simp [l,r]
end Reservations.Selection.System.Transfer.Routing
#print axioms Reservations.Selection.System.Transfer.Routing.solve
