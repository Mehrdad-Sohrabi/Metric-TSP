import Reservations.DonorWordLogic
/-! # Reading the local score certificates on a physical chain -/
noncomputable section
namespace Reservations.DonorTickets.Score
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false

theorem estimates {I : Bool} {p q : Side} {m a b : ℕ} (h : checkAt I p q m a b = true) :
    let e := (a:ℝ)*b*m/2
    (p.stop.atWeight a:ℝ) + e ≤ q.into a b ∧
    (p.stop.atWeight a:ℝ) + q.stop.atWeight b + e ≤ limit I 2 (a+b) ∧
    (∀ u, validWeight u → (p.outer u a:ℝ) + q.stop.atWeight b + e ≤ limit I 3 (u+a+b)) ∧
    (∀ u v, validWeight u → validWeight v →
      (p.outer u a:ℝ) + q.outer v b + e ≤ limit I 4 (u+a+b+v)) := by
  simp only [checkAt,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,hl⟩,hr⟩,h₄⟩ := h
  have half {f t : ℕ} (e : 2*f+a*b*m ≤ 2*t) : (f:ℝ) + (a:ℝ)*b*m/2 ≤ t := by
    have eq : 2*(f:ℝ)+(a:ℝ)*b*m ≤ 2*t := by exact_mod_cast e
    linarith only [eq]
  refine ⟨half h₁,?_,?_,?_⟩
  · rw [← Nat.cast_add]
    exact half h₂
  · intro u hu
    rw [← Nat.cast_add]
    unfold validWeight at hu
    rcases (show u = 1 ∨ u = 2 by omega) with rfl|rfl
    · exact half hl
    · exact half hr
  · intro u v hu hv
    rw [← Nat.cast_add]
    exact half (of_decide_eq_true (both_at h₄ hu hv))

namespace Assign
variable {J : Type} {T : Table} {rel : J → J → Prop} {mass : J → J → ℝ} {cost : J → ℕ → ℝ}
  (A : Assign T rel mass cost) (sym : ∀ {i j}, rel i j → rel j i)
  {i j k l : J} {w t s u : ℕ}

include A sym
theorem checked (e : rel i j) (hw : validWeight w) (ht : validWeight t) :
    checkAt (A.col i) (A.side i j) (A.side j i)
      (Port.net (A.col i) (A.side i j).port (A.side j i).port) w t = true := by
  have b := A.entry (sym e)
  rw [← A.same e] at b
  have z := T.borders _ _ (mem (A.entry e) (A.port_mem e)) _ (mem b (A.port_mem (sym e)))
  simp only [boundary,A.compatible e,Bool.not_true,Bool.false_or] at z
  exact both_at z hw ht

theorem end_pair (e : rel i j) (f : rel j k) (ne : i ≠ k)
    (hw : validWeight w) (ht : validWeight t) :
    cost i w + cost j t + (w:ℝ)*t*mass i j/2 + A.bonus j k t ≤ A.outer j k w t := by
  have x : A.stop i j w + A.net i j w t ≤ (A.side j i).into w t :=
    (estimates (A.checked sym e hw ht)).1
  linarith only [x,A.cost_stop e hw,A.turn_bound (sym e) f ne hw ht,A.adjusted e hw ht]

theorem two (e : rel i j) (hw : validWeight w) (ht : validWeight t) :
    cost i w + cost j t + (w:ℝ)*t*mass i j/2 ≤ limit (A.col i) 2 (w+t) := by
  have x : A.stop i j w + A.stop j i t + A.net i j w t ≤ limit (A.col i) 2 (w+t) :=
    (estimates (A.checked sym e hw ht)).2.1
  linarith only [x,A.cost_stop e hw,A.cost_stop (sym e) ht,A.adjusted e hw ht]

theorem three (e : rel i j) (f : rel j k) (ne : i ≠ k)
    (hw : validWeight w) (ht : validWeight t) (hs : validWeight s) :
    cost i w + cost j t + cost k s + (w:ℝ)*t*mass i j/2 + (t:ℝ)*s*mass j k/2 ≤
      limit (A.col j) 3 (w+t+s) := by
  have x : A.outer j k w t + A.stop k j s + A.net j k t s ≤
      limit (A.col j) 3 (w+t+s) := (estimates (A.checked sym f ht hs)).2.2.1 w hw
  linarith only [x,A.end_pair sym e f ne hw ht,A.cost_stop (sym f) hs,A.adjusted f ht hs]

theorem four (e : rel i j) (f : rel j k) (g : rel k l) (ne : i ≠ k) (ne' : j ≠ l)
    (eq : mass l k = mass k l)
    (hw : validWeight w) (ht : validWeight t) (hs : validWeight s) (hu : validWeight u) :
    cost i w + cost j t + cost k s + cost l u + (w:ℝ)*t*mass i j/2 +
      (t:ℝ)*s*mass j k/2 + (s:ℝ)*u*mass k l/2 ≤ limit (A.col j) 4 (w+t+s+u) := by
  have x : A.outer j k w t + A.outer k j u s + A.net j k t s ≤
      limit (A.col j) 4 (w+t+s+u) := (estimates (A.checked sym f ht hs)).2.2.2 w u hw hu
  have r := A.end_pair sym (sym g) (sym f) (Ne.symm ne') hu hs
  rw [eq] at r
  linarith only [x,A.end_pair sym e f ne hw ht,r,A.adjusted f ht hs]
end Assign
end Reservations.DonorTickets.Score
#print axioms Reservations.DonorTickets.Score.Assign.four
