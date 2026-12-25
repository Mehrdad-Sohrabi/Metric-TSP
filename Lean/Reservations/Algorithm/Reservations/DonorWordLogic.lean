import Reservations.DonorVerified
import Reservations.DonorScore
/-!
# From the one-step score checks to the bounds for words of two, three and four owners

All incidences of a word use one column. The state of the first
or last vertex on a word is recorded in the corresponding side.
-/
noncomputable section
namespace Reservations.DonorTickets.Score
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

structure Table where
  sides : Bool → List Side
  same : ∀ b, (sides b).map Side.port = checkedColumns.ports b
  borders : ∀ b, Borders b (sides b) (sides b)
  inside : ∀ b, Interior (sides b) (checkedColumns.records b)

def Table.rows (T : Table) (I : Bool) := catalog (T.sides I) (checkedColumns.records I)

def validWeight (w : ℕ) := 1 ≤ w ∧ w ≤ 2

theorem both_at {f : ℕ → ℕ → Bool} {a b : ℕ} (h : both f = true)
    (ha : validWeight a) (hb : validWeight b) : f a b = true := by
  unfold validWeight at *
  simp only [both,Bool.and_eq_true] at h
  rcases (show a = 1 ∨ a = 2 by omega) with rfl|rfl <;>
    rcases (show b = 1 ∨ b = 2 by omega) with rfl|rfl <;> tauto

theorem Table.profile {T : Table} {I : Bool} {r : Record} {v : Pick}
    (hr : r ∈ T.rows I) (hv : v ∈ r.ports) : v.side.port.profile.valid = true := by
  have x : v.side.port ∈ checkedColumns.ports I := by
    rw [← T.same]
    exact List.mem_map.mpr ⟨v.side,mem hr hv,rfl⟩
  exact List.all_eq_true.mp (checkedColumns.checked I).profiles _ x

variable {J : Type}
structure Assign (T : Table) (rel : J → J → Prop) (mass : J → J → ℝ) (cost : J → ℕ → ℝ) where
  col : J → Bool
  row : J → Record
  port : J → J → Pick
  entry : ∀ {i j}, rel i j → row i ∈ T.rows (col i)
  port_mem : ∀ {i j}, rel i j → port i j ∈ (row i).ports
  same : ∀ {i j}, rel i j → col i = col j
  turn : ∀ {i j k}, rel i j → rel i k → j ≠ k → (port i j).group ≠ (port i k).group
  compatible : ∀ {i j}, rel i j → (port i j).side.port.compatible (port j i).side.port = true
  count : ∀ {i j}, rel i j → mass i j ≤ ((port i j).side.port.weight (port j i).side.port:ℝ)
  vertex : ∀ {i j}, rel i j → ∀ w : ℕ, validWeight w →
    cost i w + w * (Port.credit (col i) (port i j).side.port (port j i).side.port:ℝ) ≤
      ((row i).cost.atWeight w:ℝ)

namespace Assign
variable {T : Table} {rel : J → J → Prop} {mass : J → J → ℝ} {cost : J → ℕ → ℝ}
  (A : Assign T rel mass cost) (sym : ∀ {i j}, rel i j → rel j i)
  {i j k l : J} {w t s u : ℕ}

def side (i j : J) := (A.port i j).side
def bonus (i j : J) (a : ℕ) :=
  (a:ℝ) * Port.credit (A.col i) (A.side i j).port (A.side j i).port
def net (i j : J) (a b : ℕ) :=
  (a:ℝ)*b*Port.net (A.col i) (A.side i j).port (A.side j i).port / 2
def stop (i j : J) (a : ℕ) : ℝ := (A.side i j).stop.atWeight a
def outer (i j : J) (a b : ℕ) : ℝ := (A.side i j).outer a b

theorem no_bonus (h : (A.port i j).side.port.role ≠ Role.P) :
    A.bonus i j w = 0 := by
  unfold bonus side Port.credit
  cases hd : (A.port i j).side.port.role
  · exact (h hd).elim
  all_goals change (w:ℝ) * ((0 : ℕ) : ℝ) = 0; simp

theorem cost_stop (e : rel i j) (hw : validWeight w) :
    cost i w + A.bonus i j w ≤ A.stop i j w := by
  have v := List.all_eq_true.mp (T.inside (A.col i)) _ (A.entry e)
  have h := List.all_eq_true.mp v _ (A.port_mem e)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  apply (A.vertex e w hw).trans
  unfold stop side Pair.atWeight
  split <;> norm_cast
  · exact h.1.1
  exact h.1.2

theorem turn_bound (e : rel i j) (f : rel i k) (ne : j ≠ k)
    (hw : validWeight w) (ht : validWeight t) :
    ((A.side i j).into w t:ℝ) + (cost i t + A.bonus i j t + A.bonus i k t) ≤
      A.outer i k w t := by
  have v := List.all_eq_true.mp (T.inside (A.col i)) _ (A.entry e)
  have h := List.all_eq_true.mp v _ (A.port_mem e)
  simp only [Bool.and_eq_true] at h
  have a := List.all_eq_true.mp h.2 _ (A.port_mem f)
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at a
  obtain ⟨off,fit⟩ := a.resolve_left (A.turn e f ne)
  have d : (A.port i j).side.port.role ≠ Role.P ∨ (A.port i k).side.port.role ≠ Role.P := by
    by_contra! bad
    simp [bad.1,bad.2] at off
    contradiction
  have price : cost i t + A.bonus i j t + A.bonus i k t ≤
      ((A.row i).cost.atWeight t:ℝ) := by
    rcases d with d|d
    · rw [A.no_bonus d,add_zero]
      exact A.vertex f _ ht
    · rw [A.no_bonus d,add_zero]
      exact A.vertex e _ ht
  have hq := of_decide_eq_true (both_at fit hw ht)
  apply (add_le_add_right price _).trans
  unfold outer side
  exact_mod_cast hq

theorem adjusted (e : rel i j) (hw : validWeight w) (ht : validWeight t) :
    (w:ℝ)*t*mass i j/2 ≤ A.net i j w t + A.bonus i j w + A.bonus j i t := by
  let P := (A.side i j).port
  let Q := (A.side j i).port
  have z : P.weight Q ≤ Port.net (A.col i) P Q + Port.credit (A.col i) P Q +
      Port.credit (A.col i) Q P := by unfold Port.net; omega
  have hm : mass i j ≤ (Port.net (A.col i) P Q:ℝ) + Port.credit (A.col i) P Q +
      Port.credit (A.col i) Q P := (A.count e).trans (by exact_mod_cast z)
  have h₁ : (w:ℝ)*t ≤ 2*w := by nlinarith [show (t:ℝ) ≤ 2 by exact_mod_cast ht.2]
  have h₂ : (w:ℝ)*t ≤ 2*t := by nlinarith [show (w:ℝ) ≤ 2 by exact_mod_cast hw.2]
  unfold net bonus
  rw [← A.same e]
  linarith only [mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ w*(t:ℝ) by positivity),
    mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) (Port.credit (A.col i) P Q)),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) (Port.credit (A.col i) Q P))]
end Assign
end Reservations.DonorTickets.Score
