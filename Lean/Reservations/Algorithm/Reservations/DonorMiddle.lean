import Reservations.DonorLocal

/-! # The middle-edge comparison for every chain on at most four owners -/
noncomputable section
namespace Reservations.DonorTickets.Reading
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {J : Type} {T : Charts} {rel : J → J → Prop} {mass : J → J → ℝ}
    {room : J → ℕ → ℝ} (A : Reading T rel mass room)
    (sym : ∀ {i j}, rel i j → rel j i)
    {i j k l : J} {w t : ℕ}

def bonus (i j : J) := Port.credit (A.col i) (A.port i j).port (A.port j i).port
def charge (get : Ticket → Pair) (i j : J) (w : ℕ) :=
  ((get (A.port i j).port.ticket).atWeight w:ℝ) + w * (A.bonus i j:ℝ)

theorem zero_credit (h : (A.port i j).port.role ≠ .P) : A.bonus i j = 0 := by
  unfold bonus Port.credit
  cases hh : (A.port i j).port.role <;> first | exact (h hh).elim | rfl

theorem credit_once (e : rel i j) (f : rel i k) (ne : j ≠ k) (hw : 1 ≤ w ∧ w ≤ 2) :
    2112 * (w:ℝ) + w * (A.bonus i j:ℝ) + w * (A.bonus i k:ℝ) ≤
      room i w + (A.row i).cost.atWeight w := by
  rcases Charts.no_repeat (A.entry e) (A.port_mem e) (A.port_mem f) (A.turn e f ne)
    with a|b
  · rw [A.zero_credit a,Nat.cast_zero,mul_zero,add_zero]
    exact A.capacity f _ hw
  · rw [A.zero_credit b,Nat.cast_zero,mul_zero,add_zero]
    exact A.capacity e _ hw

theorem end_use (e : rel i j) (hw : 1 ≤ w ∧ w ≤ 2) :
    A.charge Ticket.leaf i j w ≤ room i w ∧ A.charge Ticket.core i j w ≤ room i w := by
  have h := List.all_eq_true.mp (Charts.row_valid (A.entry e)) _ (A.port_mem e)
  simp only [Bool.and_eq_true] at h
  have cap := A.capacity e w hw
  unfold charge bonus
  constructor
  · have a := fits_bound h.1.1 hw
    have z : (⟨0,0⟩ : Pair).atWeight w = 0 := by simp [Pair.atWeight]
    rw [z,Nat.cast_zero] at a
    linarith only [a,cap]
  · have a := fits_bound h.1.2 hw
    have z : (⟨0,0⟩ : Pair).atWeight w = 0 := by simp [Pair.atWeight]
    rw [z,Nat.cast_zero] at a
    linarith only [a,cap]

theorem turn_use (e : rel i j) (f : rel i k) (ne : j ≠ k) (hw : 1 ≤ w ∧ w ≤ 2) :
    A.charge Ticket.need i j w + A.charge Ticket.core i k w ≤ room i w := by
  have h := List.all_eq_true.mp (Charts.row_valid (A.entry e)) _ (A.port_mem e)
  simp only [Bool.and_eq_true] at h
  have u := List.all_eq_true.mp h.2 _ (A.port_mem f)
  simp only [Bool.or_eq_true,beq_iff_eq] at u
  have a := fits_bound (u.resolve_left (A.turn e f ne)) hw
  unfold charge
  linarith only [a,A.credit_once e f ne hw]

section
include sym A
theorem local_edge (e : rel i j) :
    edgeOK (A.col i) (A.port i j).port (A.port j i).port = true := by
  have b := A.entry (sym e)
  rw [← A.same e] at b
  exact (T.checked _).edges _
    (valid_expansion _ _ _ (A.entry e) _ (A.port_mem e)) _
    (valid_expansion _ _ _ b _ (A.port_mem (sym e)))

theorem use_edge (e : rel i j) (hw : 1 ≤ w ∧ w ≤ 2) (ht : 1 ≤ t ∧ t ≤ 2) :
    let a := (w:ℝ)*t*mass i j/2
    a ≤ A.charge Ticket.leaf i j w + A.charge Ticket.need j i t ∧
    a ≤ A.charge Ticket.need i j w + A.charge Ticket.leaf j i t ∧
    a ≤ A.charge Ticket.core i j w + A.charge Ticket.core j i t := by
  have h := A.local_edge sym e
  simp only [edgeOK,A.compatible e,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  unfold charge bonus
  rw [← A.same e]
  exact ⟨edge_bound hw ht (A.count e) h.1.1,edge_bound hw ht (A.count e) h.1.2,
    edge_bound hw ht (A.count e) h.2⟩

theorem two (e : rel i j) (hw : 1 ≤ w ∧ w ≤ 2) (ht : 1 ≤ t ∧ t ≤ 2) :
    (w:ℝ)*t*mass i j/2 ≤ room i w + room j t :=
  (A.use_edge sym e hw ht).2.2.trans (add_le_add (A.end_use e hw).2 (A.end_use (sym e) ht).2)

theorem three {s : ℕ} (e : rel i j) (f : rel j k) (ne : i ≠ k)
    (hw : 1 ≤ w ∧ w ≤ 2) (ht : 1 ≤ t ∧ t ≤ 2) (hs : 1 ≤ s ∧ s ≤ 2) :
    (w:ℝ)*t*mass i j/2 + (t:ℝ)*s*mass j k/2 ≤ room i w + room j t + room k s := by
  linarith only [(A.use_edge sym e hw ht).1,(A.use_edge sym f ht hs).2.2,
    (A.end_use e hw).1,A.turn_use (sym e) f ne ht,(A.end_use (sym f) hs).2]

theorem four {s u : ℕ} (e : rel i j) (f : rel j k) (g : rel k l)
    (ne : i ≠ k) (ne' : j ≠ l) (hw : 1 ≤ w ∧ w ≤ 2)
    (ht : 1 ≤ t ∧ t ≤ 2) (hs : 1 ≤ s ∧ s ≤ 2) (hu : 1 ≤ u ∧ u ≤ 2) :
    (w:ℝ)*t*mass i j/2 + (t:ℝ)*s*mass j k/2 + (s:ℝ)*u*mass k l/2 ≤
    room i w + room j t + room k s + room l u := by
  linarith only [(A.use_edge sym e hw ht).1,(A.use_edge sym f ht hs).2.2,
    (A.use_edge sym g hs hu).2.1,(A.end_use e hw).1,A.turn_use (sym e) f ne ht,
    A.turn_use g (sym f) (Ne.symm ne') hs,(A.end_use (sym g) hu).1]
end
end Reservations.DonorTickets.Reading

#print axioms Reservations.DonorTickets.Reading.four
