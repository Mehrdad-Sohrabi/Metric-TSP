import Reservations.PaperOriented

/-!
# Complementary witnesses imply automatic orientation in §13

If a partner translate occurs at the lower owner, the sum of marks
is a slot. In a complementary configuration the first XOR equality
then writes this slot as a sum of two slots. The second equality
forces it below the upper witness, and rules out the lower partner
for every representation with that top.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

theorem complementary_oriented (hh : D.Distinct) {j : J} (q : D.SinglePair j)
    (comp : D.Complementary q) (T : PaperTests J A) : D.Oriented q T := by
  obtain ⟨h,a,c,d,ah,first,xor⟩ := comp
  intro m l u v lm second _ _ slot
  exfalso
  have owner := D.inj (D.unique_top (D.repr_top u v lm second) (D.repr_top c d ah first))
  subst m
  rcases xor with eq|eq
  · have h2 : D.mark q.k + D.mark q.i = D.value h (!c) + D.value a (!d) := by
      rw [←eq,first,add_add_add_comm,← D.partner h c,← D.partner a d,
        ←add_assoc (D.value h c),double_zero,zero_add,
        ←add_assoc (D.value a d),double_zero,zero_add]
    rw [h2] at slot
    exact slot.elim (D.two_slots_neP hh h a h (!c) (!d) (!u))
      (D.two_slots_neP hh h a l (!c) (!d) (!v))
  rw [←eq] at slot
  rcases slot with top|low
  · have b : D.Below (D.ht h) (D.mark h + D.mark a) :=
      D.below_add (D.mark_lower h) (fun i hi => D.mark_lower a i (ah.le.trans hi))
    rw [top] at b
    exact one_ne_zero ((D.top h (!u)).2.symm.trans (b _ le_rfl))
  by_cases uc : u = c
  · rw [uc,first] at second
    have same := add_left_cancel second
    have al := D.inj (D.unique_top (D.top a d) (by rw [same]; exact D.top l v))
    subst l
    have hh' := sum_cancelP' low
    rw [←D.partner a v,add_assoc,double_zero,add_zero] at hh'
    exact hh.sep _ _ _ hh'
  rw [bool_neP uc] at second
  have hmark : D.mark h = D.value a d + D.value l v := by
    rw [←D.partner h c]
    calc
      D.value h c + D.value h (!c) = (D.mark q.k + D.value a d) +
          (D.mark q.k + D.value l v) := by
        rw [show D.mark q.k + D.value a d = D.value h c by
          rw [first,add_assoc,double_zero,add_zero],
          show D.mark q.k + D.value l v = D.value h (!c) by
          rw [second,add_assoc,double_zero,add_zero]]
      _ = _ := by rw [add_add_add_comm,double_zero,zero_add]
  rw [hmark,add_right_comm,←D.partner a d,←add_assoc (D.value a d),double_zero,zero_add] at low
  exact D.two_slots_neP hh a l l (!d) v (!v) low

end Reservations.Selection.System
