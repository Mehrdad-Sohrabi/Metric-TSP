import CloudSoftCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Separation of the score across a polygon split

The shared vertex and the two endpoint states are fixed. Loops are
allowed, so unary terms and pair terms use the same input format. -/
namespace Reservations.Paper.Polygon
open Finset
set_option maxHeartbeats 1250000

def earn (X : Finset State) (e : Arc) : ℚ :=
  if e.1 ∈ X ∧ e.2.1 ∈ X then e.2.2 else 0

def score (E : Scores) (X : Finset State) := (E.map (earn X)).sum

def Ordered (E : Scores) : Prop := ∀ e ∈ E, e.1.1 ≤ e.2.1.1
def Planar (E : Scores) : Prop := ∀ e ∈ E, ∀ f ∈ E,
  e.1.1 < f.1.1 → f.1.1 < e.2.1.1 → e.2.1.1 < f.2.1.1 → False

def Split (E : Scores) (i k j : ℕ) : Prop :=
  ∀ e ∈ E, i ≤ e.1.1 → e.1.1 < k → k < e.2.1.1 → e.2.1.1 ≤ j → e.1.1 = i ∧ e.2.1.1 = j

variable {A : Choice} {a b c : State} {X Y U V : Finset State} {E : Scores}

namespace Window
theorem determined (h : Window A a b X) (h' : Window A a b Y)
    {u : State} (pos : u.1 ≤ a.1 ∨ b.1 ≤ u.1) : u ∈ X ↔ u ∈ Y := by
  have eq {W : Finset State} (v : Window A a b W) : u ∈ W ↔ u = a ∨ u = b := by
    refine ⟨fun hu => ?_,by rintro (rfl|rfl); exact v.left; exact v.right⟩
    exact pos.imp (fun lo => v.one _ hu _ v.left (le_antisymm lo (v.bounds _ hu).1))
      (fun hi => v.one _ hu _ v.right (le_antisymm (v.bounds _ hu).2 hi))
  exact (eq h).trans (eq h').symm
end Window

theorem earn_split (L : Window A a c X) (R : Window A c b Y)
    (L' : Window A a c U) (R' : Window A c b V)
    (ordered : Ordered E) (cut : Split E a.1 c.1 b.1)
    {e : Arc} (he : e ∈ E) :
    earn (X ∪ Y) e - earn (U ∪ V) e = (earn X e - earn U e) + (earn Y e - earn V e) := by
  have h := ordered e he
  rcases le_or_gt e.2.1.1 c.1 with le|gt
  · have l := h.trans le
    simp only [earn,L.asLeft R le,L.asLeft R l,L'.asLeft R' le,L'.asLeft R' l,
      R.determined R' (.inl l),R.determined R' (.inl le),sub_self,add_zero]
  rcases le_or_gt c.1 e.1.1 with ge|lt
  · simp only [earn,L.asRight R ge,L.asRight R gt.le,L'.asRight R' ge,L'.asRight R' gt.le,
      L.determined L' (.inr ge),L.determined L' (.inr gt.le),sub_self,zero_add]
  have central : earn (X ∪ Y) e = earn (U ∪ V) e := by
    have forward {M N : Finset State} (m : Window A a b M) (n : Window A a b N)
        (hit : e.1 ∈ M ∧ e.2.1 ∈ M) : e.1 ∈ N ∧ e.2.1 ∈ N := by
      obtain ⟨s,t⟩ := cut _ he (m.bounds _ hit.1).1 lt gt (m.bounds _ hit.2).2
      exact ⟨(m.determined n (.inl s.le)).mp hit.1,
        (m.determined n (.inr t.ge)).mp hit.2⟩
    simp only [earn,show (e.1 ∈ X ∪ Y ∧ e.2.1 ∈ X ∪ Y) ↔
      (e.1 ∈ U ∪ V ∧ e.2.1 ∈ U ∪ V) from
      ⟨forward (L.join R) (L'.join R'),forward (L'.join R') (L.join R)⟩]
  have first {W : Finset State} (h : Window A a c W) : earn W e = 0 :=
    ite_eq_right (fun m => not_le.mpr gt (h.bounds _ m.2).2)
  have second {W : Finset State} (h : Window A c b W) : earn W e = 0 :=
    ite_eq_right (fun m => not_le.mpr lt (h.bounds _ m.1).1)
  rw [central,first L,first L',second R,second R',sub_self,sub_self,add_zero]

theorem score_split (L : Window A a c X) (R : Window A c b Y)
    (L' : Window A a c U) (R' : Window A c b V)
    (ordered : Ordered E) (cut : Split E a.1 c.1 b.1) :
    score E (X ∪ Y) - score E (U ∪ V) =
      (score E X - score E U) + (score E Y - score E V) := by
  induction E with
  | nil => simp [score]
  | cons e E ih =>
    have t := earn_split L R L' R' ordered cut (List.mem_cons_self ..)
    have s := ih (fun _ h => ordered _ (List.mem_cons.mpr (.inr h)))
      (fun _ h => cut _ (List.mem_cons.mpr (.inr h)))
    simp only [score,List.map_cons,List.sum_cons] at s ⊢
    linarith only [t,s]

end Reservations.Paper.Polygon
#print axioms Reservations.Paper.Polygon.score_split
