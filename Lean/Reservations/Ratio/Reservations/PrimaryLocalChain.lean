import Reservations.PrimaryLocalHall

/-!
# Reducing the Hall inequality to connected positive supports

The four-state requests across distinct components are zero.
Weights on the complement of the selected support are discarded.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.PathHall
open Finset Classical
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J]
  (m : Bill J) (c : Room J) (w : J → ℕ)

def Seen (m : Bill J) (i j : J) : Prop := ∃ e, 0 < m i j e

def Connected (m : Bill J) (s : Finset J) : Prop :=
  s.Nonempty ∧ ∀ t : Finset J, t ⊂ s → t.Nonempty →
    ∃ i ∈ t, ∃ j ∈ s, j ∉ t ∧ Seen m i j

def line (i j : J) := (w i : ℝ) * (w j : ℝ) * (∑ e, m i j e) / 4
def room (j : J) := available (c j false) (c j true) (w j)
def paid (s : Finset J) := (∑ i ∈ s, ∑ j ∈ s, line m w i j) ≤ ∑ i ∈ s, room c w i

theorem join_paid {s t : Finset J} (hs : paid m c w s) (ht : paid m c w t)
    (dis : Disjoint s t) (off : ∀ i ∈ s, ∀ j ∈ t, line m w i j = 0 ∧ line m w j i = 0) :
    paid m c w (s ∪ t) := by
  unfold paid at *
  simp only [sum_union dis,sum_add_distrib]
  have a : (∑ i ∈ s, ∑ j ∈ t, line m w i j) = 0 :=
    sum_eq_zero (fun i hi => sum_eq_zero (fun j hj => (off i hi j hj).1))
  have b : (∑ j ∈ t, ∑ i ∈ s, line m w j i) = 0 :=
    sum_eq_zero (fun j hj => sum_eq_zero (fun i hi => (off i hi j hj).2))
  rw [a,b,zero_add,add_zero]
  exact add_le_add hs ht

theorem components (nn : ∀ i j e, 0 ≤ m i j e) (symm : ∀ i j e, m i j e = m j i e)
    (test : ∀ s, Connected m s → (∀ j ∈ s, 0 < w j) → paid m c w s)
    (s : Finset J) (pos : ∀ j ∈ s, 0 < w j) : paid m c w s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty : s = ∅
    · simp [empty,paid]
    have ne := nonempty_iff_ne_empty.mpr empty
    by_cases chain : Connected m s
    · exact test _ chain pos
    obtain ⟨t,sub,nt,off⟩ := by
      have h := mt (And.intro ne) chain
      push Not at h
      exact h
    obtain ⟨u,hu⟩ := nt
    have smaller : s \ t ⊂ s := ⟨sdiff_subset,
      fun h => (mem_sdiff.mp (h (sub.1 hu))).2 hu⟩
    have ht := ih t sub (fun j hj => pos j (sub.1 hj))
    have hr := ih _ smaller (fun j hj => pos j (smaller.1 hj))
    rw [← union_sdiff_of_subset sub.1]
    refine join_paid m c w ht hr disjoint_sdiff_self_right ?_
    intro i hi j hj
    obtain ⟨hj,nj⟩ := mem_sdiff.mp hj
    have zero (e) : m i j e = 0 := le_antisymm
      (not_lt.mp (fun h => off i hi j hj nj ⟨e,h⟩)) (nn i j e)
    have rev (e) : m j i e = 0 := (symm j i e).trans (zero e)
    simp [line,zero,rev]

theorem of_connected (nn : ∀ i j e, 0 ≤ m i j e) (symm : ∀ i j e, m i j e = m j i e)
    (test : ∀ w : J → ℕ, (∀ i, w i ≤ 2) → ∀ s, Connected m s →
      (∀ j ∈ s, 0 < w j) → paid m c w s) : Fits m c := by
  intro w hw
  let s := univ.filter (fun j => 0 < w j)
  have pos : ∀ j ∈ s, 0 < w j := fun j hj => (mem_filter.mp hj).2
  have outside (i : J) (hi : i ∉ s) : w i = 0 := by simpa [s] using hi
  have all := components m c w nn symm (test w hw) s pos
  change (∑ i, ∑ j, line m w i j) ≤ ∑ i, room c w i
  have lhs : (∑ i ∈ s, ∑ j ∈ s, line m w i j) = (∑ i, ∑ j, line m w i j) := by
    refine Eq.trans ?_ (sum_subset (subset_univ s) ?_)
    · exact sum_congr rfl (fun _ _ => sum_subset (subset_univ s)
        (fun j _ hj => by simp [line,outside j hj]))
    intro i _ hi
    simp [line,outside i hi]
  rw [←lhs,←sum_subset (subset_univ s) (f:=room c w) (by
    intro i _ hi
    simp [room,available,outside i hi])]
  exact all

#print axioms of_connected
end Reservations.Selection.System.Transfer.PathHall
