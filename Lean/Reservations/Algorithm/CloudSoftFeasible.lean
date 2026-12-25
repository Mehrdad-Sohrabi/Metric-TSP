import CloudSoftMenu
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Partial selections and full table windows -/
namespace Reservations.Paper.Polygon.Menu
open Finset
set_option maxHeartbeats 1950000
set_option maxRecDepth 8800
variable {α : Type} [DecidableEq α] {M : Menu α} {D : Finset α} {X : Finset State}

theorem Selects.free_iff (sel : M.Selects X D) (sub : ∀ x ∈ D, x ∈ M.items) :
    Free M.bad X ↔ ∀ x ∈ D, ∀ y ∈ D, ¬M.hard x y = true := by
  constructor
  · intro h x hx y hy hard
    exact h _ (bad_iff.mpr ⟨x,sub _ hx,y,sub _ hy,hard,rfl⟩)
      (pair_iff.mpr ⟨(sel _ (sub _ hx)).mpr hx,(sel _ (sub _ hy)).mpr hy⟩)
  intro h k hk yes
  obtain ⟨x,hx,y,hy,hard,rfl⟩ := bad_iff.mp hk
  obtain ⟨a,b⟩ := pair_iff.mp yes
  exact h x ((sel _ hx).mp a) y ((sel _ hy).mp b) hard

theorem Feasible.encode (v : M.Feasible D) (h : M.Proper) :
    ∃ X, Eligible M.slots M.states M.bad X ∧ M.Selects X D := by
  let X := M.states.toFinset.filter fun s =>
    (s.2 = 0 ∧ ∀ x ∈ D, s.1 ≠ M.slot x) ∨ ∃ x ∈ D, M.tag x = s
  have inside (x) (hx : x ∈ D) : M.tag x ∈ X :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr (states_iff.mpr (.inr ⟨x,v.items _ hx,rfl⟩)),
      .inr ⟨x,hx,rfl⟩⟩
  have sel : M.Selects X D := by
    intro x hx
    refine ⟨fun he => ?_,inside x⟩
    rcases (mem_filter.mp he).2 with a|⟨y,hy,eq⟩
    · exact (Nat.succ_ne_zero _ a.1).elim
    exact tag_inj (v.items _ hy) hx eq ▸ hy
  have skip (k) (hk : k ≤ M.slots+1) (off : ∀ x ∈ D, k ≠ M.slot x) : (k,0) ∈ X :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr (states_iff.mpr (.inl ⟨hk,rfl⟩)),.inl ⟨rfl,off⟩⟩
  have has (s) (hs : s ∈ X) : s ∈ M.states := List.mem_toFinset.mp (mem_filter.mp hs).1
  refine ⟨X,⟨⟨skip _ (Nat.zero_le _) (fun x hx => ne_of_lt (h.valid x (v.items _ hx)).1),
    skip _ le_rfl (fun x hx => ne_of_gt (Nat.lt_succ_of_le (h.valid x (v.items _ hx)).2)),
    has,fun s hs => ⟨Nat.zero_le _,h.domain.bound _ (has s hs)⟩,?_,?_⟩,
    (sel.free_iff v.items).mpr v.free⟩,sel⟩
  · intro u hu w hw e
    rcases (mem_filter.mp hu).2 with ⟨uz,uo⟩|⟨x,hx,rfl⟩ <;>
      rcases (mem_filter.mp hw).2 with ⟨wz,wo⟩|⟨y,hy,rfl⟩
    · exact Prod.ext e (uz.trans wz.symm)
    · exact (uo _ hy e).elim
    · exact (wo _ hx e.symm).elim
    exact congrArg M.tag (v.unique x hx y hy e)
  intro k _ hi
  by_cases choose : ∃ x ∈ D, M.slot x = k
  · obtain ⟨x,hx,eq⟩ := choose
    exact ⟨_,inside _ hx,eq⟩
  exact ⟨_,skip k hi (fun x hx he => choose ⟨_,hx,he.symm⟩),rfl⟩

theorem decoded {W : Choice} (w : Eligible M.slots M.states M.bad W.toFinset) :
    let D := (M.items.filter fun x => W.contains (M.tag x)).toFinset
    M.Feasible D ∧ M.Selects W.toFinset D := by
  let D := (M.items.filter fun x => W.contains (M.tag x)).toFinset
  have selected (x) : x ∈ D ↔ x ∈ M.items ∧ M.tag x ∈ W.toFinset := by
    simp only [D,List.mem_toFinset,List.mem_filter,List.contains_iff_mem]
  have sub (x) (hx : x ∈ D) := ((selected x).mp hx).1
  have sel : M.Selects W.toFinset D := fun x hx => by rw [selected,and_iff_right hx]
  refine ⟨⟨sub,?_,(sel.free_iff sub).mp w.2⟩,sel⟩
  intro x hx y hy e
  exact tag_inj (sub x hx) (sub y hy)
    (w.1.one _ ((selected x).mp hx).2 _ ((selected y).mp hy).2 e)

end Reservations.Paper.Polygon.Menu
#print axioms Reservations.Paper.Polygon.Menu.Feasible.encode
#print axioms Reservations.Paper.Polygon.Menu.decoded
