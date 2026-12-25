import CloudSoftHard
import CloudSoftList
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Compiling local menus to the interval optimizer

Each item gets a positive serial number. State zero in each slot
is the option to take no item at that site. Unary costs use diagonal
arcs and charges can be directed, even when both endpoints occur
in the opposite order in the table. -/
namespace Reservations.Paper.Polygon
open Finset Ribbon
set_option maxHeartbeats 1950000
set_option maxRecDepth 8800

structure Menu (α : Type) where
  items : List α
  slots : ℕ
  slot : α → ℕ
  interact : α → α → Bool
  hard : α → α → Bool
  gain : α → α → ℚ

namespace Menu
variable {α : Type} [DecidableEq α] (M : Menu α)

def tag (x : α) : State := (M.slot x,ordinal M.items x+1)
def states : Choice :=
  ((List.range (M.slots+2)).map fun k => (k,0)) ++ M.items.map M.tag
def orderedPair (x y : α) : Key :=
  if decide (M.slot x ≤ M.slot y) then (M.tag x,M.tag y) else (M.tag y,M.tag x)
def terms : Scores :=
  M.items.flatMap fun x => (M.items.filter (M.interact x)).map fun y =>
    let e := M.orderedPair x y
    (e.1,e.2,M.gain x y)
def bad : List Key :=
  M.items.flatMap fun x => (M.items.filter (M.hard x)).map (M.orderedPair x)
def data : Instance := (M.slots,M.states,M.terms,M.bad)
def winners := M.items.filter fun x => (optimize M.data).contains (M.tag x)

structure Proper : Prop where
  nodup : M.items.Nodup
  valid : ∀ x ∈ M.items, 0 < M.slot x ∧ M.slot x ≤ M.slots
  localHard : ∀ x ∈ M.items, ∀ y ∈ M.items, M.hard x y = true → M.interact x y = true
  planar : ∀ x ∈ M.items, ∀ y ∈ M.items, ∀ z ∈ M.items, ∀ w ∈ M.items,
    M.slot x < M.slot y → M.slot y < M.slot z → M.slot z < M.slot w →
    (M.interact x z = true ∨ M.interact z x = true) →
    (M.interact y w = true ∨ M.interact w y = true) → False

structure Feasible (D : Finset α) : Prop where
  items : ∀ x ∈ D, x ∈ M.items
  unique : ∀ x ∈ D, ∀ y ∈ D, M.slot x = M.slot y → x = y
  free : ∀ x ∈ D, ∀ y ∈ D, ¬M.hard x y = true

def worth (D : Finset α) :=
  ∑ x ∈ D, ∑ y ∈ D, if M.interact x y then M.gain x y else 0

def Selects (X : Finset State) (D : Finset α) :=
  ∀ x ∈ M.items, M.tag x ∈ X ↔ x ∈ D

variable {M} {X : Finset State} {D : Finset α} {x y : α} {e : Arc}

theorem tag_inj (hx : x ∈ M.items) (hy : y ∈ M.items) (eq : M.tag x = M.tag y) : x = y :=
  ordinal_inj hx hy (Nat.succ.inj (congrArg Prod.snd eq))

theorem states_iff {s : State} :
    s ∈ M.states ↔ (s.1 ≤ M.slots+1 ∧ s.2 = 0) ∨ ∃ x ∈ M.items, M.tag x = s := by
  obtain ⟨i,k⟩ := s
  simp only [states,List.mem_append,List.mem_map,List.mem_range,Prod.mk.injEq]
  refine or_congr_left ?_
  constructor
  · rintro ⟨j,h,rfl,rfl⟩
    exact ⟨by omega,rfl⟩
  rintro ⟨h,rfl⟩
  exact ⟨_,by omega,rfl,rfl⟩

theorem Proper.domain (h : M.Proper) : Domain M.slots M.states := by
  refine ⟨states_iff.mpr (.inl ⟨Nat.zero_le _,rfl⟩),states_iff.mpr (.inl ⟨le_rfl,rfl⟩),
    fun k _ lt => ⟨(k,0),states_iff.mpr (.inl ⟨lt.le,rfl⟩),rfl⟩,?_⟩
  intro s hs
  rcases states_iff.mp hs with a|⟨x,hx,rfl⟩
  · exact a.1
  exact (h.valid x hx).2.trans (Nat.le_succ _)

theorem pair_iff : (M.orderedPair x y).1 ∈ X ∧ (M.orderedPair x y).2 ∈ X ↔
    M.tag x ∈ X ∧ M.tag y ∈ X := by
  unfold orderedPair
  split
  · rfl
  exact and_comm

theorem bad_iff {k : Key} :
    k ∈ M.bad ↔ ∃ x ∈ M.items, ∃ y ∈ M.items, M.hard x y = true ∧ M.orderedPair x y = k := by
  simp only [bad,List.mem_flatMap,List.mem_map,List.mem_filter,and_assoc]

theorem Proper.arc (h : M.Proper) (he : e ∈ adjusted M.terms M.bad) :
    ∃ x ∈ M.items, ∃ y ∈ M.items, (M.interact x y = true ∨ M.interact y x = true) ∧
      e.1.1 = M.slot x ∧ e.2.1.1 = M.slot y ∧ M.slot x ≤ M.slot y := by
  have pair : ∃ x ∈ M.items, ∃ y ∈ M.items, M.interact x y = true ∧
      M.orderedPair x y = (e.1,e.2.1) := by
    rcases List.mem_append.mp he with left|right
    · obtain ⟨x,hx,r⟩ := List.mem_flatMap.mp left
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp r
      exact ⟨x,hx,y,(List.mem_filter.mp hy).1,(List.mem_filter.mp hy).2,rfl⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp right
    obtain ⟨x,hx,y,hy,hard,eq⟩ := bad_iff.mp hk
    exact ⟨x,hx,y,hy,h.localHard _ hx _ hy hard,eq⟩
  obtain ⟨x,hx,y,hy,act,eq⟩ := pair
  simp only [orderedPair,decide_eq_true_eq] at eq
  split at eq
  · rename_i lt
    exact ⟨x,hx,y,hy,.inl act,congrArg Prod.fst (Prod.mk.inj eq).1.symm,
      congrArg Prod.fst (Prod.mk.inj eq).2.symm,lt⟩
  rename_i gt
  exact ⟨y,hy,x,hx,.inr act,congrArg Prod.fst (Prod.mk.inj eq).1.symm,
    congrArg Prod.fst (Prod.mk.inj eq).2.symm,(not_le.mp gt).le⟩

theorem Proper.ordered (h : M.Proper) : Ordered (adjusted M.terms M.bad) := by
  intro e he
  obtain ⟨x,_,y,_,_,u,v,l⟩ := h.arc he
  rw [u,v]
  exact l

theorem Proper.non_crossing (h : M.Proper) : Planar (adjusted M.terms M.bad) := by
  intro e he f hf
  obtain ⟨x,hx,z,hz,a,r,s,_⟩ := h.arc he
  obtain ⟨y,hy,w,hw,b,t,u,_⟩ := h.arc hf
  rw [r,s,t,u]
  exact fun xy yz zw => h.planar _ hx _ hy _ hz _ hw xy yz zw a b

end Menu
end Reservations.Paper.Polygon
#print axioms Reservations.Paper.Polygon.Menu.Proper.non_crossing
