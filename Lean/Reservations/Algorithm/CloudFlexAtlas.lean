import CloudFlexSelect
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Deriving all child lists from the common family

Only the underlying list of cells is needed. Taking every proper
subcell and discarding those that have an intervening cell computes
the maximal proper members, in their original order.
-/
namespace Reservations.Paper.Flex
open Finset Laminar SmallCut
set_option maxHeartbeats 450000

def properly (n : ℕ) (V U : Cell) : Bool :=
  contained n V U && !(contained n U V)

def immediate (n : ℕ) (X : Cells) (U V : Cell) : Bool :=
  properly n V U && (X.filter fun W => properly n V W && properly n W U).isEmpty

def atlas (n : ℕ) (X : Cells) : Atlas :=
  X.map fun U => (U, X.filter (immediate n X U))

def ListsFamily {n : ℕ} (L : Laminar.Family n) (X : Cells) : Prop :=
  ∀ A, A ∈ L.sets ↔ ∃ U ∈ X, members n U = A

theorem properly_iff (n : ℕ) (V U : Cell) :
    properly n V U ↔ members n V ⊂ members n U := by
  simp only [properly,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,contained_iff]
  rfl

variable {n : ℕ} {L : Laminar.Family n} {X : Cells} {q i : L.Node} {U V : Cell}

theorem immediate_iff (hx : ListsFamily L X)
    (hu : members n U = q.val) (hv : members n V = i.val) :
    immediate n X U V ↔ i ∈ L.children q := by
  rw [immediate,Bool.and_eq_true,properly_iff,hv,hu,L.mem_children]
  refine and_congr L.lt_iff.symm ?_
  simp only [List.isEmpty_iff,List.filter_eq_nil_iff,Bool.and_eq_true,properly_iff,hv,hu]
  constructor
  · intro h j hj hj'
    obtain ⟨W,hW,eW⟩ := (hx j.val).mp j.property
    exact h W hW (by rw [eW]; exact ⟨L.lt_iff.mp hj,L.lt_iff.mp hj'⟩)
  · intro h W hW hh
    let j : L.Node := ⟨members n W,(hx _).mpr ⟨W,hW,rfl⟩⟩
    exact h j (L.lt_iff.mpr hh.1) (L.lt_iff.mpr hh.2)

theorem atlas_spec (hx : ListsFamily L X) (p : L.Node) :
    ListedBelow L p (atlas n X) := by
  intro q _
  constructor
  · obtain ⟨U,hU,e⟩ := (hx q.val).mp q.property
    exact ⟨_,List.mem_map.mpr ⟨U,hU,rfl⟩,e⟩
  · intro a ha he
    obtain ⟨U,_,rfl⟩ := List.mem_map.mp ha
    change members n U = q.val at he
    refine ⟨he,?_,?_⟩
    · intro V hV
      obtain ⟨hv,ht⟩ := List.mem_filter.mp hV
      let i : L.Node := ⟨members n V,(hx _).mpr ⟨V,hv,rfl⟩⟩
      exact ⟨i,(immediate_iff (i:=i) hx he rfl).mp ht,rfl⟩
    · intro i hi
      obtain ⟨V,hV,eV⟩ := (hx i.val).mp i.property
      exact ⟨V,List.mem_filter.mpr ⟨hV,(immediate_iff hx he eV).mpr hi⟩,eV⟩

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.atlas_spec
