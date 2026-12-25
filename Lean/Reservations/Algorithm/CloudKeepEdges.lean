import CloudKeepLabels
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recovering child trees from oriented paid links

The input child list can repeat labels or use different city orderings.
After removing duplicates, the local indices are simply list positions.
Only the proof uses a permutation of the mathematical child enumeration. -/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins SmallCut
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

abbrev Sides := List (Cell × Cell)

def pushCell (n : ℕ) (A : Cells) (U : Cell) :=
  if (A.filter (equalCity n U)).isEmpty then U :: A else A

def distinctCells (n : ℕ) (K : Cells) := K.foldl (pushCell n) []

def indices (m : ℕ) :=
  (List.range m).flatMap fun i => (List.range m).map fun j => (i,j)

def matchesSide (n : ℕ) (p q : Cell × Cell) :=
  equalCity n q.1 p.1 && equalCity n q.2 p.2

def localLink (n : ℕ) (K : Cells) (E : Sides) (p : Index) :=
  !((E.filter (matchesSide n (K.getD p.1 [],K.getD p.2 []))).isEmpty)

def edgeTable (n : ℕ) (K : Cells) (E : Sides) : Tree :=
  let A := distinctCells n K
  (A,(indices A.length).filter (localLink n A E))

lemma push_iff (n : ℕ) (A : Cells) (U : Cell) :
    (A.filter (equalCity n U)).isEmpty = true ↔ members n U ∉ A.map (members n) := by
  simp only [List.isEmpty_iff,List.filter_eq_nil_iff,List.mem_map,
    equalCity_iff,eq_comm (a:=members n U)]
  simp

lemma distinct_spec (n : ℕ) (K A : Cells) (ha : (A.map (members n)).Nodup) :
    let B := (K.foldl (pushCell n) A).map (members n)
    B.Nodup ∧ ∀ U, U ∈ B ↔ U ∈ K.map (members n) ∨ U ∈ A.map (members n) := by
  induction K generalizing A with
  | nil => exact ⟨ha,by simp⟩
  | cons U K ih =>
    rw [List.foldl_cons,pushCell]
    split
    next h =>
      have nn := (push_iff n A U).mp h
      obtain ⟨nd,eq⟩ := ih (U::A) (by simpa only [List.map_cons,List.nodup_cons] using And.intro nn ha)
      refine ⟨nd,fun X => ?_⟩
      rw [eq,List.map_cons,List.map_cons,List.mem_cons,List.mem_cons]
      tauto
    next h =>
      have mem := not_not.mp (mt (push_iff n A U).mpr h)
      obtain ⟨nd,eq⟩ := ih A ha
      refine ⟨nd,fun X => ?_⟩
      rw [eq,List.map_cons,List.mem_cons]
      constructor
      · exact fun l => l.imp Or.inr id
      rintro ((rfl|u)|u)
      · exact .inr mem
      · exact .inl u
      exact .inr u

lemma indices_iff (m : ℕ) (p : Index) : p ∈ indices m ↔ p.1 < m ∧ p.2 < m := by
  constructor
  · intro hp
    obtain ⟨i,hi,r⟩ := List.mem_flatMap.mp hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp r
    exact ⟨List.mem_range.mp hi,List.mem_range.mp hj⟩
  exact fun h => List.mem_flatMap.mpr ⟨_,List.mem_range.mpr h.1,List.mem_map.mpr
    ⟨_,List.mem_range.mpr h.2,rfl⟩⟩

lemma localLink_iff (n : ℕ) (K : Cells) (E : Sides) (p : Index) :
    localLink n K E p = true ↔ ∃ q ∈ E,
      members n q.1 = members n (K.getD p.1 []) ∧ members n q.2 = members n (K.getD p.2 []) := by
  simp only [localLink,Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff,
    List.filter_eq_nil_iff,matchesSide,Bool.and_eq_true,equalCity_iff]
  simp

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {C : ChildTrees d}
  {R : d.Region} {K : Cells} {E : Sides}

def RepresentsSides (C : ChildTrees d) (E : Sides) : Prop :=
  ∀ (R : d.Region) (i j : Fin R.children.card),
    (∃ q ∈ E, members n q.1 = R.kid i ∧ members n q.2 = R.kid j) ↔
      s(i,j) ∈ C.tree R ∧ i ≠ j

lemma numbering (hk : (K.map (members n)).toFinset = R.children) :
    (distinctCells n K).length = R.children.card ∧
    ∃ σ : Equiv.Perm (Fin R.children.card), ∀ i,
      members n ((distinctCells n K).getD i.val []) = R.kid (σ i) := by
  classical
  let A := distinctCells n K
  have h := distinct_spec n K [] (by simp)
  have nd : (A.map (members n)).Nodup := h.1
  have eq : (A.map (members n)).toFinset = R.children := by
    rw [← hk]
    ext U
    simpa only [A,distinctCells,List.mem_toFinset,List.map_nil,List.not_mem_nil,or_false] using h.2 U
  have size : A.length = R.children.card := by
    rw [← eq,List.toFinset_card_of_nodup nd,List.length_map]
  have lt (i : Fin R.children.card) : i.val < A.length := by rw [size]; exact i.isLt
  have inside (i : Fin R.children.card) : members n (A.getD i.val []) ∈ R.children := by
    apply Finset.mem_of_subset (show (A.map (members n)).toFinset ⊆ R.children from eq.le)
    rw [List.mem_toFinset,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (lt i),
      Option.getD_some]
    exact List.mem_map_of_mem (List.getElem_mem _)
  choose f hf using fun i => R.kid_onto (inside i)
  have inj : Function.Injective f := by
    intro i j same
    have e := (hf i).symm.trans ((congrArg R.kid same).trans (hf j))
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (lt i),List.getElem?_eq_getElem (lt j),
      Option.getD_some,Option.getD_some] at e
    have bound (i : Fin R.children.card) : i.val < (A.map (members n)).length := by
      rw [List.length_map];exact lt i
    have h' : (⟨i.val,bound i⟩ : Fin (A.map (members n)).length) = ⟨j.val,bound j⟩ := by
      apply List.nodup_iff_injective_getElem.mp nd
      simpa only [List.getElem_map] using e
    exact Fin.ext (congrArg (fun k : Fin (A.map (members n)).length => k.val) h')
  exact ⟨size,Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩),fun i => (hf i).symm⟩

theorem edgeTable_spec (hk : (K.map (members n)).toFinset = R.children)
    (he : RepresentsSides C E) :
    ∃ σ, Numbered C R (edgeTable n K E) σ := by
  obtain ⟨size,σ,hσ⟩ := numbering hk
  let A := distinctCells n K
  have ok (i j : Fin R.children.card) :
      localLink n A E (i.val,j.val) = true ↔ s(σ i,σ j) ∈ C.tree R ∧ σ i ≠ σ j := by
    rw [localLink_iff]
    simp only [A,hσ]
    exact he R _ _
  refine ⟨σ,size,hσ,?_,?_⟩
  · intro p hp
    obtain ⟨ind,act⟩ := List.mem_filter.mp hp
    obtain ⟨u,v⟩ := (indices_iff _ _).mp ind
    rw [size] at u v
    exact ⟨⟨_,u⟩,⟨_,v⟩,rfl,(ok _ _).mp act⟩
  intro i j mem ne
  exact List.mem_filter.mpr ⟨(indices_iff _ _).mpr
    (by rw [size];exact ⟨i.isLt,j.isLt⟩),(ok i j).mpr ⟨mem,ne⟩⟩

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.edgeTable_spec
