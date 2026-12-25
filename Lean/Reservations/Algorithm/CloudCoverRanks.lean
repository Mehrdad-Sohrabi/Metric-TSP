import CloudKeepEdges
import CloudFlexAtlas
import Reservations.ThresholdDiagram
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Positions in the duplicate-free list of retained cities' cells
number the mathematical nodes and their maximal children. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Classical Laminar Flex SmallCut
set_option maxHeartbeats 1300000
set_option maxRecDepth 8300
variable {n : ℕ} {α : Type} [Fintype α] {K : Flex.Cells} {f : α → Finset (Fin n)}

structure Enumerated (K : Flex.Cells) (f : α → Finset (Fin n)) where
  rank : α ≃ Fin K.length
  get : ∀ i, members n (K.getD (rank i).val []) = f i

def number (K : Flex.Cells) (f : α → Finset (Fin n)) (inj : Function.Injective f)
    (all : ∀ D, (∃ U ∈ K, members n U = D) ↔ ∃ i, f i = D) :
    Enumerated (distinctCells n K) f := by
  let A := distinctCells n K
  let B := A.map (members n)
  have h := distinct_spec n K [] (by simp)
  have nd : B.Nodup := h.1
  have mem (D) : D ∈ B ↔ ∃ i, f i = D := by
    rw [←all]
    simpa only [B,A,distinctCells,List.map_nil,List.not_mem_nil,or_false,List.mem_map] using h.2 D
  have count : A.length = Fintype.card α := by
    have eq : B.toFinset = univ.image f := by ext D; simp [mem]
    have size := congrArg Finset.card eq
    rw [List.toFinset_card_of_nodup nd,card_image_of_injective _ inj,card_univ] at size
    exact (List.length_map ..).symm.trans size
  have ht (i) : B.idxOf (f i) < B.length :=
    List.idxOf_lt_length_of_mem ((mem _).mpr ⟨i,rfl⟩)
  let r : α → Fin A.length := fun i => ⟨B.idxOf (f i),by simpa [B] using ht i⟩
  have get (i) : members n (A.getD (r i).val []) = f i := by
    have eq := List.getElem_idxOf (ht i)
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (r i).isLt,Option.getD_some]
    simpa only [B,List.getElem_map,r] using eq
  have ri : Function.Injective r := by
    intro i j he
    exact inj ((get i).symm.trans ((congrArg (fun k : Fin A.length => members n (A.getD k.val [])) he).trans (get j)))
  exact ⟨Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr
    ⟨ri,by rw [Fintype.card_fin,count]⟩),get⟩

def Enumerated.id (h : Enumerated K f) (i : α) := (h.rank i).val

theorem Enumerated.inj (h : Enumerated K f) : Function.Injective h.id :=
  fun _ _ e => h.rank.injective (Fin.ext e)

theorem Enumerated.range (h : Enumerated K f) :
    (List.range K.length).Perm ((univ : Finset α).toList.map h.id) := by
  rw [List.perm_ext_iff_of_nodup List.nodup_range ((Finset.nodup_toList univ).map h.inj)]
  intro k
  simp only [List.mem_range,List.mem_map,mem_toList,mem_univ,true_and]
  constructor
  · intro hk
    exact ⟨h.rank.symm ⟨k,hk⟩,by simp [id]⟩
  · rintro ⟨i,rfl⟩
    exact (h.rank i).isLt

variable {L : Family n}
def nodeNumbers (h : ListsFamily L K) :
    Enumerated (distinctCells n K) (fun i : L.Node => i.val) :=
  number K _ Subtype.val_injective (fun A => by simp [←h A,Family.Node])

def childNumbers (h : ListsFamily L K) {U : Cell} {p : L.Node} (he : members n U = p.val) :
    Enumerated (distinctCells n (K.filter (immediate n K U)))
      (fun i : L.Child p => i.val.val) := by
  refine number _ _ (fun _ _ ht => Subtype.ext (Subtype.ext ht)) ?_
  intro D
  constructor
  · rintro ⟨Y,hY,rfl⟩
    obtain ⟨hy,ht⟩ := List.mem_filter.mp hY
    let q : L.Node := ⟨members n Y,(h _).mpr ⟨Y,hy,rfl⟩⟩
    exact ⟨⟨q,(immediate_iff (i:=q) h he rfl).mp ht⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨Y,hY,eq⟩ := (h i.val.val).mp i.val.property
    exact ⟨Y,List.mem_filter.mpr ⟨hY,(immediate_iff h he eq).mpr i.property⟩,eq⟩

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.childNumbers
