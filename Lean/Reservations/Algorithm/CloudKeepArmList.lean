import CloudCoverNumber
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Ordered row enumeration with separately indexed choices for each input row. -/
namespace Reservations.Paper.DirectedLP
open Finset Classical
set_option maxHeartbeats 600000

theorem Lists.rows {J α β : Type} [Fintype J] {W : List α} {g : J → α}
    (h : Lists W g) (f : α → List β) :
    Lists (W.flatMap f)
      (fun a : Σ j : J, Fin (f (g j)).length => (f (g a.1)).get a.2) := by
  let A := Σ j : J, Fin (f (g j)).length
  let row (j : J) : List A := (List.finRange (f (g j)).length).map (Sigma.mk j)
  let X := (univ : Finset J).toList.flatMap row
  let read (a : A) := (f (g a.1)).get a.2
  have nd : X.Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro j _
      exact (List.nodup_finRange _).map (fun i k e => by cases e; rfl)
    · apply (Finset.nodup_toList univ).imp
      intro j k ne x hx hy
      obtain ⟨i,_,h₁⟩ := List.mem_map.mp hx
      obtain ⟨t,_,h₂⟩ := List.mem_map.mp hy
      exact ne (congrArg Sigma.fst (h₁.trans h₂.symm))
  have all : X.Perm (univ : Finset A).toList := by
    rw [List.perm_ext_iff_of_nodup nd (Finset.nodup_toList univ)]
    rintro ⟨j,i⟩
    exact iff_of_true (List.mem_flatMap.mpr ⟨j,by simp,List.mem_map.mpr
      ⟨i,List.mem_finRange i,rfl⟩⟩) (by simp)
  have read_all : ((univ : Finset J).toList.map g).flatMap f = X.map read := by
    rw [List.flatMap_map]
    unfold X
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro j _
    unfold row
    rw [List.map_map]
    exact ((List.ofFn_eq_map (f:=(f (g j)).get)).symm.trans (List.ofFn_get _)).symm
  exact ((List.Perm.flatMap_right f h).trans (List.Perm.of_eq read_all)).trans (all.map read)

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.Lists.rows
