import CloudSoftPick
import CloudSoftLayout
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A planar numbering from the explicit data -/
namespace Reservations.Paper.Ribbon
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Price.Exposure
open Column Grid Bands Bands.Residual SmallCut Flex Flex.Measure
set_option maxHeartbeats 2450000
set_option maxRecDepth 10100

def ordinal {α : Type} [DecidableEq α] (L : List α) (x : α) := L.idxOf x
def number (v : Rate) (t : Trail) (W : Cells) (u : Cell) :=
  let C := component v W u
  ordinal W (C.getD 0 []) * (W.length + 1) + rank t C (start t C) u + 1

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {K W : Cells} {U V A : Cell} {G H : SimpleGraph (Piece n)}
    {E : List Arc} {J : Finset (Piece n)}
local notation "v₀" => ((n,cs,xs),s)
local notation "t₀" => ((n,E),K)

theorem ordinal_lt {α : Type} [DecidableEq α] {L : List α} {x : α} (hx : x ∈ L) : ordinal L x < L.length := List.idxOf_lt_length_of_mem hx

theorem ordinal_inj {α : Type} [DecidableEq α] {L : List α} {x y : α}
    (hx : x ∈ L) (hy : y ∈ L) (eq : ordinal L x = ordinal L y) : x = y := by
  have hit : L[ordinal L x]? = some x := by
    rw [ordinal,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hx),List.getElem_idxOf]
  rw [eq,ordinal,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hy),List.getElem_idxOf] at hit
  exact Option.some.inj hit.symm

theorem chosen_mem {C : Finset (Piece n)} (h : C ∈ clusters G (reads n W)) :
    (printCells n W C).getD 0 [] ∈ W ∧ members n ((printCells n W C).getD 0 []) ∈ C := by
  have eq := printCells_eq (component_sub h)
  obtain ⟨u,hu⟩ := component_nonempty h
  obtain ⟨U,hU,_⟩ := reads_iff.mp (eq.symm ▸ hu)
  have hit := List.mem_filter.mp (get_mem (y:=[]) hU)
  exact ⟨hit.1,of_decide_eq_true hit.2⟩

theorem numbered (h : Context R cs xs s) (m : Lines n E K H J)
    (bic : Biconnected R.graph J) (le : H ≤ R.graph)
    (f : Soft.EligibleSites R.graph H J (reads n W)) (nd : (W.map (members n)).Nodup) :
    ∃ p, Soft.Layout R.graph (reads n W) (W.length*(W.length+1)) p ∧
      ∀ u, members n u ∈ reads n W → number v₀ t₀ W u = p (members n u) := by
  let id := fun C => ordinal W ((printCells n W C).getD 0 [])
  let beginAt := fun C => members n (start t₀ (printCells n W C))
  have upper (C) (hc : C ∈ clusters R.graph (reads n W)) : id C < W.length :=
    ordinal_lt (chosen_mem hc).1
  have key (C) (hc : C ∈ clusters R.graph (reads n W))
      (D) (hd : D ∈ clusters R.graph (reads n W)) (eq : id C = id D) : C = D := by
    have same := ordinal_inj (chosen_mem hc).1 (chosen_mem hd).1 eq
    rw [Bands.Residual.component_eq hc (chosen_mem hc).2,
      Bands.Residual.component_eq hd (chosen_mem hd).2,same]
  have anchor (C) (hc : C ∈ clusters R.graph (reads n W)) : Soft.Anchor H J C (beginAt C) := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    have eq := printCells_eq (component_sub hc)
    have existsA := Soft.anchored bic le m.connected m.forest f hu
    have atC := m.start_spec (eq.symm ▸ existsA)
    rwa [eq] at atC
  refine ⟨_,Soft.positions bic le m.connected m.forest f reads_card id beginAt upper key anchor,?_⟩
  intro u hu
  let C := cluster R.graph (reads n W) (members n u)
  have hc : C ∈ clusters R.graph (reads n W) := mem_image_of_mem _ hu
  have eq := printCells_eq (component_sub hc)
  have ndC : ((printCells n W C).map (members n)).Nodup :=
    nd.sublist (List.filter_sublist.map _)
  have r := m.rank_eq (eq.symm ▸ ((component_sub hc).trans f.sub)) ndC
    (a:=start t₀ (printCells n W C)) (u:=u)
    (by rw [eq]; exact anchor C hc) (by rw [eq]; exact cluster_self _ hu)
  rw [eq] at r
  rw [number,component_eq h hu]
  exact congrArg (fun q => id C * (W.length+1) + q + 1) r

end
end Reservations.Paper.Ribbon
#print axioms Reservations.Paper.Ribbon.numbered
