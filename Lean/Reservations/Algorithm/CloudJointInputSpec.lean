import CloudJointInputs
import CloudJointPortSpec
import CloudJointSurveyPlan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Proving correctness from the original contact records

The geometric input contains the orientations, one band strip
per selected site, the original tree, and the static ordinary
rows. The contact hypotheses are independent of both anchor
choices and the history of the parity pass. -/
noncomputable section
namespace Reservations.Paper.Cable.Pins
open MetricTSP TSPGap Classical Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Assembly.Discount.Cutoff.Batch.Network
open Manuscript.Sparse.Triangle
open Flex Market
set_option maxHeartbeats 1350000
set_option maxRecDepth 10500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {code : ℤ ↪ ℕ} {F : Finset (Fin L.m)}
  {b : Bundle} {h : ℝ} {p : Fin B.sites.card → Occupied}
  (full : ∀ R, (L.localPlan R).Full)

structure Data (B : Batch W) (code : ℤ ↪ ℕ) (h : ℝ) (F : Finset (Fin L.m))
    (b : Bundle) (p : Fin B.sites.card → Occupied) : Prop where
  count : b.1.1.1 = n+1
  costs : edgeVec (n+1) b.1.1.2.1 = c
  base : Copies W.baseTree.val b.1.2.1
  items : ∃ r, (∀ j, Initial W code (B.keep j) (r j)) ∧
    b.1.2.2.1 = (descending B.sitesᶜ.card B.sitesᶜ.card).map r
  tickets : ∃ t, b.1.2.2.2 = (List.finRange B.sitesᶜ.card).map t ∧
    ∀ j, B.TicketAt j (t j)
  cells : b.2.2 = (List.finRange B.sites.card).map p
  ports : ∀ j, Spec B code F j (p j).1
  strips : ∀ j, ForestAt L T h code (L.site (B.pick j)).level (p j).2

namespace Data
variable (ok : Data B code h F b p)
include ok

theorem goods : B.StockAt full (stock b) := by
  refine ⟨?_,?_,ok.tickets⟩
  · change Receipt.Tariff c (Receipt.tariff (b.1.1.1,b.1.1.2.1,b.1.1.2.2))
    rw [ok.count]
    exact Receipt.from_vectors ok.costs
  refine ⟨fun j => card (p j).1,?_,fun j => (ok.ports j).cardAt full⟩
  simp only [stock,ok.cells,List.map_map,Function.comp_def]

theorem wires : Board.Wiring B full code (fun j => wire (p j).1) (board b).2.2.2 :=
  ⟨by simp only [board,ok.cells,List.map_map,Function.comp_def],
   fun j => (ok.ports j).number,fun j => (ok.ports j).rank,
   fun j => (ok.ports j).level,fun j => (ok.ports j).arc full⟩

theorem bridge (N : B.Network full h) (face : F = N.side (B.active default)) :
    N.BoardSpec code (board b) := by
  refine ⟨ok.base,?_,?_,ok.items,_,ok.wires full,?_⟩
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    rw [ok.cells] at hq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
    exact ⟨_,ok.strips j⟩
  · intro i hi
    rw [←B.image] at hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    refine ⟨_,List.mem_map.mpr ⟨p j,?_,rfl⟩,ok.strips j⟩
    rw [ok.cells]
    exact List.mem_map_of_mem (by simp)
  exact ⟨fun j => (ok.ports j).number,fun j => (ok.ports j).mate,
    fun j => (ok.ports j).rightLink full,fun j => (ok.ports j).leftLink full,
    fun j => (ok.ports j).second,fun j => (ok.ports j).alt,
    fun j => (ok.ports j).left.member,fun j => (ok.ports j).right.member,
    fun j => (ok.ports j).face.trans (by rw [face])⟩

theorem stationLabels :
    PathBoard.LabelsAt B full (fun j => PathBoard.survey (roster b).1 (roster b).2.2.2
      (station (p j))) :=
  ⟨fun j => (ok.ports j).mate,fun j => (ok.ports j).rightLink full,
    fun j => (ok.ports j).leftLink full,fun j => (ok.ports j).second,
    fun j => (ok.ports j).alt,fun j => (ok.ports j).left.member,
    fun j => (ok.ports j).right.member⟩

omit ok
variable (spec : Data B code 0.025 F b p)
include spec

theorem stations (tree : Records T b.2.1) :
    PathBoard.SurveyInput B full code F (roster b).1 (fun j => station (p j))
      (roster b).2.2.2 := by
  have eq : (roster b).2.2.2.map Prod.fst = (board b).2.2.2 := by
    simp only [roster,board,List.map_map,Function.comp_def,station]
  refine ⟨by simp only [roster,spec.cells,List.map_map,Function.comp_def],
    ?_,tree,fun j => (spec.strips j).level,fun j => (spec.strips j).vertices,
    fun j => (spec.strips j).top,fun j => (spec.strips j).base,?_,?_,?_,
    fun j => (spec.ports j).face⟩
  · rw [eq]
    exact spec.wires full
  · intro j u
    have r := spec.ports j
    change u.val ∈ (if (p j).1.2.1 then (rhs (p j).1).2.flatten else
      (lhs (p j).1).2.flatten) ↔ _
    rw [if_congr r.face rfl rfl,primaryEnd]
    split
    · exact label_set r.right
    exact label_set r.left
  · intro j u
    have r := spec.ports j
    change u.val ∈ ((lhs (p j).1).2.flatten ++ (rhs (p j).1).2.flatten) ↔ _
    rw [List.mem_append,label_set r.left,label_set r.right]
    simp only [contacts,mem_union]
    constructor
    · rintro (⟨K,h,hk⟩|⟨K,h,hk⟩)
      · exact ⟨K,Or.inl h,hk⟩
      exact ⟨K,Or.inr h,hk⟩
    rintro ⟨K,h|h,hk⟩
    · exact Or.inl ⟨K,h,hk⟩
    exact Or.inr ⟨K,h,hk⟩
  intro j y
  have r := spec.ports j
  let hit := fun Z => ∃ Y : L.Anchor (B.pick j) Z (anchorMass L (B.pick j)), y ∈ Y.A
  change y.val ∈ (if (p j).1.2.1 then cities (lhs (p j).1) else cities (rhs (p j).1)) ↔
    hit (otherEnd L F (B.pick j))
  rw [if_congr r.face rfl rfl]
  by_cases h : B.pick j ∈ F
  · rw [ite_eq_left h,show otherEnd L F (B.pick j) = L.U (B.pick j) from ite_eq_left h]
    exact city_set r.left (mem_insert_self ..) (B.inc _ (B.mem j)) (full _)
      (B.first full j) y
  rw [ite_eq_right h,show otherEnd L F (B.pick j) = L.V (B.pick j) from ite_eq_right h]
  exact city_set r.right (mem_insert_of_mem (mem_singleton_self _)) (B.inc _ (B.mem j))
    (full _) (B.second full j) y

end Data
end Reservations.Paper.Cable.Pins
#print axioms Reservations.Paper.Cable.Pins.Data.bridge
#print axioms Reservations.Paper.Cable.Pins.Data.stations
#print axioms Reservations.Paper.Cable.Pins.Data.goods
