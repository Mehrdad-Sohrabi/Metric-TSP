import CloudJointInputSpec
import CloudJointFacesAuto
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Certifying the member chosen from the actual top forest -/
noncomputable section
namespace Reservations.Paper.Cable.Pins
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Paths.Graphic
open Assembly.Discount.Cutoff.Batch.Network
open Manuscript.Sparse Manuscript.Sparse.Triangle Route
set_option maxHeartbeats 1230000
set_option maxRecDepth 10300

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {code : ℤ ↪ ℕ} {F G : Finset (Fin L.m)}
  {b : Bundle} {h : ℝ} {p : Fin B.sites.card → Occupied}
  {i : Fin L.m} {U : Piece (n+1)} {w : Contact} {g : Rows}

theorem Data.with_flags (ok : Data B code h F b p)
    (f : Occupied → Bool) (flags : ∀ j, f (p j) = true ↔ B.pick j ∈ G) :
    Data B code h G (install f b) (adjust f ∘ p) := by
  refine ⟨ok.count,ok.costs,ok.base,ok.items,ok.tickets,?_,?_,ok.strips⟩
  · simp only [install,ok.cells,List.map_map]
  intro j
  have r := ok.ports j
  exact ⟨r.number,r.rank,r.level,flags j,r.mate,r.second,r.alt,r.principal,r.left,r.right⟩

theorem intact_spec (raw : Raw L i U w) (hT : Bands.Greedy L.priorityKey T)
    (rep : Records (T ∩ L.lowPrefix (d.s ((L.site i).level+1))) g) :
    intact w.1.1.1 g w.2.flatten = true ↔ TopOwn L i U := by
  rw [raw.n_eq,intact_iff (inter_subset_left.trans (subset_edgeFinset_of_isSpanningTree hT.tree)) rep]
  simp only [label_set raw,hT.prefix_reach _ (L.lowPrefix_down (d.positive _))]
  refine ⟨?_,?_⟩
  · intro joined X hX Y hY
    have hx := CutTree.tip_mem (mem_filter.mp hX).2
    have hy := CutTree.tip_mem (mem_filter.mp hY).2
    rw [part_eq (top_band L i) (i:=i) rfl (final_cell (mem_filter.mp hX).2).1 hx,
      part_eq (top_band L i) (i:=i) rfl (final_cell (mem_filter.mp hY).2).1 hy]
    exact span_eq_iff.mpr (joined _ ⟨X,hX,hx⟩ _ ⟨Y,hY,hy⟩)
  rintro own a ⟨X,hX,ha⟩ b ⟨Y,hY,hb⟩
  have eq := own X hX Y hY
  rw [part_eq (top_band L i) (i:=i) rfl (final_cell (mem_filter.mp hX).2).1 ha,
      part_eq (top_band L i) (i:=i) rfl (final_cell (mem_filter.mp hY).2).1 hb] at eq
  exact span_eq_iff.mp eq

def rightSet (L : d.Schedules hx) := univ.filter fun i => TopOwn L i (L.V i)

theorem Data.spine_flags (ok : Data B code h F b p) (hT : Bands.Greedy L.priorityKey T) :
    Data B code h (rightSet L) (install preferRight b) (adjust preferRight ∘ p) := by
  apply ok.with_flags
  intro j
  rw [rightSet,mem_filter,and_iff_right (mem_univ _)]
  exact intact_spec (ok.ports j).right hT (ok.strips j).top

theorem right_primary (full : (L.localPlan (L.site i)).Full) (far : farClass L i)
    (regular : ¬ Exceptional L i (finalKey L (L.site i))) : PrimaryOwn L (rightSet L) i := by
  rw [PrimaryOwn,primaryEnd]
  split
  next h => exact (mem_filter.mp h).2
  next h =>
    exact (regular_primary full far regular).resolve_right fun y =>
      h (mem_filter.mpr ⟨mem_univ _,y⟩)
end Reservations.Paper.Cable.Pins
#print axioms Reservations.Paper.Cable.Pins.Data.spine_flags
#print axioms Reservations.Paper.Cable.Pins.right_primary
