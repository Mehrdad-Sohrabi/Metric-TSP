import Reservations.SoftTodayAssigned
import Reservations.PathSoftMenu

/-!
# Matching the designation and the physical replacement rule

On a hard-independent set the omitted neighbors are precisely the pairs
charged in the dual estimate. A soft edge with no charge at its source is
an actual admissible replacement whenever it misses the blocked center.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.HardChoice
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J W F : Finset (Piece n)} {H : Labels q.final.card}
  {i : Piece n} {l : Label q.final.card → Label n} (b : q.HardChoice H J)

theorem charges_eq (hi : i ∈ b.selected) :
    Indexing.omitted (q:=q) H J b.selected b.before i = b.forbidden i := by
  ext j
  constructor
  · intro h
    obtain ⟨hj,soft,own⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨q.ordinary_final (b.ordinary _ hj),own.1.2.1⟩,
      hj,own⟩
  intro h
  have own : b.Own i j := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨own.1,b.free _ hi _ own.1,own.2⟩

theorem Release.survives {b : q.HardChoice H J} (r : b.Release) (tree : q.OnTree H J l)
    (sub : ∀ j ∈ W, j ∈ J ∧ j ∈ q.ordinary)
    (after : ∀ i ∈ b.selected, b.after i ∉ F) (away : ∀ j ∈ W, j ∉ F) :
    Indexing.survives (q:=q) H J W b.selected b.before (r.repair F l) := by
  intro i hi j hj adj soft free e he
  apply (r.backup F tree hi (after _ hi)).2
  refine mem_offers.mpr ⟨j,?_,he⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨q.ordinary_final (sub _ hj).2,adj⟩,
    ⟨⟨(sub _ hj).1,adj,?_⟩,?_⟩,away _ hj⟩
  · intro eq
    exact soft (eq.symm ▸ b.system.adj_before hi tree.connect)
  intro own
  exact free (mem_filter.mpr ⟨own.1,soft,own.2⟩)

end Reservations.Bands.Region.Schedule.HardChoice
#print axioms Reservations.Bands.Region.Schedule.HardChoice.Release.survives
