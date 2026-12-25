import Reservations.PathData

/-!
# Original-label repairs from the actual price search
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.Position
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
open Paths.Search Paths.Polygon Paths.Polygon.Problem
set_option maxHeartbeats 2200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {D : Diagram} {B : Line D.layout n}
  {H chords : Labels q.final.card} (z : q.Position B H chords)
  {stop : ℝ} (hx : x ∈ subtourLP n) (hq : q.Full)
  (t : Vec n) (ht : ∀ b, 0 ≤ t b)
  (g : Paths.Search.Prices q.F ((q.quotations chords t ht).rate H stop) stop)

def physical : Physical ((z.data t ht hx hq g).line B)
    (z.data t ht hx hq g).tags R.price c x where
  positive := d.positive R.level
  tracking := fun i => R.price*t (B.reserve i.val)
  nonneg := fun _ => mul_nonneg (d.positive R.level).le (ht _)
  tracked := by
    intro i
    let Q := q.quotations chords t ht
    have hm := B.slot_mem (show i.val ∈ D.skeleton.vertices from i.property)
    change R.price*(1+tag Q B (D.layout.slot i.val)) ≤ c (B.reserve i.val)+R.price*t (B.reserve i.val)
    rw [tag,ite_eq_left hm,← q.label_price chords t ht,add_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_right _ _)) (d.positive R.level).le
  excluded := by
    intro i
    have hi : i.val ∈ D.vertices := i.property
    exact (q.loss_exact B _ (z.survivor hi) (z.allowed _ hi)).le
  successor := by
    intro i
    have hi : i.val ∈ D.vertices := i.property
    obtain ⟨h₁,h₂⟩ := z.successor hi
    obtain ⟨b,hb,hc⟩ := q.label_upper (z.sub h₁)
    change ∃ b ∈ betweenEdges (B.cell i.val) (B.cell (D.next i.val)), c b ≤ R.price*μ
    rw [z.vertex hi,h₂]
    exact ⟨b,hb,hc.le⟩
  soft := by
    intro e
    obtain ⟨h₁,h₂,_⟩ := D.layout.incident e
    obtain ⟨b,hb,hc⟩ := q.label_cheapest chords t ht (z.pair_mem e)
    change ∃ b ∈ betweenEdges (B.cell e.val.1) (B.cell e.val.2),
      c b ≤ R.price*(1+(q.quotations chords t ht).basic (z.pair e))
    rw [z.vertex h₁,z.vertex h₂]
    exact ⟨b,hb,hc.le⟩
  mass := fun _ => rfl

end Reservations.Bands.Region.Schedule.Position
