import Reservations.PathPosition

/-!
# Witness scores on actual regional price-search instances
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

def pair (e : D.skeleton.Soft) := s(z.idx e.val.1,z.idx e.val.2)

theorem pair_mem (e : D.skeleton.Soft) : z.pair e ∈ q.F :=
  (mem_sdiff.mp (mem_inter.mp (z.chord e)).1).1

theorem successor {i : ℕ} (hi : i ∈ D.vertices) :
    s(z.idx i,z.idx (D.next i)) ∈ H ∧ B.cell (D.next i) = q.U (z.idx (D.next i)) := by
  apply z.consecutive hi
  have h : i+1 = D.next i ∨ D.next i+1 = i := D.layout.step hi
  unfold Paths.length
  omega

theorem member {j : ℕ} (hj : j ∈ B.positions) :
    B.label j ∈ labels q.U s(z.idx j,z.idx (j+1)) := by
  change B.label j ∈ betweenEdges (q.U (z.idx j)) (q.U (z.idx (j+1)))
  rw [← (z.placed _ hj).1,← (z.placed _ hj).2]
  exact mem_filter.mpr ⟨mem_univ _,B.links j hj⟩

def tag (Q : Book q.F q.U) (B : Line D.layout n) (j : ℕ) : ℝ :=
  if j ∈ B.positions then min ρ (Q.premium (B.label j)) else 0

include z in
theorem tag_range (Q : Book q.F q.U) (j : ℕ) : 0 ≤ tag Q B j ∧ tag Q B j ≤ ρ := by
  unfold tag
  split
  · rename_i hj
    obtain ⟨ha,_,hu⟩ := Q.range _ (z.sub (z.path _ hj)) _ (z.member hj)
    exact ⟨le_min rho_nn (add_nonneg ha hu),min_le_left _ _⟩
  exact ⟨le_rfl,rho_nn⟩

def data (hx : x ∈ subtourLP n) (hq : q.Full)
    (g : Paths.Search.Prices q.F ((q.quotations chords t ht).rate H stop) stop) :
    Data D.layout where
  w := fun i => q.netWeight B i.val
  tag := tag (q.quotations chords t ht) B
  price := fun e => (q.quotations chords t ht).basic (z.pair e)
  mass := fun e => pairSum x (B.cell e.val.1) (B.cell e.val.2)
  connect := fun i j => g.capped s(z.idx i,z.idx j)
  w_range := fun i => z.weight_range hx hq i.property
  mass_nn := fun e => pairSum_nonneg hx.1 _ _
  tag_range := z.tag_range _
  price_range := fun e => (q.quotations chords t ht).basic_range (z.pair_mem e)
  connect_range := fun i j => g.capped_range _
  symmetric := fun i j => g.capped_symmetric _ _
  self := fun i => g.capped_self _
  contracted := by
    intro i j h k
    have hm := (z.consecutive h.1 h.2.2).1
    exact g.capped_contracted (z.sub hm) (ite_eq_left hm) _

end Reservations.Bands.Region.Schedule.Position
