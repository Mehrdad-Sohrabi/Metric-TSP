import Reservations.PathAssign
import Reservations.PathOmissions

/-!
# Placing an unblocked path on the actual child graph
Given the path positions and the ordinary tests admissible on them,
derive the weight range by failure of the pair removal, the admissible
loss at every test, and the contracted classes at every hard conflict.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
open Paths.Search Paths.Polygon Paths.Polygon.Problem Residual
set_option maxHeartbeats 1800000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {D : Diagram} (B : Line D.layout n)

structure Position (B : Line D.layout n) (H chords : Labels q.final.card) where
  idx : ℕ → Fin q.final.card
  sub : H ⊆ q.F
  placed : ∀ p ∈ B.positions,
    B.cell p = q.U (idx p) ∧ B.cell (p+1) = q.U (idx (p+1))
  path : ∀ p ∈ B.positions, s(idx p,idx (p+1)) ∈ H
  eligible : ∀ i ∈ D.vertices, B.cell i ∈ q.ordinary
  back : ∀ i ∈ D.vertices, ∃ J ∈ q.blocks.blocks, Biconnected R.graph J ∧ B.cell i ∈ J ∧
    B.cell (D.layout.back i) ∈ usable R.graph J (B.cell i)
  allowed : ∀ i ∈ D.vertices, targets B i ⊆ q.neighbors (B.cell i)
  positive : ∀ i ∈ D.vertices, 0 ≤ q.netWeight B i
  chord : ∀ e : D.skeleton.Soft, s(idx e.val.1,idx e.val.2) ∈ (q.F \ H) ∩ chords

namespace Position
variable {q B} {H chords : Labels q.final.card} (z : q.Position B H chords)
  {i j : ℕ}

theorem vertex (hi : i ∈ D.vertices) : B.cell i = q.U (z.idx i) :=
  (z.placed _ (B.interior i hi).2.2).1

include z in
theorem survivor (hi : i ∈ D.vertices) : B.cell i ∈ q.final :=
  (mem_filter.mp (mem_filter.mp (z.eligible _ hi)).1).1

theorem consecutive (hi : i ∈ D.vertices) (h : Paths.length i j = 1) :
    s(z.idx i,z.idx j) ∈ H ∧ B.cell j = q.U (z.idx j) := by
  obtain ⟨_,hl,hr⟩ := B.interior i hi
  unfold Paths.length at h
  rcases (show i+1 = j ∨ j+1 = i by omega) with h'|h'
  · subst j
    exact ⟨z.path i hr,(z.placed _ hr).2⟩
  subst i
  have hp : j ∈ B.positions := by simpa using hl
  rw [Sym2.eq_swap]
  exact ⟨z.path j hp,(z.placed _ hp).1⟩

include z in
theorem omitted_back (hi : i ∈ D.vertices) :
    B.cell (D.layout.back i) ∈ q.omitted B i := by
  obtain ⟨J,hJ,_,_,hV⟩ := z.back i hi
  refine mem_sdiff.mpr ⟨q.usable_neighbors (q.blocks.sub _ hJ) _ hV,?_⟩
  intro h
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  have h₁ := D.layout.points i hi _ hj
  have h₂ := (B.interior i hi).1
  have hne : j ≠ D.layout.back i := by unfold Layout.back; split <;> omega
  obtain ⟨v,hv⟩ := (R.mem_children.mp (q.final_sub (q.blocks.sub J hJ (mem_usable.mp hV).1))).1.nonempty
  exact disjoint_left.mp (B.disjoint _ _ hne) (he.symm ▸ hv) hv

include z in
theorem weight_range (hx : x ∈ subtourLP n) (hq : q.Full) (hi : i ∈ D.vertices) :
    0 ≤ q.netWeight B i ∧ q.netWeight B i ≤ fh := by
  obtain ⟨J,hJ,hb,hu,hv⟩ := z.back i hi
  obtain ⟨hh,hl,_⟩ := mem_filter.mp (z.eligible _ hi)
  obtain ⟨_,_,hn,_,he,_⟩ := mem_filter.mp hh
  have hs : q.neighbors (B.cell i) ⊆ J := fun _ h =>
    q.blocks.absorb J hJ _ hu hn _ (q.neighbors_mem h).1 (q.neighbors_mem h).2
  have h := q.heavy hx hq (q.blocks.sub _ hJ) hb hu hs he hl hv
  exact ⟨z.positive _ hi,(q.netWeight_le B hx (z.omitted_back hi) h.1).le⟩

end Position
end Reservations.Bands.Region.Schedule
