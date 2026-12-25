import Reservations.PathEmbedding

/-!
# Full witnesses from the tree incidence condition
After embedding the path positions, parity outside the region suffices.
No edge selected off these positions can touch a full witness.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.Embedding
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Polygon Paths.Polygon.Problem Residual
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {D : Diagram} {H chords T : Labels q.final.card}
  (E : q.Embedding D H)

def omitted (i : ℕ) := q.neighbors (E.cell i) \ (D.targets i).image E.cell

structure Tests (T chords : Labels q.final.card) : Prop where
  sub : H ⊆ q.F
  eligible : ∀ i ∈ D.vertices, E.cell i ∈ q.ordinary
  back : ∀ i ∈ D.vertices, ∃ J ∈ q.blocks.blocks, Biconnected R.graph J ∧ E.cell i ∈ J ∧
    E.cell (D.layout.back i) ∈ usable R.graph J (E.cell i)
  allowed : ∀ i ∈ D.vertices, (D.targets i).image E.cell ⊆ q.neighbors (E.cell i)
  positive : ∀ i ∈ D.vertices,
    (∑ A ∈ E.omitted i, pairSum x (E.cell i) A) ≤ 1-q.loss (E.cell i)
  chord : ∀ e : D.skeleton.Soft, s(E.idx e.val.1,E.idx e.val.2) ∈ (q.F \ H) ∩ chords
  full : ∀ i ∈ D.vertices, ∀ j, s(E.idx i,j) ∈ T → s(E.idx i,j) ∈ E.used

variable {E} {G : Edges n} {l : Label q.final.card → Label n}
  (a : E.Tests T chords) (hsub : H ⊆ T) (hl : ∀ e ∈ T, l e ∈ Paths.Search.labels q.U e)
  (hG : ∀ i, Joined G (q.U i))

def Tests.position : q.Position (E.line hsub hl hG) H chords where
  idx := E.idx
  sub := a.sub
  placed := fun _ hp => E.endpoints hp
  path := E.chosen
  eligible := a.eligible
  back := a.back
  allowed := a.allowed
  positive := fun i hi => sub_nonneg.mpr (a.positive i hi)
  chord := a.chord

include a hl in
theorem Tests.closed {i : ℕ} (hi : i ∈ D.vertices) :
    Paths.Closed (E.cell i) (copies (T \ E.used) l) := by
  rw [E.vertex hi,Paths.closed_copies]
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨he,hout⟩ := mem_sdiff.mp he
    have hn : E.idx i ≠ u := by
      rintro h
      rw [← h] at he hout
      exact hout (a.full i hi _ he)
    have hn' : E.idx i ≠ v := by
      rintro h
      rw [← h,Sym2.eq_swap] at he hout
      exact hout (a.full i hi _ he)
    have h (j) (h' : E.idx i ≠ j) : Disjoint (q.U (E.idx i)) (q.U j) :=
      R.children_disjoint (q.final_sub (q.U_mem _)) (q.final_sub (q.U_mem _))
        (fun he => h' (q.U_inj he))
    have hm : l s(u,v) ∈ betweenEdges (q.U u) (q.U v) := hl _ he
    obtain ⟨b,hb,c,hc,h'⟩ := (mem_filter.mp hm).2
    rw [h',mem_cutEdges_pair]
    exact fun he => he.elim (fun h₁ => disjoint_left.mp (h _ hn) h₁.1 hb)
      (fun h₂ => disjoint_left.mp (h _ hn') h₂.1 hc)

include a in
theorem Tests.even (he : ∀ i ∈ D.vertices, Even (crossings (E.cell i) G))
    (i) (hi : i ∈ D.vertices) :
    Even (crossings ((E.line hsub hl hG).cell i) (E.line hsub hl hG).fixed) := by
  change Even (crossings (E.cell i) (G+copies (T \ E.used) l))
  rw [Paths.crossings_sum,Paths.crossings_none (a.closed hl hi),add_zero]
  exact he _ hi

end Reservations.Bands.Region.Schedule.Embedding
