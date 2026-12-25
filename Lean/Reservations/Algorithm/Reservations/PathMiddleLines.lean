import Reservations.PathTags
import Reservations.PathMiddleExtension

/-!
# Lemma 6.3, distinct predecessors of triangle middles

The same-direction vertex points to the middle. Opposite orientations
on a single adjacency therefore cannot make both ends into middles.
All labels towards the predecessor belong to the forbidden cut.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Grid
set_option maxHeartbeats 1900000

variable {P : Problem} {L : Layout P} {n : ℕ} {i j p : ℕ} {a b : P.Vertex}

def Layout.middles (L : Layout P) :=
  (univ : Finset P.Vertex).filter fun i => ∃ t, (L.role t).middle = i

theorem Layout.back_next (ha : a ∈ L.middles) (h : 0 < a.val) :
    L.next (L.back a.val) = a.val := by
  obtain ⟨t,ht⟩ := (mem_filter.mp ha).2
  have hs := (L.role t).slot
  have hi := (L.role t).immediate
  have hh := L.step (L.role t).same.property
  rw [ht] at hs hi
  rw [hi] at hh
  have hp := L.pred_step a.property h
  unfold Layout.slot Layout.prev at hs
  rw [hi] at hs
  have eq : L.back a.val = (L.role t).same.val := by omega
  rwa [eq]

theorem Layout.prev_inj_middles (B : Line L n) :
    Set.InjOn (fun i : P.Vertex => L.prev i.val) L.middles := by
  intro i hi j hj he
  have h₁ := L.pred_step i.property (B.interior _ i.property).1
  have h₂ := L.pred_step j.property (B.interior _ j.property).1
  have h₃ := L.back_next hi (B.interior _ i.property).1
  have h₄ := L.back_next hj (B.interior _ j.property).1
  have h₅ := L.different i.property (B.interior _ i.property).1
  change L.prev i.val = L.prev j.val at he
  unfold Layout.prev at he h₅
  unfold Layout.slot at h₅
  apply Subtype.ext
  by_contra hn
  have eq : L.back j.val = i.val := by omega
  rw [eq] at h₄
  rw [h₄] at h₅
  omega

namespace Line
variable (B : Line L n)

theorem same_cell {v : Fin n} (hi : v ∈ B.cell i) (hj : v ∈ B.cell j) :
    i = j := by_contra fun h => disjoint_left.mp (B.disjoint _ _ h) hi hj

theorem edge_cells {u v : ℕ} {e : Label n}
    (h₁ : Links (B.cell i) (B.cell j) e) (h₂ : Links (B.cell u) (B.cell v) e) :
    (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  obtain ⟨p,hp,q,hq,rfl⟩ := h₁
  obtain ⟨w,hw,z,hz,he⟩ := h₂
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨B.same_cell hp hw,B.same_cell hq hz⟩
  exact .inr ⟨B.same_cell hp hz,B.same_cell hq hw⟩

theorem predecessor_forbidden (i : P.Vertex) :
    betweenEdges (B.cell i.val) (B.cell (L.back i.val)) ⊆
      cutEdges (B.cell i.val) \ B.linksTo i.val (L.targets i.val) := by
  intro e he
  have h : Links (B.cell i.val) (B.cell (L.back i.val)) e := (mem_filter.mp he).2
  have hh := L.pred_step i.property (B.interior _ i.property).1
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · obtain ⟨u,hu,v,hv,rfl⟩ := h
    exact mem_cutEdges_pair.mpr (.inl ⟨hu,fun hw =>
      (show i.val ≠ L.back i.val by omega) (B.same_cell hw hv)⟩)
  intro h'
  obtain ⟨j,hj,hj'⟩ := B.at_target.mp h'
  have h₁ := B.edge_cells h hj'
  have h₂ := L.points _ i.property _ hj
  unfold Layout.back at h₁ hh
  split at h₁ <;> omega

end Line

end Reservations.Paths.Polygon.Problem
