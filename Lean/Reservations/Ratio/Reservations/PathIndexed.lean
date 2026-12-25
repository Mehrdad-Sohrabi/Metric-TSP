import Reservations.PathImageBound
import Reservations.PathBlockCover

/-!
# Indexing a selected edge set by the actual surviving child sets
The connected components coincide with those of the labeled graph
on the finite child indices.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
set_option maxHeartbeats 1700000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {B H : Labels q.final.card} {J : Finset (Piece n)}

def indexed (B : Labels q.final.card) : SimpleGraph (Piece n) where
  Adj U V := ∃ i j, q.U i = U ∧ q.U j = V ∧ (edgeGraph B).Adj i j
  symm := by
    constructor
    rintro U V ⟨i,j,hi,hj,he⟩
    exact ⟨j,i,hj,hi,he.symm⟩
  loopless := by
    constructor
    rintro U ⟨i,j,hi,hj,he⟩
    exact he.ne (q.U_inj (hi.trans hj.symm))

theorem indexed_adj {i j : Fin q.final.card} :
    (q.indexed B).Adj (q.U i) (q.U j) ↔ (edgeGraph B).Adj i j := by
  refine ⟨?_,fun h => ⟨i,j,rfl,rfl,h⟩⟩
  rintro ⟨u,v,hu,hv,h⟩
  rwa [← q.U_inj hu,← q.U_inj hv]

theorem indexed_mono (h : H ⊆ B) : q.indexed H ≤ q.indexed B := by
  rintro _ _ ⟨i,j,hi,hj,he⟩
  exact ⟨i,j,hi,hj,edgeGraph_mono h he⟩

theorem indexed_reach {i j : Fin q.final.card} :
    (edgeGraph B).Reachable i j ↔
      (Exposure.remaining (q.indexed B) q.final).Reachable (q.U i) (q.U j) := by
  constructor
  · intro h
    refine propagate_reachable h
      (fun a => (Exposure.remaining (q.indexed B) q.final).Reachable (q.U i) (q.U a))
      (Reachable.refl _) ?_
    intro a b ha hab
    have he : (Exposure.remaining (q.indexed B) q.final).Adj (q.U a) (q.U b) :=
      ⟨q.indexed_adj.mpr hab,q.U_mem _,q.U_mem _⟩
    exact ha.trans he.reachable
  · intro h
    refine propagate_reachable h
      (fun V => ∀ k, q.U k = V → (edgeGraph B).Reachable i k)
      (fun k hk => by rw [q.U_inj hk]) ?_ j rfl
    intro V W hV hw k hk
    obtain ⟨l,hl⟩ := q.U_onto hw.2.1
    exact (hV _ hl).trans (q.indexed_adj.mp (by rw [hl,hk]; exact hw.1)).reachable

theorem indexed_card (B : Labels q.final.card) :
    (clusters (q.indexed B) q.final).card = numComp B := by
  let pick := fun C : (edgeGraph B).ConnectedComponent => C.exists_rep.choose
  have h (C : (edgeGraph B).ConnectedComponent) :
      (edgeGraph B).connectedComponentMk (pick C) = C := C.exists_rep.choose_spec
  symm
  unfold numComp
  rw [← card_univ]
  refine card_bij (fun C _ => cluster (q.indexed B) q.final (q.U (pick C))) ?_ ?_ ?_
  · exact fun C _ => mem_image_of_mem _ (q.U_mem _)
  · intro C _ D _ he
    have he' := cluster_self (q.indexed B) (q.U_mem (pick D))
    rw [← he] at he'
    exact (h C).symm.trans ((ConnectedComponent.sound
      (q.indexed_reach.mpr (mem_cluster.mp he').2)).trans (h D))
  · intro P hp
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hp
    obtain ⟨i,rfl⟩ := q.U_onto hV
    let C := (edgeGraph B).connectedComponentMk i
    exact ⟨C,mem_univ _,cluster_eq (mem_cluster.mpr
      ⟨q.U_mem _,q.indexed_reach.mp (ConnectedComponent.exact (h C))⟩)⟩

theorem indexed_local (h : B ⊆ q.blockEdges J) {a b : Piece n}
    (he : (q.indexed B).Adj a b) : a ∈ J ∧ b ∈ J := by
  obtain ⟨i,j,rfl,rfl,hij⟩ := he
  have hh := (mem_filter.mp (h (edgeGraph_adj.mp hij).1)).2
  exact ⟨hh i (Sym2.mem_iff.mpr (.inl rfl)),hh j (Sym2.mem_iff.mpr (.inr rfl))⟩

end Reservations.Bands.Region.Schedule
