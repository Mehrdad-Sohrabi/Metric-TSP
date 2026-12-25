import Reservations.SiteSecondaryNet

/-!
# Keeping chosen contacts while completing the final block trees (§§9–12)

A regular contact uses a removed source at most once. A further contact
may use either source provided it is the only contact of its step into
its component of the remaining graph. Its destination may be removed at
a later step. The proof removes the earliest step's further contacts first.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph Paths.Graphic
open Residual Exposure
set_option maxHeartbeats 2300000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) (I : Type)

structure TimedContacts where
  whenAt : I → Step n
  source : I → Fin R.children.card
  target : I → Fin R.children.card
  extra : I → Prop
  scheduled : ∀ i, whenAt i ∈ q.steps
  starts : ∀ i, R.childAt (source i) ∈ (whenAt i).ends
  ends : ∀ i, R.childAt (target i) ∈ (whenAt i).rest
  edge : ∀ i, s(source i,target i) ∈ R.fullEdges
  regular : ∀ i j, ¬ extra i → ¬ extra j → whenAt i = whenAt j → source i = source j → i = j
  separate : ∀ i j, extra i → whenAt i = whenAt j →
    R.childAt (target j) ∈ cluster R.graph (whenAt i).rest (R.childAt (target i)) → i = j

namespace TimedContacts
variable {q I} (P : q.TimedContacts I)

def link (i : I) := s(P.source i,P.target i)

def restEdge (i : I) (u v : Fin R.children.card) : Prop :=
  (remaining R.graph (P.whenAt i).rest).Adj (R.childAt u) (R.childAt v)

theorem source_out (i : I) : R.childAt (P.source i) ∉ (P.whenAt i).rest :=
  fun h => disjoint_left.mp (P.whenAt i).disjoint_ends (P.starts i) h

theorem later {i j : I} (ht : (P.whenAt j).live.card ≤ (P.whenAt i).live.card)
    (hn : P.whenAt i ≠ P.whenAt j) : P.restEdge i (P.source j) (P.target j) := by
  have h := q.order _ (P.scheduled i) _ (P.scheduled j) hn
  have hs : (P.whenAt j).live ⊆ (P.whenAt i).rest := by
    refine h.resolve_right fun he => ?_
    exact (((card_le_card he).trans_lt (card_lt_card
      (Step.rest_strict (q.selected _ (P.scheduled j)).toAvailable))).not_ge ht)
  exact ⟨R.mem_fullEdges.mp (P.edge j),
    hs (Step.ends_sub (q.selected _ (P.scheduled j)).toAvailable (P.starts j)),
    hs ((P.whenAt j).rest_sub (P.ends j))⟩

theorem base (B : q.BlockTrees) (i : I) {u v : Fin R.children.card}
    (he : s(u,v) ∈ q.liftEdges B.all) : P.restEdge i u v := by
  have h (w) (hw : w ∈ s(u,v)) : R.childAt w ∈ (P.whenAt i).rest := by
    obtain ⟨e,_,hh⟩ := mem_image.mp he
    rw [← hh] at hw
    obtain ⟨a,_,ha⟩ := Sym2.mem_map.mp hw
    rw [← ha,q.reinsert_eq]
    exact q.after _ (P.scheduled i) (q.U_mem a)
  exact ⟨R.mem_fullEdges.mp (q.lift_sub B.sub he),h u (Sym2.mem_mk_left ..),
    h v (Sym2.mem_mk_right ..)⟩

/-- A cut separating a chosen contact from its destination. -/
def side (i : I) (u : Fin R.children.card) : Prop :=
  if P.extra i then R.childAt u ∈ cluster R.graph (P.whenAt i).rest (R.childAt (P.target i))
  else u = P.source i

theorem side_ne (i : I) : ¬ (P.side i (P.source i) ↔ P.side i (P.target i)) := by
  rw [side,side]
  split
  · intro hh
    exact P.source_out i (mem_cluster.mp (hh.mpr (cluster_self _ (P.ends i)))).1
  · intro hh
    exact P.source_out i ((hh.mp rfl) ▸ P.ends i)

theorem rest_side (i : I) {u v : Fin R.children.card} (h : P.restEdge i u v) :
    P.side i u ↔ P.side i v := by
  rw [side,side]
  split
  · rw [mem_cluster,mem_cluster]
    exact ⟨fun hu => ⟨h.2.2,hu.2.trans h.reachable⟩,
      fun hv => ⟨h.2.1,hv.2.trans h.reachable.symm⟩⟩
  · exact iff_of_false (fun he => P.source_out i (he ▸ h.2.1))
      (fun he => P.source_out i (he ▸ h.2.2))

theorem same_side (i j : I) (hne : i ≠ j) (h : P.whenAt i = P.whenAt j)
    (hx : ¬ P.extra i → ¬ P.extra j) :
    P.side i (P.source j) ↔ P.side i (P.target j) := by
  rw [side,side]
  split
  next hi =>
    refine iff_of_false (fun he => P.source_out j ?_)
      (fun he => hne (P.separate i j hi h he))
    rw [← h]
    exact (mem_cluster.mp he).1
  next hi =>
    refine iff_of_false (fun he => hne (P.regular i j hi (hx hi) h he.symm)) ?_
    intro he
    apply P.source_out i
    rw [← he,h]
    exact P.ends j

theorem earliest (S : Finset I) (hn : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S.erase i, P.side i (P.source j) ↔ P.side i (P.target j) := by
  obtain ⟨k,hk,hm⟩ := S.exists_max_image (fun i => (P.whenAt i).live.card) hn
  have choose : ∃ i ∈ S, P.whenAt i = P.whenAt k ∧
      (¬ P.extra i → ∀ j ∈ S, P.whenAt i = P.whenAt j → ¬ P.extra j) := by
    by_cases he : ∃ i ∈ S, P.whenAt i = P.whenAt k ∧ P.extra i
    · obtain ⟨i,hi,hi',hx⟩ := he
      exact ⟨i,hi,hi',fun h => (h hx).elim⟩
    exact ⟨k,hk,rfl,fun _ j hj hh hex => he ⟨j,hj,hh.symm,hex⟩⟩
  obtain ⟨i,hi,hik,hx⟩ := choose
  refine ⟨i,hi,fun j hj => ?_⟩
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  by_cases hh : P.whenAt i = P.whenAt j
  · exact P.same_side i j hne.symm hh (fun h => hx h j hj hh)
  exact P.rest_side _ (P.later (by rw [hik]; exact hm j hj) hh)

end TimedContacts
end Reservations.Bands.Region.Schedule
