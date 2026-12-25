import Reservations.PathCoreTests
import Reservations.SoftTodayTriangle

/-!
# Where the shared predecessor lies

Every triangle of testable witnesses has a predecessor edge. Otherwise
each witness sees the other two in its successor branch. Pick a crossing
edge of the first witness's two branches. Chord separation would force
both of the other witnesses to separate it from the first, although each
can be avoided when reaching the other. This gives the required
geometric role directly on the tree, without embedding the block.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph Paths.Coupling
set_option maxHeartbeats 2900000
set_option maxRecDepth 7000
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V}
  {W J : Finset V} {p t : V → V} {i j k u v : V}

namespace Candidates

theorem adj_later (a : Candidates G H J W p t) (hi : i ∈ W) (hc : connectedOn H J) :
    H.Adj i (t i) := by
  have b := a.interior _ hi
  obtain ⟨v,hv,he,hr⟩ := neighbor_of_reachable H J b.right.1
    (hc _ (mem_erase.mp b.right.1).2 _ b.inside)
  rcases b.limited _ (mem_erase.mp hv).2 he with e|e
  · rw [e] at hr
    exact (b.separated hr.symm).elim
  rwa [e] at he

theorem adj_before (a : Candidates G H J W p t) (hi : i ∈ W) (hc : connectedOn H J) :
    H.Adj i (p i) := by
  have b := (a.interior _ hi).flip
  obtain ⟨v,hv,he,hr⟩ := neighbor_of_reachable H J b.right.1
    (hc _ (mem_erase.mp b.right.1).2 _ b.inside)
  rcases b.limited _ (mem_erase.mp hv).2 he with e|e
  · rw [e] at hr
    exact (b.separated hr.symm).elim
  rwa [e] at he

theorem right_reach (a : Candidates G H J W p t)
    (hi : i ∈ W) (hj : j ∈ W) (hk : k ∈ W)
    (ij : G.Adj i j) (ik : G.Adj i k) (nj : j ≠ p i) (nk : k ≠ p i) :
    (remaining H (J.erase i)).Reachable j k :=
  (a.direction _ hi _ (a.sub hj) ij nj).symm.trans (a.direction _ hi _ (a.sub hk) ik nk)

theorem no_inward_pair (a : Candidates G H J W p t) (hi : i ∈ W) (hj : j ∈ W) (hk : k ∈ W)
    (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (ey : (remaining H (J.erase i)).Reachable j k)
    (ez : (remaining H (J.erase j)).Reachable i k)
    (off : i ≠ p j) : j ≠ t i := by
  intro eq
  have b := a.interior _ hi
  obtain ⟨y,hy,hiy,ry⟩ := neighbor_of_reachable H (J.erase j)
    (mem_erase.mpr ⟨ik.ne.symm,mem_erase.mpr ⟨jk.ne.symm,a.sub hk⟩⟩) ez.symm
  have yn : y ≠ j := (mem_erase.mp (mem_erase.mp hy).2).1
  have yj := (mem_erase.mp (mem_erase.mp hy).2).2
  have yp := (b.limited y yj hiy).resolve_right (fun hh => yn (hh.trans eq.symm))
  rw [yp] at ry
  rw [eq] at ey
  exact b.separated ((ry.symm.mono (remaining_mono _ (erase_subset_erase _ (erase_subset _ _)))).trans
    ey.symm)

theorem crossing (a : Candidates G H J W p t) (b : Biconnected G J) (hi : i ∈ W) :
    ∃ u ∈ J.erase i, ∃ v ∈ J.erase i, G.Adj u v ∧
      (remaining H (J.erase i)).Reachable (p i) u ∧
      ¬(remaining H (J.erase i)).Reachable (p i) v := by
  have c := a.interior _ hi
  let r := (remaining H (J.erase i)).Reachable (p i)
  have nr : r (p i) ≠ r (t i) := fun h => c.separated (Eq.mp h (.refl _))
  obtain ⟨u,hu,v,hv,he,ne⟩ := broken_edge (b.erase i c.inside) c.flip.right.1 c.right.1 nr
  by_cases h : r u
  · exact ⟨u,hu,v,hv,he,h,fun h' => ne (propext (iff_of_true h h'))⟩
  exact ⟨v,hv,u,hu,he.symm,by_contra fun h' => ne (propext (iff_of_false h h')),h⟩

theorem must_hit (a : Candidates G H J W p t) (b : Biconnected G J) (le : H ≤ G)
    (hi : i ∈ W) (hj : j ∈ W) (ij : G.Adj i j) (nj : j ≠ p i) (nt : j ≠ t i)
    (hu : u ∈ J.erase i) (hv : v ∈ J.erase i) (uv : G.Adj u v)
    (pu : (remaining H (J.erase i)).Reachable (p i) u)
    (pv : ¬(remaining H (J.erase i)).Reachable (p i) v)
    (vn : v ≠ j) (rv : (remaining H (J.erase j)).Reachable v i) : False := by
  have c := a.interior _ hi
  have hsep := chord_separates b c.inside c.full (a.sub hj) ij
    (by rw [c.full,mem_insert,mem_singleton];exact not_or.mpr ⟨nj,nt⟩)
  let C := cluster H (J.erase i) (p i)
  have sub : C ⊆ (J.erase i).erase j := by
    intro z hz
    obtain ⟨hm,hr⟩ := mem_cluster.mp hz
    refine mem_erase.mpr ⟨?_,hm⟩
    intro eq
    rw [eq] at hr
    exact c.separated (hr.trans (a.direction _ hi _ (a.sub hj) ij nj).symm)
  obtain ⟨z,hz,iz,rz⟩ := neighbor_of_reachable H (J.erase j)
    (mem_erase.mpr ⟨(mem_erase.mp hv).1,mem_erase.mpr ⟨vn,(mem_erase.mp hv).2⟩⟩) rv
  rw [erase_right_comm] at hz rz
  have zt := (c.limited _ (mem_erase.mp (mem_erase.mp hz).2).2 iz).resolve_left
    (fun eq => pv ((eq ▸ rz.symm : (remaining H ((J.erase i).erase j)).Reachable (p i) v).mono
      (remaining_mono _ (erase_subset _ _))))
  rw [zt] at rz
  have cu : u ∈ C := mem_cluster.mpr ⟨hu,pu⟩
  have adj : (remaining G ((J.erase i).erase j)).Adj u v :=
    ⟨uv,sub cu,mem_erase.mpr ⟨vn,hv⟩⟩
  apply hsep
  have pa := cluster_connected H c.flip.right.1 _ (cluster_self H c.flip.right.1) _ cu
  exact (pa.mono ((remaining_le le _).trans (remaining_mono G sub))).trans
    (adj.reachable.trans (rz.mono (remaining_le le _)))

theorem one_side (hc : connectedOn H J) (hi : i ∈ J) (hv : v ∈ J)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ji : (remaining H (J.erase k)).Reachable j i)
    (ki : (remaining H (J.erase j)).Reachable k i) :
    (v ≠ j ∧ (remaining H (J.erase j)).Reachable v i) ∨
    (v ≠ k ∧ (remaining H (J.erase k)).Reachable v i) := by
  let M := fun z r => z ≠ r ∧ (remaining H (J.erase r)).Reachable z i
  refine propagate_reachable (hc i hi v hv) (fun w => M w j ∨ M w k) (.inl ⟨ij,.refl _⟩) ?_
  intro a b h e
  by_cases bj : b = j
  · subst b; exact .inr ⟨jk,ji⟩
  by_cases bk : b = k
  · subst b; exact .inl ⟨jk.symm,ki⟩
  have step {r} (h : M a r) (ne : b ≠ r) : M b r :=
    ⟨ne,(Adj.reachable (show (remaining H (J.erase r)).Adj b a from
      ⟨e.1.symm,mem_erase.mpr ⟨ne,e.2.2⟩,mem_erase.mpr ⟨h.1,e.2.1⟩⟩)).trans h.2⟩
  exact h.imp (fun h => step h bj) (fun h => step h bk)

theorem triangle_role (a : Candidates G H J W p t) (b : Biconnected G J) (le : H ≤ G)
    (hc : connectedOn H J) (hi : i ∈ W) (hj : j ∈ W) (hk : k ∈ W)
    (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k) :
    i = p j ∨ j = p i ∨ k = p j ∨ j = p k ∨ i = p k ∨ k = p i := by
  by_contra! h
  obtain ⟨nij,nji,nkj,njk,nik,nki⟩ := h
  have ri := a.right_reach hi hj hk ij ik nji nki
  have rj := a.right_reach hj hi hk ij.symm jk nij nkj
  have rk := a.right_reach hk hi hj ik.symm jk.symm nik njk
  have jn := a.no_inward_pair hi hj hk ij ik jk ri rj nij
  have kn := a.no_inward_pair hi hk hj ik ij jk.symm ri.symm rk nik
  obtain ⟨u,hu,v,hv,uv,pu,pv⟩ := a.crossing b hi
  rcases one_side hc (a.sub hi) (mem_erase.mp hv).2 ij.ne ik.ne jk.ne rk.symm rj.symm with r|r
  · exact a.must_hit b le hi hj ij nji jn hu hv uv pu pv r.1 r.2
  exact a.must_hit b le hi hk ik nki kn hu hv uv pu pv r.1 r.2

end Candidates
end Reservations.Bands.Residual
#print axioms Reservations.Bands.Residual.Candidates.triangle_role
