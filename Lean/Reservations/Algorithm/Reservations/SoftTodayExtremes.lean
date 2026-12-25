import Reservations.SoftTodayLeaf
import Reservations.PathBlockLabels
import Reservations.PathCoreForest
import Reservations.PathPriority
import Reservations.PathTrialEdges

/-!
# Extreme terminals in a spanning heavy tree

Fix a root terminal. A different terminal maximizing the component of
the root after deletion has no further terminal behind it. Hence the
incident ordinary vertex can test toward this extreme when it is marked.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical SimpleGraph RecursiveTSP.Price.Exposure
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    {J T : Finset V} {u w p t : V}

variable {I : Finset V} {U Y Z v : V}

private theorem tip_start {G : SimpleGraph V} (hv : v ∈ cluster G I U) : U ∈ I := by
  obtain ⟨hv,hr⟩ := mem_cluster.mp hv
  exact propagate_reachable hr.symm (· ∈ I) hv (fun _ _ _ h => h.2.2)

private theorem tip_larger {G : SimpleGraph V} (h : connectedOn G J)
    (hy : Y ∈ J) (hz : Z ∈ J) (hv : v ≠ Z)
    (hn : v ∉ cluster G (J.erase Z) Y) :
    cluster G (J.erase Z) Y ⊂ cluster G (J.erase v) Y := by
  let I := cluster G (J.erase Z) Y
  have hY : Y ∈ J.erase v := by
    refine mem_erase.mpr ⟨fun eq => hn ?_,hy⟩
    subst v
    exact cluster_self _ (mem_erase.mpr ⟨hv,hy⟩)
  have hZ := mem_erase.mpr ⟨hv.symm,hz⟩
  have sub : I ⊆ J.erase v :=
    fun K hk => mem_erase.mpr ⟨fun h => hn (h ▸ hk),(mem_erase.mp (mem_cluster.mp hk).1).2⟩
  have embed (K) (hk : K ∈ I) : (remaining G (J.erase v)).Reachable Y K := by
    have hk' := tip_start hk
    exact (cluster_connected G hk' _ (cluster_self _ hk') _ hk).mono (remaining_mono _ sub)
  have hm : Z ∉ I := fun h => (mem_erase.mp (mem_cluster.mp h).1).1 rfl
  refine ⟨fun K hk => mem_cluster.mpr ⟨sub hk,embed K hk⟩,fun h' => hm (h' ?_)⟩
  refine mem_cluster.mpr ⟨hZ,?_⟩
  have hr : Z ∈ I ∨ (remaining G (J.erase v)).Reachable Y Z := by
    refine propagate_reachable (h Y hy Z hz)
      (fun K => K ∈ I ∨ (remaining G (J.erase v)).Reachable Y Z) ?_ ?_
    · by_cases he : Y = Z
      · exact .inr (he ▸ Reachable.refl _)
      exact .inl (cluster_self _ (mem_erase.mpr ⟨he,hy⟩))
    intro A B ha he
    rcases ha with ha|ha
    · by_cases hb : B = Z
      · subst B
        exact .inr ((embed A ha).trans (Adj.reachable (show (remaining G (J.erase v)).Adj A Z from
          ⟨he.1,sub ha,hZ⟩)))
      have hb' := mem_erase.mpr ⟨hb,he.2.2⟩
      exact .inl (mem_cluster.mpr ⟨hb',(mem_cluster.mp ha).2.trans (Adj.reachable
        (show (remaining G (J.erase Z)).Adj A B from ⟨he.1,(mem_cluster.mp ha).1,hb'⟩))⟩)
    exact .inr ha
  exact hr.resolve_left hm

theorem extreme_exists (hc : connectedOn H J) (small : T ⊆ J) (many : 2 ≤ T.card)
    (ht : t ∈ T) : ∃ p ∈ T, p ≠ t ∧
      ∀ y ∈ T, y ≠ p → (remaining H (J.erase p)).Reachable t y := by
  have more : (T.erase t).Nonempty :=
    card_pos.mp (by have := card_erase_add_one ht; omega)
  obtain ⟨p,hp,maxi⟩ := (T.erase t).exists_max_image
    (fun z => (cluster H (J.erase z) t).card) more
  obtain ⟨ne,hp⟩ := mem_erase.mp hp
  refine ⟨p,hp,ne,?_⟩
  intro y hy yp
  by_cases yt : y = t
  · exact yt ▸ Reachable.refl _
  by_contra h
  have no : y ∉ cluster H (J.erase p) t := fun hm => h (mem_cluster.mp hm).2
  exact (card_lt_card (tip_larger hc (small ht) (small hp) yp no)).not_ge
    (maxi y (mem_erase.mpr ⟨yt,hy⟩))

theorem alone_side (ac : H.IsAcyclic) (adj : H.Adj u p)
    (uv : (remaining H (J.erase p)).Reachable u w)
    (pw : (remaining H (J.erase u)).Reachable p w)
    (hw : w ∈ J.erase u) (wp : w ≠ p) : False := by
  obtain ⟨z,hz,edge,path⟩ := neighbor_of_reachable H (J.erase u)
    (mem_erase.mpr ⟨wp,hw⟩) pw.symm
  have ne := (mem_erase.mp (mem_erase.mp hz).2).1
  exact forest_split ac adj.symm edge ne.symm (uv.trans
    (path.mono (remaining_mono _ (erase_subset_erase _ (erase_subset _ _)))))

end Reservations.Bands.Residual
#print axioms Reservations.Bands.Residual.extreme_exists
