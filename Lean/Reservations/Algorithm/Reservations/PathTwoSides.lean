import Reservations.PathDetour

/-!
# Which end can test a retained edge?

At two consecutive interior vertices of a tree one of the two ends
can test the edge. If u cannot, a chord of u landing beyond v forces
all the other neighbours of v onto v's own side. This uses only
separation by the chord, without a plane drawing or a path order.
-/

noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 1700000
variable {V Y : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {B J W : Finset V} {u v w p q s t : V} {f : V → Y}

structure Interior (G H : SimpleGraph V) (J : Finset V) (w p q : V) : Prop where
  inside : w ∈ J
  full : usable G J w = {p,q}
  different : p ≠ q
  limited : ∀ a ∈ J, H.Adj w a → a = p ∨ a = q
  separated : ¬(remaining H (J.erase w)).Reachable p q

def Testable (G H : SimpleGraph V) (J : Finset V) (w p q : V) :=
  ∀ v ∈ J, G.Adj w v → v ≠ p → (remaining H (J.erase w)).Reachable q v

namespace Interior
variable (a : Interior G H J w p q)
include a

theorem flip : Interior G H J w q p :=
  ⟨a.inside,a.full.trans (pair_comm _ _),a.different.symm,
    fun v hv e => (a.limited v hv e).symm,fun h => a.separated h.symm⟩

theorem right : q ∈ J.erase w ∧ G.Adj w q := by
  have hq : q ∈ usable G J w := by rw [a.full]; simp
  have h := mem_usable.mp hq
  exact ⟨mem_erase.mpr ⟨h.2.1.ne.symm,h.1⟩,h.2.1⟩

theorem either (hc : connectedOn H J) (hv : v ∈ J.erase w) :
    (remaining H (J.erase w)).Reachable p v ∨ (remaining H (J.erase w)).Reachable q v := by
  obtain ⟨z,hz,he,hr⟩ := neighbor_of_reachable H J hv
    (hc _ (mem_erase.mp hv).2 w a.inside)
  rcases a.limited z (mem_erase.mp hz).2 he with rfl|rfl
  · exact .inl hr.symm
  exact .inr hr.symm

theorem chord (hc : connectedOn H J) (bad : ¬ Testable G H J w p q) :
    ∃ v ∈ J, G.Adj w v ∧ v ∉ usable G J w ∧
      (remaining H (J.erase w)).Reachable p v := by
  unfold Testable at bad
  push Not at bad
  obtain ⟨v,hv,he,hp,hq⟩ := bad
  refine ⟨v,hv,he,?_,(a.either hc (mem_erase.mpr ⟨he.ne.symm,hv⟩)).resolve_right hq⟩
  rw [a.full,mem_insert,mem_singleton]
  exact not_or.mpr ⟨hp,fun e => hq (e ▸ (.refl _))⟩

theorem exclusion (hb : Biconnected G J) (le : H ≤ G)
    (hc : connectedOn H J) (bad : ¬ Testable G H J w p q)
    (hv : v ∈ J.erase w) (he : G.Adj p v) :
    ¬(remaining H (J.erase w)).Reachable q v := by
  obtain ⟨t,ht,he',hn,hp⟩ := a.chord hc bad
  have forbid := chord_separates hb a.inside a.full ht he' hn
  let C := cluster H (J.erase w) q
  have hs : C ⊆ (J.erase w).erase t := by
    intro z hz
    obtain ⟨hm,hr⟩ := mem_cluster.mp hz
    exact mem_erase.mpr ⟨fun eq => a.separated (hp.trans (eq ▸ hr.symm)),hm⟩
  intro hr
  have hm : v ∈ C := mem_cluster.mpr ⟨hv,hr⟩
  have mp : p ∈ (J.erase w).erase t :=
    mem_erase.mpr ⟨fun eq => hn (by rw [a.full,← eq]; simp),a.flip.right.1⟩
  have edge : (remaining G ((J.erase w).erase t)).Adj p v := ⟨he,mp,hs hm⟩
  apply forbid
  refine edge.reachable.trans ?_
  exact (cluster_connected H a.right.1 _ hm _ (cluster_self _ a.right.1)).mono
    ((remaining_le le C).trans (remaining_mono G hs))

theorem test_or (b : Interior G H J p w t)
    (hb : Biconnected G J) (le : H ≤ G) (hc : connectedOn H J) :
    Testable G H J w p q ∨ Testable G H J p w t := by
  refine or_iff_not_imp_left.mpr fun h v hv he vw => ?_
  have mem := mem_erase.mpr ⟨vw,hv⟩
  refine (b.either hc (mem_erase.mpr ⟨he.ne.symm,hv⟩)).resolve_left ?_
  intro hr
  obtain ⟨z,hz,hadj,hvz⟩ := neighbor_of_reachable H (J.erase p)
    (mem_erase.mpr ⟨vw,mem_erase.mpr ⟨he.ne.symm,hv⟩⟩) hr.symm
  have hzp := (mem_erase.mp (mem_erase.mp hz).2).1
  have zq := (a.limited _ (mem_erase.mp (mem_erase.mp hz).2).2 hadj).resolve_left hzp
  subst z
  exact a.exclusion hb le hc h mem he
    (hvz.symm.mono (remaining_mono _ (erase_subset_erase _ (erase_subset _ _))))

theorem resolve (test : Testable G H J w p q) (hw : w ∈ W)
    (fail : f w ≠ f q) (ht : t ∈ J) (he : G.Adj w t) (hp : t ≠ p) (hit : f w = f t) :
    Detour G H J W f w p q t :=
  ⟨hw,a.inside,a.full,a.different,a.limited,fail,ht,he,hit,test t ht he hp,a.separated⟩

end Interior
end Reservations.Bands.Residual
