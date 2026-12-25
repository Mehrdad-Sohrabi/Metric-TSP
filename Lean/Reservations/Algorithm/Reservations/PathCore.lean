import Reservations.PathBlocks

/-!
# Nonseparating edges of a cyclic block
Deleting a chord preserves biconnectivity. After deleting a third
vertex, one component separated by the chord ends still avoids the
third vertex and supplies a bypass. Iterating gives the two-connected
subgraph F consisting of all usable adjacencies.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 1350000

variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} {u v w : V} {J A : Finset V}

omit [DecidableEq V] in
theorem remaining_le (h : H ≤ G) (A : Finset V) : remaining H A ≤ remaining G A :=
  fun _ _ hh => ⟨h hh.1,hh.2⟩

theorem connected_mono (h : H ≤ G) (hh : connectedOn H A) : connectedOn G A :=
  fun _ ha _ hb => (hh _ ha _ hb).mono (remaining_le h A)

theorem avoid (h : ¬ connectedOn G A) (w : V) :
    ∃ z ∈ A, w ∉ cluster G A z := by
  by_contra hn
  apply h
  intro a ha b hb
  have ha' : w ∈ cluster G A a := by_contra fun h => hn ⟨a,ha,h⟩
  have hb' : w ∈ cluster G A b := by_contra fun h => hn ⟨b,hb,h⟩
  exact (mem_cluster.mp ha').2.trans (mem_cluster.mp hb').2.symm

theorem remove_connected (h : connectedOn G A)
    (bypass : u ∈ A → v ∈ A →
      (remaining (G.deleteEdges {s(u,v)}) A).Reachable u v) :
    connectedOn (G.deleteEdges {s(u,v)}) A := by
  intro a ha b hb
  let M := remaining (G.deleteEdges {s(u,v)}) A
  refine propagate_reachable (h a ha b hb) (M.Reachable a) (.refl _) ?_
  intro i j hi hij
  apply hi.trans
  by_cases he : s(i,j) = s(u,v)
  · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bypass hij.2.1 hij.2.2
    · exact (bypass hij.2.2 hij.2.1).symm
  exact Adj.reachable (show M.Adj i j from
    ⟨deleteEdges_adj.mpr ⟨hij.1,he⟩,hij.2⟩)

namespace Biconnected
variable (h : Biconnected G J)
include h

theorem bypass (hu : u ∈ J) (hv : v ∈ J) (hne : u ≠ v)
    (hs : ¬connectedOn G ((J.erase u).erase v)) (w : V) (hwu : u ≠ w) (hwv : v ≠ w) :
    (remaining (G.deleteEdges {s(u,v)}) (J.erase w)).Reachable u v := by
  let A := (J.erase u).erase v
  obtain ⟨z,hz,hw⟩ := avoid hs w
  let C := cluster G A z
  have hC (a : V) (ha : a ∈ C) : a ≠ u ∧ a ≠ v ∧ a ∈ J.erase w := by
    obtain ⟨hv,ha'⟩ := mem_erase.mp (mem_cluster.mp ha).1
    obtain ⟨hu,ha'⟩ := mem_erase.mp ha'
    exact ⟨hu,hv,mem_erase.mpr ⟨fun he => hw (he ▸ ha),ha'⟩⟩
  obtain ⟨r,hr,hur,hzr⟩ := h.touch hu hv hne hz
  rw [erase_right_comm] at hz
  obtain ⟨s',hs',hvs,hzs⟩ := h.touch hv hu hne.symm hz
  rw [erase_right_comm] at hs' hzs
  have hr' : r ∈ C := mem_cluster.mpr ⟨hr,hzr⟩
  have hs'' : s' ∈ C := mem_cluster.mpr ⟨hs',hzs⟩
  let M := remaining (G.deleteEdges {s(u,v)}) (J.erase w)
  have hm : remaining G C ≤ M := by
    intro a b hab
    refine ⟨deleteEdges_adj.mpr ⟨hab.1,?_⟩,(hC _ hab.2.1).2.2,(hC _ hab.2.2).2.2⟩
    intro he
    exact (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he)).elim
      (fun h' => (hC _ hab.2.1).1 h'.1) (fun h' => (hC _ hab.2.1).2.1 h'.1)
  have h1 : M.Adj u r := by
    refine ⟨deleteEdges_adj.mpr ⟨hur,?_⟩,mem_erase.mpr ⟨hwu,hu⟩,(hC _ hr').2.2⟩
    intro he
    exact (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he)).elim
      (fun h' => (hC _ hr').2.1 h'.2) (fun h' => hne h'.1)
  have h2 : M.Adj v s' := by
    refine ⟨deleteEdges_adj.mpr ⟨hvs,?_⟩,mem_erase.mpr ⟨hwv,hv⟩,(hC _ hs'').2.2⟩
    intro he
    exact (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he)).elim
      (fun h' => hne h'.1.symm) (fun h' => (hC _ hs'').1 h'.2)
  rw [erase_right_comm] at hz
  exact h1.reachable.trans (((cluster_connected G hz _ hr' _ hs'').mono hm).trans h2.reachable.symm)

theorem remove (hu : u ∈ J) (hv : v ∈ J) (hne : u ≠ v)
    (hs : ¬connectedOn G ((J.erase u).erase v)) :
    Biconnected (G.deleteEdges {s(u,v)}) J := by
  refine ⟨h.size,remove_connected h.connected ?_,?_⟩
  · intro _ _
    obtain ⟨w,hw⟩ := h.third hu hv hne
    exact (h.bypass hu hv hne hs w (mem_erase.mp (mem_erase.mp hw).2).1.symm
      (mem_erase.mp hw).1.symm).mono (remaining_mono _ (erase_subset w J))
  · intro w hw
    apply remove_connected (h.erase w hw)
    intro hu' hv'
    exact h.bypass hu hv hne hs w (mem_erase.mp hu').1 (mem_erase.mp hv').1

theorem eliminate (D : Finset (V × V)) (hd : ∀ e ∈ D,
    e.1 ∈ J ∧ e.2 ∈ J ∧ G.Adj e.1 e.2 ∧ ¬ connectedOn G ((J.erase e.1).erase e.2)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ Biconnected H J ∧ ∀ e ∈ D, ¬ H.Adj e.1 e.2 := by
  induction D using Finset.induction_on with
  | empty => exact ⟨G,le_rfl,h,by simp⟩
  | insert a D ha ih =>
    obtain ⟨H,hle,hH,h'⟩ := ih (fun e he => hd e (mem_insert_of_mem he))
    obtain ⟨hu,hv,he,hs⟩ := hd a (mem_insert_self _ _)
    have hr := hH.remove hu hv he.ne (fun h => hs (connected_mono hle h))
    refine ⟨_,fun _ _ h => hle (deleteEdges_adj.mp h).1,hr,?_⟩
    intro e he hh
    obtain ⟨hh,hne⟩ := deleteEdges_adj.mp hh
    rcases mem_insert.mp he with rfl|he
    · exact hne rfl
    · exact h' e he hh

end Biconnected

def core (G : SimpleGraph V) (J : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ connectedOn G ((J.erase u).erase v)
  symm := ⟨fun _ _ h => ⟨h.1.symm,by rw [erase_right_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem core_le : core G J ≤ G := fun _ _ h => h.1

theorem Biconnected.core_biconnected (h : Biconnected G J) : Biconnected (core G J) J := by
  let D := (J ×ˢ J).filter (fun e => G.Adj e.1 e.2 ∧ ¬connectedOn G ((J.erase e.1).erase e.2))
  have hd : ∀ e ∈ D, e.1 ∈ J ∧ e.2 ∈ J ∧ G.Adj e.1 e.2 ∧
      ¬connectedOn G ((J.erase e.1).erase e.2) := by
    intro e he
    obtain ⟨hp,h'⟩ := mem_filter.mp he
    exact ⟨(mem_product.mp hp).1,(mem_product.mp hp).2,h'⟩
  obtain ⟨H,hle,hH,hno⟩ := h.eliminate D hd
  have transfer {A} (hs : A ⊆ J) (hc : connectedOn H A) : connectedOn (core G J) A := by
    intro u hu v hv
    apply (hc u hu v hv).mono
    intro a b hab
    refine ⟨⟨hle hab.1,?_⟩,hab.2⟩
    by_contra hn
    exact hno (a,b) (mem_filter.mpr ⟨mem_product.mpr ⟨hs hab.2.1,hs hab.2.2⟩,hle hab.1,hn⟩) hab.1
  exact ⟨h.size,transfer Subset.rfl hH.connected,fun _ hu => transfer (erase_subset _ _) (hH.erase _ hu)⟩

end Reservations.Bands.Residual
