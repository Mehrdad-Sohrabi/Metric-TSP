import Reservations.PathConfinement

/-!
# Conflicts at vertices of core degree two

Keep any subset W of a two-connected block. Suppose no adjacent pair
in W separates the rest of W in the block. An edge u v induced by W
need not be a core edge. If it is not, map it at u to a core neighbour
in a component cut off by v in the graph with u deleted. That component
contains no other vertex of W. These witnesses are disjoint at u.
-/

noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 1500000
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {W J : Finset V} {u v z w : V}

def Joint (G : SimpleGraph V) (J W : Finset V) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, G.Adj u v →
    ∀ a ∈ (W.erase u).erase v, ∀ b ∈ (W.erase u).erase v,
    (remaining G ((J.erase u).erase v)).Reachable a b

def OutsideAt (G : SimpleGraph V) (J W : Finset V) (u v z : V) : Prop :=
  z = v ∨ (z ∈ (J.erase u).erase v ∧
    ∀ a ∈ (W.erase u).erase v, ¬(remaining G ((J.erase u).erase v)).Reachable z a)

namespace Biconnected
variable (h : Biconnected G J)
include h

theorem hidden_neighbor (hw : W ⊆ J) (hj : Joint G J W)
    (hu : u ∈ W) (hv : v ∈ W) (he : G.Adj u v) :
    ∃ z ∈ usable G J u, OutsideAt G J W u v z := by
  by_cases hc : connectedOn G ((J.erase u).erase v)
  · exact ⟨v,mem_usable.mpr ⟨hw hv,he,hc⟩,.inl rfl⟩
  let A := (J.erase u).erase v
  have hh : ∃ y ∈ A, ∀ a ∈ (W.erase u).erase v, ¬(remaining G A).Reachable y a := by
    by_contra! bad
    apply hc
    intro a ha b hb
    obtain ⟨i,hi,hi'⟩ := bad a ha
    obtain ⟨j,hj',hj''⟩ := bad b hb
    exact hi'.trans ((hj _ hu _ hv he _ hi _ hj').trans hj''.symm)
  obtain ⟨y,hy,hfree⟩ := hh
  obtain ⟨a,ha,hadj,hr⟩ := h.core_biconnected.touch (hw hu) (hw hv) he.ne hy
  refine ⟨a,mem_usable.mpr ⟨(mem_erase.mp (mem_erase.mp ha).2).2,hadj⟩,.inr ⟨ha,?_⟩⟩
  exact fun b hb hb' => hfree b hb ((hr.mono (remaining_le core_le A)).trans hb')

theorem hidden_unique (hw : W ⊆ J)
    (hu : u ∈ W) (hv : v ∈ W) (hw' : w ∈ W) (he : G.Adj u v) (he' : G.Adj u w)
    (hvz : OutsideAt G J W u v z) (hwz : OutsideAt G J W u w z) :
    v = w := by
  by_contra ne
  have hvm : v ∈ (W.erase u).erase w := mem_erase.mpr ⟨ne,mem_erase.mpr ⟨he.ne.symm,hv⟩⟩
  have hwm : w ∈ (W.erase u).erase v := mem_erase.mpr ⟨Ne.symm ne,mem_erase.mpr ⟨he'.ne.symm,hw'⟩⟩
  rcases hvz with rfl|⟨hz,hz'⟩
  · exact hwz.elim ne (fun h => h.2 _ hvm (.refl _))
  rcases hwz with rfl|⟨_,hz''⟩
  · exact hz' _ hwm (.refl _)
  obtain ⟨a,ha,hva,hza⟩ := h.touch (hw hv) (hw hu) he.ne.symm
    (show z ∈ (J.erase v).erase u from by rw [erase_right_comm]; exact hz)
  rw [erase_right_comm] at ha hza
  let A := (J.erase u).erase v
  let B := (J.erase u).erase w
  have hs : cluster G A z ⊆ B := by
    intro i hi
    obtain ⟨hm,hr⟩ := mem_cluster.mp hi
    exact mem_erase.mpr ⟨fun e => hz' _ hwm (e ▸ hr),(mem_erase.mp hm).2⟩
  have hca : a ∈ cluster G A z := mem_cluster.mpr ⟨ha,hza⟩
  have ha' : (remaining G B).Adj a v :=
    ⟨hva.symm,hs hca,erase_subset_erase _ (erase_subset_erase _ hw) hvm⟩
  exact hz'' v hvm (((cluster_connected G hz z (cluster_self G hz) a hca).mono
    (remaining_mono _ hs)).trans ha'.reachable)

theorem neighbors_card (hw : W ⊆ J) (hj : Joint G J W) (hu : u ∈ W) :
    (W.filter (G.Adj u)).card ≤ (usable G J u).card := by
  have pick : ∀ v ∈ W.filter (G.Adj u), ∃ z ∈ usable G J u, OutsideAt G J W u v z :=
    fun _ hv => h.hidden_neighbor hw hj hu (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have : Nonempty V := ⟨u⟩
  choose! f hf using pick
  refine card_le_card_of_injOn f (fun v hv => (hf _ hv).1) ?_
  intro v hv w hm eq
  exact h.hidden_unique hw hu (mem_filter.mp hv).1 (mem_filter.mp hm).1
    (mem_filter.mp hv).2 (mem_filter.mp hm).2 (eq ▸ (hf v hv).2) (hf w hm).2

end Biconnected
end Reservations.Bands.Residual
