import Reservations.PathBypassWitness

/-!
# Section 6.3, shortest bypass inside the original block

Minimize the number of vertices of a connected tree set supporting
a crossing edge of G. A crossing edge inside the minimizing segment
must use both extreme vertices. The argument works directly with
induced connectivity, without numbering the path.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 3800000
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {J B : Finset V} {u a b w : V}

theorem Segment.erase_left (s : Segment H B a b) (ne : a ≠ b) :
    connectedOn H (B.erase a) := by
  have hb := mem_erase.mpr ⟨ne.symm,s.right⟩
  obtain ⟨z,hz,ha,hr⟩ := neighbor_of_reachable H B hb (s.connected b s.right a s.left)
  have go (x) (hx : x ∈ B.erase a) : (remaining H (B.erase a)).Reachable b x := by
    by_contra hn
    let C := cluster H (B.erase a) b
    have hs : C ⊆ B.erase x := fun y hy => mem_erase.mpr
      ⟨fun h => hn (h ▸ (mem_cluster.mp hy).2),(mem_erase.mp (mem_cluster.mp hy).1).2⟩
    have hm : z ∈ C := mem_cluster.mpr ⟨hz,hr⟩
    have he : (remaining H (B.erase x)).Adj a z :=
      ⟨ha,mem_erase.mpr ⟨(mem_erase.mp hx).1.symm,s.left⟩,hs hm⟩
    exact ((s.interior _ (mem_erase.mp hx).2).resolve_right ne) (he.reachable.trans
      ((cluster_connected _ hb _ hm _ (cluster_self _ hb)).mono (remaining_mono _ hs)))
  exact fun _ hx _ hy => (go _ hx).symm.trans (go _ hy)

theorem Segment.erase_right (s : Segment H B a b) (ne : a ≠ b) :
    connectedOn H (B.erase b) := by
  have r : Segment H B b a := ⟨s.right,s.left,s.connected,
    fun x hx => .inl fun h => ((s.interior _ hx).resolve_right ne) h.symm⟩
  exact r.erase_left ne.symm

def Bridgeable (G H : SimpleGraph V) (J : Finset V) (u : V) (B : Finset V) :=
  connectedOn H B ∧ ∃ a ∈ B.erase u, ∃ b ∈ B.erase u,
    G.Adj a b ∧ ¬(remaining H (J.erase u)).Reachable a b

structure Shortest (G H : SimpleGraph V) (J : Finset V) (u : V) where
  a : V
  b : V
  left : a ∈ J.erase u
  right : b ∈ J.erase u
  link : G.Adj a b
  split : ¬(remaining H (J.erase u)).Reachable a b
  path : Finset V
  sub : path ⊆ J
  center : u ∈ path
  seg : Segment H path a b
  shortest : ∀ B ⊆ J, Bridgeable G H J u B → path.card ≤ B.card

theorem shortest_exists (hc : connectedOn H J)
    (ha : a ∈ J.erase u) (hb : b ∈ J.erase u) (he : G.Adj a b)
    (hn : ¬(remaining H (J.erase u)).Reachable a b) : Nonempty (Shortest G H J u) := by
  let S := J.powerset.filter (Bridgeable G H J u)
  have hJ : J ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hc,a,ha,b,hb,he,hn⟩
  obtain ⟨C,hC,hmin⟩ := S.exists_min_image card ⟨_,hJ⟩
  obtain ⟨hs,hr,X,hx,Y,hy,hxy,hsep⟩ := mem_filter.mp hC
  have sub := mem_powerset.mp hs
  obtain ⟨hxu,hx⟩ := mem_erase.mp hx
  obtain ⟨hyu,hy⟩ := mem_erase.mp hy
  have hi : u ∈ C := by_contra fun h => hsep
    ((hr X hx Y hy).mono (remaining_mono _ (subset_erase.mpr ⟨sub,h⟩)))
  obtain ⟨D,hD,sg⟩ := segment_of_reachable hx hy (hr X hx Y hy)
  have hm : D ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (hD.trans sub),sg.connected,
    X,mem_erase.mpr ⟨hxu,sg.left⟩,Y,mem_erase.mpr ⟨hyu,sg.right⟩,hxy,hsep⟩
  obtain rfl := eq_of_subset_of_card_le hD (hmin _ hm)
  exact ⟨X,Y,mem_erase.mpr ⟨hxu,sub hx⟩,mem_erase.mpr ⟨hyu,sub hy⟩,hxy,hsep,
    D,sub,hi,sg,fun _ hs hb => hmin _ (mem_filter.mpr ⟨mem_powerset.mpr hs,hb⟩)⟩

namespace Shortest
variable (s : Shortest G H J u)

theorem avoid_cross (hw : w ∈ s.path.erase u) (hwa : w ≠ s.a) (hwb : w ≠ s.b)
    {z} (hz : z ∈ s.path.erase u) (he : G.Adj w z) :
    (remaining H (J.erase u)).Reachable w z := by
  by_contra hn
  have bad (x) (hx : x ∈ s.path) (hwx : w ≠ x) (hzx : z ≠ x)
      (hc : connectedOn H (s.path.erase x)) : False := by
    have hh : Bridgeable G H J u (s.path.erase x) :=
      ⟨hc,w,mem_erase.mpr ⟨(mem_erase.mp hw).1,mem_erase.mpr ⟨hwx,(mem_erase.mp hw).2⟩⟩,
        z,mem_erase.mpr ⟨(mem_erase.mp hz).1,mem_erase.mpr ⟨hzx,(mem_erase.mp hz).2⟩⟩,he,hn⟩
    exact (card_lt_card (erase_ssubset hx)).not_ge (s.shortest _
      ((erase_subset _ _).trans s.sub) hh)
  by_cases hza : z = s.a
  · exact bad _ s.seg.right hwb (hza ▸ s.link.ne) (s.seg.erase_right s.link.ne)
  exact bad _ s.seg.left hwa hza (s.seg.erase_left s.link.ne)

end Shortest
end Reservations.Bands.Residual
#print axioms Reservations.Bands.Residual.Shortest.avoid_cross
