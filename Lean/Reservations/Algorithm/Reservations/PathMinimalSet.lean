import Reservations.PathConfinement

/-!
# Minimal connecting sets

This version uses only induced-subgraph reachability. It lets us prove
connectivity after a number of simultaneous exchanges without ordering
the vertices along a walk.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 1700000
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {A B J : Finset V} {s t u v w p q : V}

structure Segment (H : SimpleGraph V) (B : Finset V) (s t : V) : Prop where
  left : s ∈ B
  right : t ∈ B
  connected : connectedOn H B
  interior : ∀ w ∈ B, ¬(remaining H (B.erase w)).Reachable s t ∨ s = t

omit [DecidableEq V] in
theorem reachable_set (hs : s ∈ A) (ht : t ∈ A) (hr : (remaining H A).Reachable s t) :
    ∃ B ⊆ A, s ∈ B ∧ t ∈ B ∧ connectedOn H B :=
  ⟨cluster H A s,filter_subset _ _,cluster_self _ hs,mem_cluster.mpr ⟨ht,hr⟩,
    cluster_connected _ hs⟩

theorem segment_of_reachable (hs : s ∈ A) (ht : t ∈ A) (hr : (remaining H A).Reachable s t) :
    ∃ B ⊆ A, Segment H B s t := by
  let S := A.powerset.filter fun B => s ∈ B ∧ t ∈ B ∧ connectedOn H B
  obtain ⟨C,hc,h₁,h₂,h₃⟩ := reachable_set hs ht hr
  obtain ⟨B,hb,hmin⟩ := exists_min_image S card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr hc,h₁,h₂,h₃⟩⟩
  obtain ⟨hb,hs,ht,hh⟩ := mem_filter.mp hb
  have hba := mem_powerset.mp hb
  refine ⟨B,hba,hs,ht,hh,?_⟩
  intro w hw
  by_cases eq : s = t
  · exact .inr eq
  left
  intro h
  have hw' : s ∈ B.erase w ∧ t ∈ B.erase w := by
    have hm := propagate_reachable h (fun v => v = s ∨ s ∈ B.erase w ∧ v ∈ B.erase w)
      (.inl rfl) (fun i j hi he =>
        .inr ⟨hi.elim (fun e => e ▸ he.2.1) And.left,he.2.2⟩)
    exact hm.resolve_left (Ne.symm eq)
  obtain ⟨D,hd,h₁,h₂,h₃⟩ := reachable_set hw'.1 hw'.2 h
  exact (not_lt.mpr (hmin D (mem_filter.mpr ⟨mem_powerset.mpr
    (hd.trans ((erase_subset _ _).trans hba)),h₁,h₂,h₃⟩)))
    (card_lt_card (Finset.ssubset_of_subset_of_ssubset hd (erase_ssubset hw)))

namespace Segment

variable (a : Segment H B s t) (ne : s ≠ t)
    (hw : w ∈ B) (hs : s ≠ w) (ht : t ≠ w)
include a ne hw hs ht

theorem split_pair (h2 : ∀ v ∈ B, H.Adj w v → v = p ∨ v = q) :
    p ∈ B ∧ q ∈ B ∧ (∀ v ∈ B.erase w,
      (remaining H (B.erase w)).Reachable v s ∨ (remaining H (B.erase w)).Reachable v t) ∧
      (∀ v ∈ B.erase w, (remaining H (B.erase w)).Reachable v p ∨
        (remaining H (B.erase w)).Reachable v q) := by
  let K := remaining H (B.erase w)
  have get (x : V) (hx : x ∈ B.erase w) : ∃ y ∈ B.erase w,
      K.Reachable x y ∧ (y = p ∨ y = q) := by
    obtain ⟨y,hy,he,hr⟩ := neighbor_of_reachable H B hx
      (a.connected x (mem_erase.mp hx).2 w hw)
    exact ⟨y,hy,hr,h2 _ (mem_erase.mp hy).2 he⟩
  obtain ⟨i,hi,hsi,hip⟩ := get s (mem_erase.mpr ⟨hs,a.left⟩)
  obtain ⟨j,hj,htj,hjp⟩ := get t (mem_erase.mpr ⟨ht,a.right⟩)
  have ij : i ≠ j := by
    rintro rfl
    exact ((a.interior w hw).resolve_right ne) (hsi.trans htj.symm)
  have eq : (i = p ∧ j = q) ∨ (j = p ∧ i = q) := by
    rcases hip with h|h <;> rcases hjp with h'|h'
    · exact (ij (h.trans h'.symm)).elim
    · exact .inl ⟨h,h'⟩
    · exact .inr ⟨h',h⟩
    exact (ij (h.trans h'.symm)).elim
  have hv (v : V) (hx : v ∈ B.erase w) : K.Reachable v p ∨ K.Reachable v q := by
    obtain ⟨y,_,hr,rfl|rfl⟩ := get v hx
    · exact .inl hr
    exact .inr hr
  refine ⟨?_,?_,?_,hv⟩
  · rcases eq with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (mem_erase.mp hi).2
    exact (mem_erase.mp hj).2
  · rcases eq with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact (mem_erase.mp hj).2
    exact (mem_erase.mp hi).2
  intro v hx
  have step : K.Reachable v i ∨ K.Reachable v j := by
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hv _ hx
    exact (hv _ hx).symm
  exact step.imp (fun h => h.trans hsi.symm) (fun h => h.trans htj.symm)

theorem loop_connected (le : H ≤ G) (uw : u ≠ w) (hu : G.Adj u s) (hu' : G.Adj u t)
    (h2 : ∀ v ∈ B, H.Adj w v → v = p ∨ v = q) :
    connectedOn G ((insert u B).erase w) := by
  let K := remaining G ((insert u B).erase w)
  have hsub : B.erase w ⊆ (insert u B).erase w := erase_subset_erase _ (subset_insert _ _)
  have hm := (remaining_le le (B.erase w)).trans (remaining_mono G hsub)
  have link (v : V) (hv : v ∈ B.erase w) (he : G.Adj u v) : K.Reachable v u :=
    Adj.reachable (show K.Adj v u from ⟨he.symm,hsub hv,mem_erase.mpr ⟨uw,mem_insert_self _ _⟩⟩)
  have joined (v) (hv : v ∈ (insert u B).erase w) : K.Reachable v u := by
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    rcases mem_insert.mp hv with rfl|hv
    · exact .refl _
    rcases (a.split_pair ne hw hs ht h2).2.2.1 v (mem_erase.mpr ⟨hne,hv⟩) with h|h
    · exact (h.mono hm).trans (link s (mem_erase.mpr ⟨hs,a.left⟩) hu)
    exact (h.mono hm).trans (link t (mem_erase.mpr ⟨ht,a.right⟩) hu')
  exact fun i hi j hj => (joined i hi).trans (joined j hj).symm

end Segment
end Reservations.Bands.Residual
