import Reservations.PathHandshake

/-!
# Boundary of a degree-two component
Two-connectivity gives two distinct exits from any nonempty connected
degree-two set whose complement has at least two vertices. Counting
incidences forces these to be the entire boundary.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical
set_option maxHeartbeats 1600000

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {A J C : Finset V} {u v : V}

theorem directed_split (G : SimpleGraph V) (ha : A ⊆ J) :
    (directed G A A).card + (directed G A (J \ A)).card = (directed G A J).card := by
  have h : directed G A A ⊆ directed G A J := by
    rintro ⟨u,v⟩ hh
    obtain ⟨hu,hv,he⟩ := directed_mem.mp hh
    exact directed_mem.mpr ⟨hu,ha hv,he⟩
  have he : directed G A (J \ A) = directed G A J \ directed G A A := by
    ext ⟨u,v⟩
    simp only [directed_mem,mem_sdiff]
    tauto
  rw [he,add_comm,card_sdiff_add_card_eq_card h]

theorem boundary_le (ha : A ⊆ J) (hn : A.Nonempty) (hc : connectedOn G A)
    (hd : ∀ u ∈ A, (J.filter (G.Adj u)).card = 2) :
    (directed G A (J \ A)).card ≤ 2 := by
  have h := directed_split G ha
  rw [directed_count G A J,sum_congr rfl hd,sum_const,smul_eq_mul] at h
  have h' := connected_count hc hn
  omega

theorem boundary_two (h : Biconnected G J) (ha : A ⊆ J) (hn : A.Nonempty)
    (hs : 2 ≤ (J \ A).card) :
    ∃ p ∈ directed G A (J \ A), ∃ q ∈ directed G A (J \ A), p.2 ≠ q.2 := by
  have hh : ¬ J ⊆ A := by
    intro h
    rw [sdiff_eq_empty_iff_subset.mpr h,card_empty] at hs
    omega
  obtain ⟨u,hu,v,hv,he,hv'⟩ := cross_of_connected h.connected ⟨ha,hh⟩ hn
  have ha' : A ⊆ J.erase v :=
    fun a h => mem_erase.mpr ⟨fun h' => hv' (h' ▸ h),ha h⟩
  have hh' : ¬ J.erase v ⊆ A := by
    intro hh
    have hsub : J \ A ⊆ {v} := by
      intro a h
      obtain ⟨ha,ha'⟩ := mem_sdiff.mp h
      exact mem_singleton.mpr (by_contra fun h' => ha' (hh (mem_erase.mpr ⟨h',ha⟩)))
    have hle := card_le_card hsub
    rw [card_singleton] at hle
    omega
  obtain ⟨w,hw,z,hz,he',hz'⟩ := cross_of_connected (h.erase v hv) ⟨ha',hh'⟩ hn
  obtain ⟨hne,hz⟩ := mem_erase.mp hz
  exact ⟨(u,v),directed_mem.mpr ⟨hu,mem_sdiff.mpr ⟨hv,hv'⟩,he⟩,
    (w,z),directed_mem.mpr ⟨hw,mem_sdiff.mpr ⟨hz,hz'⟩,he'⟩,hne.symm⟩

theorem boundary_exact (h : Biconnected G J) (ha : A ⊆ J) (hn : A.Nonempty)
    (hs : 2 ≤ (J \ A).card) (hc : connectedOn G A)
    (hd : ∀ u ∈ A, (J.filter (G.Adj u)).card = 2) :
    ∃ p q : V × V, p.2 ≠ q.2 ∧ directed G A (J \ A) = {p,q} := by
  obtain ⟨p,hp,q,hq,hne⟩ := boundary_two h ha hn hs
  refine ⟨p,q,hne,Eq.symm (eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq)) ?_)⟩
  have hpq : p ≠ q := fun h => hne (congrArg Prod.snd h)
  rw [card_pair hpq]
  exact boundary_le ha hn hc hd

end Reservations.Bands.Residual
