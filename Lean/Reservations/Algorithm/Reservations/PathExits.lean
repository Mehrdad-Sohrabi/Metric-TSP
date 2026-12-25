import Reservations.PathStrings

/-!
# Selected components have two uncounted exits
Only uncounted terminals can separate a selected component from the
rest of the biconnected core. Deleting the only possible exit gives
a cut in the remaining core.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure
set_option maxHeartbeats 1600000

variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
  {J U C D : Finset V} {u v : V}

def Retains (G H : SimpleGraph V) (J U : Finset V) :=
  ∀ a ∈ J, a ∉ U → ∀ b ∈ J, G.Adj a b → (remaining H J).Reachable a b

theorem no_exit (g : Retains G H J U) (hc : C ∈ clusters H J)
    (hu : u ∈ C) (hn : u ∉ U) (hv : v ∈ J) (he : G.Adj u v) : v ∈ C := by
  rw [component_eq hc hu]
  exact mem_cluster.mpr ⟨hv,g _ (component_sub hc hu) hn _ hv he⟩

theorem erase_all (h : Biconnected G J) (g : Retains G H J U) (hc : C ∈ clusters H J)
    (hu : u ∈ C) (hn : u ∉ U) (hv : v ∈ J) (he : C ∩ U ⊆ {v}) :
    J.erase v ⊆ C := by
  by_cases hne : u = v
  · subst v
    by_contra bad
    obtain ⟨a,ha,b,hb,hh,hb'⟩ := cross_of_connected h.connected
      (show C ⊂ J from ⟨component_sub hc,fun h => bad ((erase_subset _ _).trans h)⟩) ⟨_,hu⟩
    refine hb' (no_exit g hc ha ?_ hb hh)
    exact fun h => hn ((mem_singleton.mp (he (mem_inter.mpr ⟨ha,h⟩))) ▸ h)
  by_contra bad
  have hs : C.erase v ⊂ J.erase v :=
    ⟨erase_subset_erase v (component_sub hc),fun he => bad (he.trans (erase_subset _ _))⟩
  obtain ⟨a,ha,b,hb,hh,hb'⟩ := cross_of_connected (h.erase v hv) hs ⟨u,mem_erase.mpr ⟨hne,hu⟩⟩
  obtain ⟨ha',ha⟩ := mem_erase.mp ha
  obtain ⟨hb'',hb⟩ := mem_erase.mp hb
  refine hb' (mem_erase.mpr ⟨hb'',no_exit g hc ha ?_ hb hh⟩)
  exact fun h => ha' (mem_singleton.mp (he (mem_inter.mpr ⟨ha,h⟩)))

theorem selected_exits (h : Biconnected G J) (g : Retains G H J U)
    (hc : C ∈ clusters H J) (hs : U ⊆ J) (hU : 2 ≤ U.card)
    (hsel : (C \ U).Nonempty) : 2 ≤ (C ∩ U).card := by
  obtain ⟨u,hu⟩ := hsel
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  by_cases hh : (C ∩ U).Nonempty
  · obtain ⟨v,hv⟩ := hh
    by_contra! bad
    have he : C ∩ U ⊆ {v} := by
      intro a ha
      exact mem_singleton.mpr ((card_le_one.mp (show (C ∩ U).card ≤ 1 by omega)) _ ha _ hv)
    have hd := erase_all h g hc hu hn (hs (mem_inter.mp hv).2) he
    have ht : U ⊆ C := by
      intro b hb
      rcases eq_or_ne b v with rfl|hne
      · exact (mem_inter.mp hv).1
      exact hd (mem_erase.mpr ⟨hne,hs hb⟩)
    rw [inter_eq_right.mpr ht] at bad
    omega
  have hsub : J ⊆ C := by
    by_contra bad
    obtain ⟨a,ha,b,hb,he,hb'⟩ := cross_of_connected h.connected ⟨component_sub hc,bad⟩ ⟨_,hu⟩
    exact hb' (no_exit g hc ha (fun h => hh ⟨a,mem_inter.mpr ⟨ha,h⟩⟩) hb he)
  rw [inter_eq_right.mpr (hs.trans hsub)]
  exact hU

end Reservations.Bands.Residual
