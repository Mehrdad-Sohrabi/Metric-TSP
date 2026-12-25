import Reservations.PathNextSaturated

/-!
# §6.7. The two isolated terminals attach to ordinary vertices
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace TwoLeaves
variable (g : q.TwoLeaves H T J)
include g

theorem leaf_at (hw : W ∈ q.isolates J) :
    ∃ U ∈ J ∩ q.ordinary, (q.indexed T).Adj U W ∧ Residual.LeafAt (q.indexed T) J W U := by
  have hv (V) (hv : V ∈ q.isolates J) : q.valence T V = 1 := by
    have h₀ : q.valence H V = 0 := Nat.eq_zero_of_le_zero
      ((card_le_card (q.linksAt_mono g.hh.1.sub V)).trans_eq (isolated_valence_zero g.rel.1 hv))
    have h₁ := mem_sdiff.mp (mem_filter.mp hv).1
    have h₂ := g.flag_sum.2 V h₁.1
    rw [ite_eq_right h₁.2,flags] at h₂
    split at h₂
    · change q.valence H V + _ = _ at h₂
      omega
    rw [card_empty] at h₂
    omega
  have leaf (V) (hx : V ∈ q.isolates J) (U) (hu : U ∈ J) (ha : (q.indexed T).Adj V U) :
      Residual.LeafAt (q.indexed T) J V U := by
    have hh := hv V hx
    rw [q.neighbor_valence g.tree.sub] at hh
    exact fun _ h he => card_le_one.mp hh.le _ (mem_filter.mpr ⟨h,he⟩) _ (mem_filter.mpr ⟨hu,ha⟩)
  have h := hv W hw
  rw [q.neighbor_valence g.tree.sub] at h
  obtain ⟨U,hu⟩ := card_pos.mp (show 0 < (J.filter ((q.indexed T).Adj W)).card by omega)
  obtain ⟨hu,ha⟩ := mem_filter.mp hu
  have hw' := (mem_sdiff.mp (mem_filter.mp hw).1).1
  have h₁ := leaf W hw U hu ha
  refine ⟨U,mem_inter.mpr ⟨hu,?_⟩,ha.symm,h₁⟩
  by_contra hn
  have ni : U ∉ q.isolates J := fun hi =>
    q.not_leaf_pair g.rel.1 g.tree hw' hu h₁ (leaf U hi W hw' ha.symm)
  have fresh : q.valence H U < q.valence T U :=
    lt_of_not_ge fun h => q.isolate_no_heavy g.rel.1 g.hh.1 hw (contained_at g.keep h ha.symm).symm
  have hit : U ∈ q.terminalContacts H T J :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,hn⟩,positive_off_isolate g.rel g.hh.1 hu ni,fresh⟩
  exact notMem_empty U (card_eq_zero.mp g.no ▸ hit)

theorem full (hu : U ∈ J ∩ q.ordinary) : Residual.FullAt R.graph (q.indexed H) J U := by
  obtain ⟨hu,ho⟩ := mem_inter.mp hu
  refine ⟨hu,q.ordinary_degree (mem_filter.mp g.rel.1).1 hu ho,fun V hv => ⟨?_,?_⟩⟩
  · exact q.basis_core g.rel.1 g.hh.1
  rw [g.all_heavy]
  exact q.ordinary_link g.rel.1 hu ho

theorem ordinary_two (hu : U ∈ J ∩ q.ordinary) : q.valence H U = 2 := by
  have h := g.full hu
  rw [q.neighbor_valence (g.hh.1.sub.trans inter_subset_right),← h.2.1]
  congr 1
  ext V
  rw [mem_filter]
  exact ⟨fun hv => (h.2.2 V hv.1).mp hv.2,
    fun hv => ⟨(mem_usable.mp hv).1,(h.2.2 V (mem_usable.mp hv).1).mpr hv⟩⟩

theorem flagged (hu : U ∈ J ∩ q.ordinary) (ht : q.valence H U < q.valence T U) :
    q.flags H T U = q.linksAt H U ∧ q.valence T U = 3 := by
  have hh := g.ordinary_two hu
  have h := g.flag_sum.2 U (mem_inter.mp hu).1
  have eq : q.flags H T U = q.linksAt H U := ite_eq_left ⟨by omega,.inr ht⟩
  rw [eq,ite_eq_left (mem_inter.mp hu).2] at h
  change q.valence H U + _ = _ at h
  exact ⟨eq,by omega⟩

end TwoLeaves
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwoLeaves.leaf_at
