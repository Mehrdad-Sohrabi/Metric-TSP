import Reservations.PathBlockLabels

/-! # Releasing precisely the successor links -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Route RecursiveTSP.Pricing Paths.Search
variable {e : Label q.final.card} {l : Label q.final.card → Label n} {A : Piece n}
  {ok : Piece n → Prop} {w : Vec n} {G : Edges n}

namespace BlockChoice
variable {q} (a : q.BlockChoice H J ok)
theorem member (hu : U ∈ a.selected) : U ∈ J := a.system.sub hu

theorem neighbor (hu : U ∈ a.selected) : R.graph.Adj U (a.after U) :=
  (a.system.interior _ hu).right.2

theorem not_selected (hu : U ∈ a.selected) : a.after U ∉ a.selected :=
  fun h => a.free _ hu _ h (a.neighbor hu)

structure Release (a : q.BlockChoice H J ok) where
  take : Piece n → Label q.final.card
  link : ∀ U ∈ a.selected, take U ∈ H ∧ Sym2.map q.U (take U) = s(U,a.after U)

theorem release (h : q.OnTree H J l) : Nonempty a.Release := by
  have hp : ∀ U ∈ a.selected, ∃ e ∈ H, Sym2.map q.U e = s(U,a.after U) :=
    fun U hu => OnTree.realizes ((a.system.interior _ hu).matched h.connect)
  obtain ⟨V,hV⟩ := q.blocks.nonempty h.member
  obtain ⟨i,_⟩ := q.U_onto (q.blocks.sub J h.member hV)
  have : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  choose! t ht using hp
  exact ⟨t,ht⟩

namespace Release
variable {a} (z : a.Release)

def left := H \ a.selected.image z.take

theorem kept : z.left ⊆ H := sdiff_subset

theorem gone : a.selected.image z.take ⊆ H := by
  intro e he
  obtain ⟨U,hu,rfl⟩ := mem_image.mp he
  exact (z.link _ hu).1

theorem inj : Set.InjOn z.take a.selected := by
  intro U hu V hv eq
  have h : s(U,a.after U) = s(V,a.after V) :=
    (z.link _ hu).2.symm.trans ((congrArg (Sym2.map q.U) eq).trans (z.link _ hv).2)
  rcases Sym2.eq_iff.mp h with h|h
  · exact h.1
  exact (a.not_selected hv (h.1 ▸ hu)).elim

theorem sum_split (f : Label q.final.card → ℝ) :
    (∑ e ∈ H, f e) = (∑ e ∈ z.left, f e) + ∑ U ∈ a.selected, f (z.take U) := by
  rw [← sum_image z.inj]
  exact (sum_sdiff z.gone).symm

theorem keep (he : e ∈ H) (eq : Sym2.map q.U e = s(U,V))
    (hu : U ∈ a.selected → a.after U ≠ V) (hv : V ∈ a.selected → a.after V ≠ U) :
    e ∈ z.left := by
  refine mem_sdiff.mpr ⟨he,?_⟩
  intro h
  obtain ⟨W,hw,rfl⟩ := mem_image.mp h
  rcases Sym2.eq_iff.mp ((z.link _ hw).2.symm.trans eq) with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact hu hw h
  exact hv hw h

theorem on_held_edge (hu : U ∈ a.selected) (he : e ∈ z.left)
    (hm : U ∈ Sym2.map q.U e) (tree : q.OnTree H J l) :
    Sym2.map q.U e = s(U,a.before U) := by
  have he' := z.kept he
  have hpair : ∃ V ∈ J, (q.indexed H).Adj U V ∧ Sym2.map q.U e = s(U,V) := by
    obtain ⟨V,hv,W,hw,adj,eq,_⟩ := tree.occurrence he'
    rw [eq,Sym2.mem_iff] at hm
    rcases hm with rfl|rfl
    · exact ⟨W,hw,adj,eq⟩
    exact ⟨V,hv,adj.symm,eq.trans Sym2.eq_swap⟩
  obtain ⟨V,hv,hadj,heq⟩ := hpair
  rcases (a.system.interior _ hu).limited _ hv hadj with h|h
  · rw [heq,h]
  rw [h] at heq
  have eq := Sym2.map.injective q.U_inj ((z.link _ hu).2.trans heq.symm)
  exact ((mem_sdiff.mp he).2 (mem_image.mpr ⟨U,hu,eq⟩)).elim

theorem unique_held (tree : q.OnTree H J l) (hu : U ∈ a.selected) :
    ∃! e, e ∈ z.left ∧ l e ∈ cutEdges U := by
  have interior := a.system.interior U hu
  have hum := q.final_sub (q.blocks.sub _ tree.member interior.inside)
  obtain ⟨e,he,eq⟩ := OnTree.realizes (interior.flip.matched tree.connect)
  have free : a.before U ∉ a.selected := fun h => a.free _ hu _ h interior.flip.right.2
  have hz := z.keep he eq (fun _ => interior.different.symm) (fun h => (free h).elim)
  refine ⟨e,⟨hz,(tree.touches he hum).mpr (by rw [eq]; simp)⟩,?_⟩
  rintro t ⟨ht,hle⟩
  have hm := (tree.touches (z.kept ht) hum).mp hle
  exact Sym2.map.injective q.U_inj ((z.on_held_edge hu ht hm tree).trans eq.symm)

theorem crossings_one (tree : q.OnTree H J l) (hu : U ∈ a.selected) :
    crossings U (copies z.left l) = 1 := by
  unfold crossings copies
  rw [Multiset.filter_map,Multiset.card_map]
  change (z.left.filter (fun e => l e ∈ cutEdges U)).card = 1
  obtain ⟨e,he,uniq⟩ := z.unique_held tree hu
  refine card_eq_one.mpr ⟨e,?_⟩
  ext t
  rw [mem_filter,mem_singleton]
  exact ⟨uniq _,fun h => h ▸ he⟩

end Release
end BlockChoice

end Reservations.Bands.Region.Schedule
