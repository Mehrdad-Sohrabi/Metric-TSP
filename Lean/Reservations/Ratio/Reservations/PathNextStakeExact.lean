import Reservations.PathNextLarge

/-!
# §6.7. Identifying the actual isolate whose bond is large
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

namespace MissBatch
variable (M : q.MissBatch H T J)

theorem exact_stake (he : M.owners.card = (q.isolates J).card) (hu : U ∈ M.owners) :
    ∃ W ∈ q.isolates J, q.stake H T J U = {W} := by
  choose! w hw using fun U h => M.stake (U:=U) h
  have inj : Set.InjOn w M.owners := by
    intro V hv Z hz eq
    by_contra hne
    exact disjoint_left.mp (M.path.stake_disjoint (M.sub hv) (M.sub hz) hne)
      (hw V hv) (eq ▸ hw Z hz)
  have sub : M.owners.image w ⊆ q.isolates J := by
    intro W h
    obtain ⟨Z,hz,e⟩ := mem_image.mp h
    exact e ▸ (mem_filter.mp (hw Z hz)).1
  have eq : M.owners.image w = q.isolates J :=
    eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj,he])
  refine ⟨w U,(mem_filter.mp (hw U hu)).1,Subset.antisymm ?_ (singleton_subset_iff.mpr (hw U hu))⟩
  intro W h
  obtain ⟨Z,hz,e⟩ := mem_image.mp (eq.symm ▸ (mem_filter.mp h).1 : W ∈ M.owners.image w)
  have hz' : Z = U := by
    by_contra hn
    exact disjoint_left.mp (M.path.stake_disjoint (M.sub hz) (M.sub hu) hn)
      (hw Z hz) (e.symm ▸ h)
  exact mem_singleton.mpr (e.symm.trans (congrArg w hz'))

end MissBatch
namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem three_bond (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0) (hc : B.completionCap J < 1)
    (b : q.Straight (B.heavy J) (q.portion P.tree J) J)
    (hi : (q.isolates J).card = 3) :
    0.255 < B.completionCap J ∧
      ∃ U ∈ J ∩ q.ordinary, ∃ W ∈ q.isolates J,
        q.stake (B.heavy J) (q.portion P.tree J) J U = {W} ∧ 0.255 < q.bond q.F U W := by
  obtain ⟨M⟩ := b.has_batch
  obtain ⟨hs₂,hd₁,hd⟩ := P.three_size A G M hx hq hs hsat h hm hc hi
  refine ⟨hd.trans_le (M.double_total hx hc),?_⟩
  obtain ⟨U,hu⟩ := card_eq_one.mp hd₁
  have hu' : U ∈ M.doubles := by rw [hu];simp
  have hu₀ := M.double_sub hu'
  obtain ⟨W,hw,eq⟩ := M.exact_stake (by have := M.parts;omega) hu₀
  have hm' := M.double_mass hx hu'
  rw [eq,sum_singleton] at hm'
  rw [hu,sum_singleton] at hd
  exact ⟨U,M.sub hu₀,W,hw,eq,hd.trans_le hm'⟩

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.three_bond
