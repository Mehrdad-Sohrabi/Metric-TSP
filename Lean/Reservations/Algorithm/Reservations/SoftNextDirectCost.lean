import Reservations.SoftNextExitCount

/-! # Two terminal tests or allowances per nontrivial class -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}

theorem direct_large_or_leaf (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hp : p ∈ q.directEnds J) :
    3 ≤ (usable R.graph J p).card ∨ q.valence H p ≤ 1 := by
  obtain ⟨hp,r,hr⟩ := mem_filter.mp hp
  have pt := (mem_sdiff.mp hp).1
  by_cases mark : p ∈ q.largeEnds J
  · exact .inl (mem_filter.mp mark).2
  obtain ⟨e,rt⟩ := mem_inter.mp hr
  exact .inr ((card_le_card (q.linksAt_mono hh.sub p)).trans
    (small_valence_bound hj pt mark rt (mem_usable.mp
      (usable_symm (mem_sdiff.mp pt).1 e)).2))

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree)

include A in
theorem direct_joint (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hi : (q.isolates J).Nonempty) :
    P.failures J + P.terminalCount J ≤
      q.cycles J + 2*((q.terminals J).card - (q.isolates J).card -
        2*(q.heavyClasses (B.heavy J) J).card) +
      4*((q.heavyClasses (B.heavy J) J).card - 1) + 2*(q.isolates J).card := by
  have hb := (mem_filter.mp hj.1).1
  have hh := B.basis _ hb
  have ht := q.portion_forest A.tree hb
  have keep := B.fixed_on A.extendsFixed hb
  have he := q.completion_count hj.1 hh ht keep
  have count := leaf_flag_joint hj.1 hh ht keep (q.relevant_two hj)
    (D:=q.directEnds J) (filter_subset _ _) (fun _ h => direct_large_or_leaf hj.1 hh h)
  have many := count_direct_exits hj hh hi
  have hd := P.dense_eq hx hq hj A
  unfold failures dense innerFailures terminalCount at *
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.direct_joint
