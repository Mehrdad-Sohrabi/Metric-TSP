import Reservations.SoftNextEndpointBudget

/-! # Equality forces a leaf at the isolate and at most one added link elsewhere -/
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
variable {X : Piece n}
namespace FiveBlock
variable (g : q.FiveBlock H T J X)
include g

theorem counter (hp : p ∈ q.terminals J) :
    q.valence T p = q.valence H p + (if p ∈ q.isolates J then 1 else 0) +
      (if p ∈ q.terminalContacts H T J then 1 else 0) := by
  let f (v) := q.valence H v + (if v ∈ q.isolates J then 1 else 0) +
      (if v ∈ q.terminalContacts H T J then 1 else 0)
  have lower (v) (hv : v ∈ q.terminals J) : f v ≤ q.valence T v := by
    unfold f
    by_cases hi : v ∈ q.isolates J
    · have z : q.valence H v = 0 := Nat.eq_zero_of_le_zero
        ((card_le_card (q.linksAt_mono g.hh.1.sub v)).trans_eq (isolated_valence_zero g.rel.1 hi))
      have hn : v ∉ q.terminalContacts H T J := fun h => by
        have := (mem_filter.mp h).2.1
        omega
      rw [ite_eq_left hi,ite_eq_right hn,z,zero_add,add_zero]
      exact q.tree_positive g.rel.1 g.t (mem_sdiff.mp hv).1
    rw [ite_eq_right hi,add_zero]
    split
    next h => exact (mem_filter.mp h).2.2
    rw [add_zero]
    exact card_le_card (q.linksAt_mono g.keep v)
  change q.valence T p = f p
  by_contra ne
  have lt := sum_lt_sum (s:=q.terminals J) lower ⟨p,hp,lt_of_le_of_ne (lower p hp) (Ne.symm ne)⟩
  unfold f at lt
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,filter_mem_eq_inter,
    filter_mem_eq_inter,inter_eq_right.mpr (show q.isolates J ⊆ q.terminals J from filter_subset _ _),
    inter_eq_right.mpr (q.terminalContacts_sub J)] at lt
  have budget := endpoint_budget g.rel g.hh g.t g.keep
  rw [g.five,g.zero] at budget
  have := g.exact_cost
  omega

theorem xdegree : q.valence T X = 1 := by
  have z : q.valence H X = 0 := Nat.eq_zero_of_le_zero
    ((card_le_card (q.linksAt_mono g.hh.1.sub X)).trans_eq
      (isolated_valence_zero g.rel.1 g.isolated))
  have hn : X ∉ q.terminalContacts H T J := fun h => by
    have := (mem_filter.mp h).2.1
    omega
  rw [g.counter g.xt,ite_eq_left g.isolated,ite_eq_right hn,z]

theorem fresh (hp : p ∈ q.terminals J) (ne : p ≠ X)
    (e : (q.indexed T).Adj p v) (no : ¬(q.indexed H).Adj p v) :
    p ∈ q.terminalContacts H T J := by
  have ni : p ∉ q.isolates J := by simpa only [g.iso,mem_singleton] using ne
  exact mem_filter.mpr ⟨hp,positive_off_isolate g.rel g.hh.1 (mem_sdiff.mp hp).1 ni,
    lt_of_not_ge (fun h => no (contained_at g.keep h e))⟩

theorem unique_fresh (hp : p ∈ q.terminals J) (ne : p ≠ X)
    (e : (q.indexed T).Adj p v) (no : ¬(q.indexed H).Adj p v)
    (e' : (q.indexed T).Adj p w) (no' : ¬(q.indexed H).Adj p w) : v = w := by
  let N (F : Labels q.final.card) := J.filter ((q.indexed F).Adj p)
  have sub : N H ⊆ N T := fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,q.indexed_mono g.keep (mem_filter.mp h).2⟩
  have one : (N T \ N H).card ≤ 1 := by
    rw [card_sdiff_of_subset sub]
    have eq := g.counter hp
    rw [ite_eq_right (show p ∉ q.isolates J by simpa only [g.iso,mem_singleton] using ne),
      ite_eq_left (g.fresh hp ne e no),q.neighbor_valence g.t.sub,q.neighbor_valence (g.hh.1.sub.trans inter_subset_right)] at eq
    unfold N
    omega
  exact card_le_one.mp one _
    (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(q.indexed_local g.t.sub e).2,e⟩,fun h => no (mem_filter.mp h).2⟩)
    _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(q.indexed_local g.t.sub e').2,e'⟩,
      fun h => no' (mem_filter.mp h).2⟩)

end FiveBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.FiveBlock.unique_fresh
