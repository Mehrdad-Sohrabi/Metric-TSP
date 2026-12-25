import Reservations.PathStoppedQuiet
import Reservations.PathExtraRelease

/-!
# Section 6.3, locating the two actual edges of a full witness

Both ordinary path links are prescribed. This gives the exact even
degree before reserving one of them and ensures the edge is charged,
independently of how ties at the stop were resolved.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Search Route
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}
  {H : Labels q.final.card} {U V W Y : Piece n} {e b : Label q.final.card}
  {l : Label q.final.card → Label n}

theorem OnTree.pair (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U V W) :
    crossings U (copies H l) = 2 := by
  obtain ⟨e,he,ee⟩ := OnTree.realizes (a.matched tree.connect)
  obtain ⟨b,hb,eb⟩ := OnTree.realizes (a.flip.matched tree.connect)
  have hn : e ≠ b := by
    intro h
    have eq := eb.symm.trans ((congrArg (Sym2.map q.U) h.symm).trans ee)
    rcases Sym2.eq_iff.mp eq with h|h
    · exact a.different h.2
    exact (mem_erase.mp a.right.1).1 h.1.symm
  have hu := q.final_sub (q.blocks.sub _ tree.member a.inside)
  unfold crossings copies
  rw [Multiset.filter_map,Multiset.card_map]
  change (H.filter (fun i => l i ∈ cutEdges U)).card = 2
  refine card_eq_two.mpr ⟨e,b,hn,?_⟩
  ext t
  rw [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨ht,hU⟩
    have hm := (tree.touches ht hu).mp hU
    obtain ⟨X,hx,Z,hz,hadj,eq,_⟩ := tree.occurrence ht
    rw [eq,Sym2.mem_iff] at hm
    have h : ∃ K ∈ J, (q.indexed H).Adj U K ∧ Sym2.map q.U t = s(U,K) := by
      rcases hm with rfl|rfl
      · exact ⟨_,hz,hadj,eq⟩
      exact ⟨_,hx,hadj.symm,eq.trans Sym2.eq_swap⟩
    obtain ⟨K,hK,hk,eq⟩ := h
    rcases a.limited _ hK hk with rfl|rfl
    · exact .inr (Sym2.map.injective q.U_inj (eq.trans eb.symm))
    exact .inl (Sym2.map.injective q.U_inj (eq.trans ee.symm))
  rintro (rfl|rfl)
  · exact ⟨he,(tree.touches he hu).mpr (by rw [ee];simp)⟩
  exact ⟨hb,(tree.touches hb hu).mpr (by rw [eb];simp)⟩

namespace PriceRun
variable (P : PriceRun S B)

theorem successor_charged (hj : J ∈ q.cyclic) (ho : U ∈ q.ordinary)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U V W)
    (he : e ∈ q.portion P.tree J) (ee : Sym2.map q.U e = s(U,W)) :
    e ∉ P.stopped := by
  have hu := a.inside
  have hw := (mem_erase.mp a.right.1).2
  have h : W ∈ usable R.graph J U := by rw [a.full];simp
  have hd : (core R.graph J).Adj U W := (mem_usable.mp h).2
  have ht := (mem_inter.mp he).1
  intro hm
  have hn := (mem_sdiff.mp (mem_filter.mp hm).1).2
  apply hn
  clear a hm hn he
  induction e using Sym2.ind with
  | _ i j =>
    rw [Sym2.map_mk] at ee
    rcases Sym2.eq_iff.mp ee with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact P.prescribed_in_pool (mem_filter.mp hj).1 ht (q.core_pool hj hu hw ho hd)
    rw [Sym2.eq_swap] at ht ⊢
    exact P.prescribed_in_pool (mem_filter.mp hj).1 ht (q.core_pool hj hu hw ho hd)

theorem full_value (hj : J ∈ q.blocks.blocks) (ho : U ∈ q.ordinary)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U V W)
    (he : e ∈ q.portion P.tree J) (hne : q.neighbors U = {V,W})
    (hp : 0 < q.testCredit U V) :
    R.price*q.testCredit U V ≤ P.releaseValue U W e := by
  have hv : V ∈ q.neighbors U := by rw [hne];simp
  have hm : betweenEdges U W = offers U ((q.neighbors U).erase V) := by
    simp [hne,offers,a.different,a.different.symm]
  rw [releaseValue,simpleRule,Rule.fee]
  dsimp
  rw [hm,q.test_fee (q.ordinary_final ho) hv]
  linarith only [mul_le_mul_of_nonneg_right ((P.atTree hj).valid he) hp.le]

end PriceRun
end Reservations.Bands.Region.Schedule
