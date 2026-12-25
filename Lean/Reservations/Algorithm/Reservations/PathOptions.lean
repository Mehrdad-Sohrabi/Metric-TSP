import Reservations.PathOneTest

/-!
# Recovering the weight at an ordinary child

A direction is priced against the whole omitted adjacency. When two
directions are testable at the same child, there are no other final
neighbours. In that case the total loss need be charged only once.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {J : Finset V} {w p q : V}

theorem Interior.matched (a : Interior G H J w p q) (hc : connectedOn H J) :
    H.Adj w q := by
  obtain ⟨v,hv,he,hr⟩ := neighbor_of_reachable H J a.right.1
    (hc q (mem_erase.mp a.right.1).2 w a.inside)
  rcases a.limited _ (mem_erase.mp hv).2 he with rfl|rfl
  · exact (a.separated hr.symm).elim
  exact he

end Reservations.Bands.Residual

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 1900000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

def Shot (H : Labels q.final.card) (J : Finset (Piece n)) (U V : Piece n) : Prop :=
  U ∈ q.ordinary ∧ ∃ S, Interior R.graph (q.indexed H) J U V S ∧
    Testable R.graph (q.indexed H) J U V S

def options (H : Labels q.final.card) (J : Finset (Piece n)) (U : Piece n) :=
  J.filter (q.Shot H J U)

def prize (H : Labels q.final.card) (J : Finset (Piece n)) (U : Piece n) :=
  ∑ V ∈ q.options H J U, max 0 (q.testCredit U V)

def face (x : Vec n) (U V : Piece n) := 1 - min 1 (pairSum x U V)

def trialBill (H : Labels q.final.card) (J : Finset (Piece n)) (U : Piece n) :=
  ∑ V ∈ q.options H J U, face x U V

theorem options_mem : V ∈ q.options H J U ↔ V ∈ J ∧ q.Shot H J U V := mem_filter

theorem options_sub : q.options H J U ⊆ usable R.graph J U := by
  intro V hv
  obtain ⟨_,_,S,a,_⟩ := q.options_mem.mp hv
  rw [a.full]
  exact mem_insert_self _ _

theorem prize_nn (H J U) : 0 ≤ q.prize H J U :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem credit_unique (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks)
    (hv : V ∈ q.options H J U) (hp : 0 < q.testCredit U V) :
    q.prize H J U = q.testCredit U V := by
  obtain ⟨_,ho,S,a,ta⟩ := q.options_mem.mp hv
  unfold prize
  rw [sum_eq_single_of_mem V hv,max_eq_right hp.le]
  intro W hw hn
  obtain ⟨_,_,K,b,tb⟩ := q.options_mem.mp hw
  exact max_eq_left (le_of_not_gt fun hh => hn (q.single_credit hx hj ho a b ta tb hp hh).symm)

theorem positive_prize (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks)
    (hp : 0 < q.prize H J U) :
    ∃ V ∈ q.options H J U, q.prize H J U = q.testCredit U V := by
  have h : ∃ V ∈ q.options H J U, 0 < q.testCredit U V := by
    by_contra! h
    exact hp.not_ge (sum_nonpos fun _ hv => max_le le_rfl (h _ hv))
  obtain ⟨V,hv,hh⟩ := h
  exact ⟨V,hv,q.credit_unique hx hj hv hh⟩

theorem both_options (hj : J ∈ q.blocks.blocks) (hv : V ∈ q.options H J U)
    (hw : W ∈ q.options H J U) (ne : V ≠ W) :
    q.options H J U = {V,W} ∧ q.loss U = cutSum x U - (pairSum x U V+pairSum x U W) := by
  obtain ⟨_,ho,SS,a,ta⟩ := q.options_mem.mp hv
  obtain ⟨_,_,KK,b,tb⟩ := q.options_mem.mp hw
  have ws : W = SS := by
    have h := q.options_sub hw
    rw [a.full,mem_insert,mem_singleton] at h
    exact h.resolve_left ne.symm
  have kv : KK = V := by
    have h := q.options_sub hv
    rw [b.full,mem_insert,mem_singleton] at h
    exact (h.resolve_left ne).symm
  subst SS KK
  have eq : q.options H J U = {V,W} :=
    Subset.antisymm (a.full ▸ q.options_sub (H := H) (J := J) (U := U))
      (insert_subset hv (singleton_subset_iff.mpr hw))
  refine ⟨eq,?_⟩
  have hs : q.neighbors U = {V,W} := by
    have sub := q.witness_neighbors hj a.inside ho
    apply Subset.antisymm
    · intro Z hz
      rw [mem_insert,mem_singleton]
      exact a.both ta tb Z (sub hz) (q.neighbors_mem hz).2
    rw [← a.full]
    intro Z hz
    have hm := mem_usable.mp hz
    exact mem_filter.mpr ⟨q.blocks.sub J hj hm.1,hm.2.1⟩
  have hh : q.loss U = cutSum x U - ∑ Z ∈ q.neighbors U, pairSum x U Z := rfl
  rw [hh,hs,sum_pair ne]

end Reservations.Bands.Region.Schedule
