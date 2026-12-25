import Reservations.Switches

/-!
# Simultaneous odd tests and price of the spoke tree

First select the ordinary pair parities. Then choose the new spoke
at each piece. The second step changes none of the ordinary tests.
The same join handles both lists, including repeated labels.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Attachments.Switches
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1800000
variable {n m k : ℕ} {c x : Vec n} {P : Plan n m} {E : Attachments P k}
variable (S : Switches E) {F : Fin k → Label n}

theorem crossings_eq (h : S.legal F) (K : Fin m → Label n) (i : Fin m) :
    crossings (P.U i) ((S.tests h).keep K) = crossings (P.U i) (S.base + copies univ K) := by
  have hn : (copies univ F).filter (fun e => e ∈ cutEdges (P.U i)) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro e he
    obtain ⟨j,_,rfl⟩ := mem_copies.mp he
    rcases h j with a|a
    · rw [a]; exact (S.ordinary j i).1
    rw [a]; exact (S.ordinary j i).2
  change crossings (P.U i) (S.base + copies univ F + copies univ K) = _
  simp only [crossings,Multiset.filter_add,hn,add_zero]

theorem choose :
    ∃ F K R, ∃ h : S.legal F, P.swapped K R ∧ (S.tests h).OddTests K := by
  obtain ⟨K,R,hs,ho⟩ := choose_pairs S.base P.a P.b P.U P.across P.away P.earlier univ
  obtain ⟨F,_,hf,he⟩ := choose_pairs (S.base+copies univ K) S.near S.far E.U
    S.first S.second S.earlier univ
  have h : S.legal F :=
    fun i => (hf i (mem_univ _)).imp And.left And.left
  refine ⟨F,K,R,h,fun i => hs i (mem_univ _),?_,?_⟩
  · intro i
    change Odd (crossings (P.U i) ((S.tests h).keep K))
    rw [S.crossings_eq h]
    exact ho i (mem_univ _)
  intro i
  change Odd (crossings (E.U i) (S.base + copies univ F + copies univ K))
  rw [add_right_comm]
  exact he i (mem_univ _)

def ceiling (d : Vec n) (i : Fin k) := max (d (S.near i)) (d (S.far i))

def change (d x : Vec n) (i : Fin k) :=
  E.benefit x d i + d (S.old i) - S.ceiling d i

theorem price (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e) :
    TourAt c (cost d P.full + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
        ∑ i, S.change d x i) := by
  obtain ⟨F,K,R,h,hs,ho⟩ := S.choose
  obtain ⟨v,w,hw,ht⟩ := (S.tests h).tour hn hc hx d hd (K:=K) (R:=R) hs ho
  have upper : (∑ i, d (F i)) ≤ ∑ i, S.ceiling d i := by
    apply sum_le_sum
    intro i _
    rcases h i with a|a
    · rw [a]; exact le_max_left _ _
    rw [a]; exact le_max_right _ _
  refine ⟨v,w,hw,ht.trans ?_⟩
  change cost d (S.altered F + copies univ P.a + copies univ P.b) + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
        (∑ i, E.benefit x d i) ≤ _
  rw [full,E.base,S.start]
  simp only [altered,change,cost_add,cost_copies,sum_sub_distrib,sum_add_distrib]
  linarith only [upper]

end Reservations.Incidence.Plan.Attachments.Switches
