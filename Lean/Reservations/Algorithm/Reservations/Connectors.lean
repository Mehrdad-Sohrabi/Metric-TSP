import Reservations.AttachmentCost

/-!
# Active and deactivated connectors with ordinary attachments

An active connector keeps its pair link and sets aside one anchor.
A deactivated connector sets aside the pair link and keeps the
partner's anchor. Its missed test is paid at the same join.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Attachments
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1600000
variable {n m k : ℕ} {c x : Vec n} {P : Plan n m} {E : Attachments P k}

structure Connectors (E : Attachments P k) where
  active : Finset (Fin k)
  start : Edges n
  pair : Fin k → Label n
  fixed : Fin k → Label n
  base : E.core = start + copies univ fixed + copies active pair
  unique : ∀ i j, j ∈ active → (pair j ∈ cutEdges (E.U i) ↔ j = i)
  off : ∀ i, i ∉ active → E.edge i = pair i

namespace Connectors
variable (C : Connectors E) {K R : Fin m → Label n}

def exterior (K : Fin m → Label n) := C.start + copies univ C.fixed + copies univ K

def decisions (K : Fin m → Label n) :=
  ∀ i, if i ∈ C.active then Even (crossings (E.U i) (C.exterior K))
    else Odd (crossings (E.U i) (C.exterior K))

theorem parity (h : C.decisions K)
    (ho : ∀ i, Odd (crossings (P.U i) (E.keep K))) : E.OddTests K := by
  refine ⟨ho,fun i => ?_⟩
  have hu := h i
  have hsum : E.keep K = C.exterior K + copies C.active C.pair := by
    rw [keep,C.base,exterior,add_right_comm]
  have hadd (A : Finset (Fin n)) (G H : Edges n) :
      crossings A (G+H) = crossings A G + crossings A H := by
    simp only [crossings,Multiset.filter_add,Multiset.card_add]
  rw [hsum,hadd]
  by_cases hi : i ∈ C.active
  · rw [ite_eq_left hi] at hu
    have h1 : crossings (E.U i) (copies C.active C.pair) = 1 := by
      unfold crossings copies
      rw [Multiset.filter_map,Multiset.card_map]
      change (C.active.filter (fun j => C.pair j ∈ cutEdges (E.U i))).card = 1
      refine card_eq_one.mpr ⟨i,?_⟩
      ext j
      rw [mem_filter,mem_singleton]
      exact ⟨fun h => (C.unique i j h.1).mp h.2,
        fun h => by subst j; exact ⟨hi,(C.unique i i hi).mpr rfl⟩⟩
    rw [h1]
    exact hu.add_odd odd_one
  rw [ite_eq_right hi] at hu
  have h0 : crossings (E.U i) (copies C.active C.pair) = 0 := by
    unfold crossings
    rw [Multiset.filter_eq_nil.mpr]
    · rfl
    intro e he h
    obtain ⟨j,hj,rfl⟩ := mem_copies.mp he
    exact hi ((C.unique i j hj).mp h ▸ hj)
  rw [h0,add_zero]
  exact hu

def remainder := C.start + copies univ P.a + copies univ P.b

def expense (x d : Vec n) (i : Fin k) :=
  (if i ∈ C.active then d (C.pair i) else 0) +
    d (C.fixed i) + d (E.edge i) * E.forbidden x i

theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e) (hs : P.swapped K R)
    (ho : ∀ i, Odd (crossings (P.U i) (E.keep K))) (h : C.decisions K) :
    TourAt c (cost d C.remainder + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) +
        ∑ i, C.expense x d i) := by
  obtain ⟨v,w,hw,ht⟩ := E.tour hn hc hx d hd hs (C.parity h ho)
  refine ⟨v,w,hw,ht.trans ?_⟩
  rw [full,E.base,C.base]
  simp only [expense,remainder,cost_add,cost_copies,sum_add_distrib,benefit,sum_sub_distrib,
    ← sum_filter,filter_mem_eq_inter,univ_inter]
  exact le_of_eq (by ring)

end Connectors
end Reservations.Incidence.Plan.Attachments
