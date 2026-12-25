import Reservations.PathRepair

/-!
# Pricing path reservations
The parity test follows from the retained predecessor and the independent
set condition on hard edges. Connectivity is established for every join,
including simultaneous hits and cheapest repairs on soft edges.
-/
noncomputable section
namespace Reservations.Paths
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 1200000

variable {n : ℕ} {ι : Type} {F G : Edges n} {i j : ι} {e : Label n} {a b : ℕ}
  {c x : Vec n}

def Closed (A : Piece n) (F : Edges n) := ∀ e ∈ F, e ∉ cutEdges A

theorem closed_add {A : Piece n} : Closed A (F + G) ↔ Closed A F ∧ Closed A G := by
  constructor
  · intro h
    exact ⟨fun e he => h e (Multiset.mem_add.mpr (.inl he)),
      fun e he => h e (Multiset.mem_add.mpr (.inr he))⟩
  · rintro ⟨hF,hG⟩ e he
    exact (Multiset.mem_add.mp he).elim (hF e) (hG e)

theorem closed_copies {A : Piece n} {D : Finset ι} {f : ι → Label n} :
    Closed A (copies D f) ↔ ∀ i ∈ D, f i ∉ cutEdges A := by
  constructor
  · exact fun h i hi => h _ (mem_copies.mpr ⟨i,hi,rfl⟩)
  · intro h e he
    obtain ⟨i,hi,rfl⟩ := mem_copies.mp he
    exact h i hi

theorem connected_of_closed (h : (support F).Connected)
    (h' : ∀ A, Closed A G → Closed A F) : (support G).Connected := by
  have : Nonempty (Fin n) := h.nonempty
  refine ⟨?_⟩
  intro a b
  by_contra bad
  let A := univ.filter (fun v => (support G).Reachable a v)
  have ha : a ∈ A := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl _⟩
  have hb : b ∉ A := fun h => bad (mem_filter.mp h).2
  have hG : Closed A G := by
    intro e he he'
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp he'
    have huv : u ≠ v := fun eq => mem_compl.mp hv (eq ▸ hu)
    have adj : (support G).Adj u v := ⟨he,huv⟩
    exact mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.trans adj.reachable⟩)
  obtain ⟨walk⟩ := h.preconnected a b
  obtain ⟨dart, -, hu, hv⟩ := walk.exists_boundary_dart {v | v ∈ A} ha hb
  exact h' A hG s(dart.fst,dart.snd) dart.adj.1
    (mem_cutEdges_iff''.mpr ⟨_,hu,_,mem_compl.mpr hv,rfl⟩)

namespace Strings
variable (P : Strings ι F)

/-- The components of the kept graph relevant to the unblocked tests.
The base term contains the already fixed attachments and other retained
labels. No cut parity is assumed for the graph after adding predecessors. -/
structure Unblocked (P : Strings ι F) where
  base : Edges n
  pred : ι → Label n
  back : ι → ℕ
  retained : F = base + copies P.chosen pred
  even : ∀ i ∈ P.chosen, Even (crossings (P.witness i) base)
  adjacent : ∀ i ∈ P.chosen, length (P.pos i) (back i) = 1
  predecessor : ∀ i ∈ P.chosen, Links (P.witness i) (P.cell (back i)) (pred i)
  independent : ∀ i ∈ P.chosen, ∀ j ∈ P.chosen, i ≠ j → 2 ≤ length (P.pos i) (P.pos j)

variable {P} (U : Unblocked P)

theorem Unblocked.only (hi : i ∈ P.chosen) (hj : j ∈ P.chosen) :
    U.pred j ∈ cutEdges (P.witness i) ↔ i = j := by
  have h := U.adjacent j hj
  unfold length at h
  obtain ⟨u,hu,v,hv,he⟩ := U.predecessor j hj
  rw [he,mem_cutEdges_pair]
  constructor
  · intro hh
    by_contra hn
    have hp := U.independent i hi j hj hn
    unfold length at hp
    rcases hh with hh|hh
    · exact disjoint_left.mp (P.disjoint (P.pos i) (P.pos j) (by omega)) hh.1 hu
    · exact disjoint_left.mp (P.disjoint (P.pos i) (U.back j) (by omega)) hh.1 hv
  · rintro rfl
    exact .inl ⟨hu,disjoint_left.mp (P.disjoint (P.pos i) (U.back i) (by omega)).symm hv⟩

theorem Unblocked.odd (U : Unblocked P) (hi : i ∈ P.chosen) :
    Odd (crossings (P.witness i) F) := by
  have one : crossings (P.witness i) (copies P.chosen U.pred) = 1 := by
    unfold crossings copies
    rw [Multiset.filter_map,Multiset.card_map]
    change (P.chosen.filter (fun j => U.pred j ∈ cutEdges (P.witness i))).card = 1
    refine card_eq_one.mpr ⟨i,?_⟩
    ext j
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => ((U.only hi h.1).mp h.2).symm,fun h => by subst j; exact ⟨hi,(U.only hi hi).mpr rfl⟩⟩
  have hadd (A : Piece n) (G H : Edges n) :
      crossings A (G+H) = crossings A G + crossings A H := by
    simp only [crossings,Multiset.filter_add,Multiset.card_add]
  have h := congrArg (crossings (P.witness i)) U.retained
  rw [hadd,one] at h
  exact h.symm ▸ (U.even i hi).add_odd odd_one

variable (P)

theorem repair_exists (c : Vec n) : ∃ rep : ι → Label n,
    ∀ i ∈ P.chosen, rep i ∈ P.allowed i ∧ ∀ f ∈ P.allowed i, c (rep i) ≤ c f := by
  have h (i) : ∃ e, i ∈ P.chosen → e ∈ P.allowed i ∧ ∀ f ∈ P.allowed i, c e ≤ c f := by
    by_cases hi : i ∈ P.chosen
    · obtain ⟨e,he,hm⟩ := exists_min_image (P.allowed i) c ⟨P.reserved i,P.available i hi⟩
      exact ⟨e,fun _ => ⟨he,hm⟩⟩
    · exact ⟨P.reserved i,fun h => (hi h).elim⟩
  exact Classical.skolem.mp h

def repair (c : Vec n) := (P.repair_exists c).choose
theorem repair_mem (c : Vec n) (hi : i ∈ P.chosen) :
    P.repair c i ∈ P.allowed i := ((P.repair_exists c).choose_spec i hi).1

theorem repair_min (c : Vec n) (hi : i ∈ P.chosen) (he : e ∈ P.allowed i) :
    c (P.repair c i) ≤ c e := ((P.repair_exists c).choose_spec i hi).2 _ he

theorem closed_restore (c : Vec n) {A : Piece n} {J : Labels n}
    (hF : Closed A F) (hJ : Closed A J.val)
    (hmiss : ∀ i ∈ missed P.chosen P.allowed J, P.repair c i ∉ cutEdges A) :
    Closed A (copies P.chosen P.reserved) := by
  apply closed_copies.mpr
  refine P.cut_restore hF ?_
  intro i hi
  by_cases hh : Disjoint J (P.allowed i)
  · exact ⟨_,P.repair_mem c hi,hmiss i (mem_filter.mpr ⟨hi,hh⟩)⟩
  obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp hh
  exact ⟨e,he',hJ e he⟩

def saving (c x : Vec n) (i : ι) :=
  c (P.reserved i) - c (P.repair c i) * ∑ e ∈ cutEdges (P.witness i) \ P.allowed i, x e

theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unblocked : P.Unblocked) (hF : ∀ e ∈ F, ¬ e.IsDiag)
    (hconn : (support (F + copies P.chosen P.reserved)).Connected) :
    TourAt c (cost c (F + copies P.chosen P.reserved) + lpCost c x/2 -
      ∑ i ∈ P.chosen, P.saving c x i) := by
  refine reservation hn hc hx F P.chosen P.reserved (P.repair c) P.witness P.allowed
    (fun i => c (P.repair c i)) hF
    (fun _ hi => P.allowed_loopless hi (P.repair_mem c hi)) (fun _ _ => le_rfl)
    (fun _ hi => unblocked.odd hi) ?_
  intro J _ _
  refine connected_of_closed hconn fun A h => ?_
  obtain ⟨h,hMiss⟩ := closed_add.mp h
  obtain ⟨hF,hJ⟩ := closed_add.mp h
  exact closed_add.mpr ⟨hF,P.closed_restore c hF hJ (closed_copies.mp hMiss)⟩

end Strings
end Reservations.Paths
