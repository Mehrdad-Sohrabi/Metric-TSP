import Reservations.Disjoint

/-!
# Simultaneous exterior exchanges on a hierarchy

A move deletes some original copies, adds nonreserved copies, and may
reserve one edge. The original labels deleted by different levels are
disjoint. An internal path destroyed by another level can be rerouted
entirely inside a strictly smaller region. The proof uses induction on
region size and applies even if only some levels reserve an edge.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1200000

variable {n : ℕ} {ι : Type} {c x : Vec n} {G H : Edges n}
    {D : Finset ι} {P U : ι → Shore n}

structure Move (n : ℕ) where
  del : Edges n
  add : Edges n
  edge : Label n
  hold : Bool

namespace Move
variable (m : Move n)
def held := if m.hold then ({m.edge} : Edges n) else 0

def gain (c x : Vec n) (P U : Shore n) :=
  cost c m.del - cost c (m.add + m.held) +
    if m.hold then c m.edge * (1 - pairSum x U Pᶜ) else 0

structure Sound (G : Edges n) (P U : Shore n) : Prop where
  sub : m.del ≤ G
  rem : ∀ f ∈ m.del, f ∈ inner P U
  ins : ∀ f ∈ m.add, f ∈ internalEdges P
  free : m.hold → ∀ f ∈ G - m.del, f ∉ inner P U
  clear : m.hold → ∀ f ∈ m.add, f ∉ inner P U
  link : m.hold → m.edge ∈ inner P U
  span : Spans (G - m.del + m.add + m.held) P

end Move

def tagged (D : Finset ι) (m : ι → Move n) := D.filter fun i => (m i).hold
def result (G : Edges n) (D : Finset ι) (m : ι → Move n) :=
  edited G D (fun i => (m i).del) (fun i => (m i).add)

def assembled (G : Edges n) (D : Finset ι) (m : ι → Move n) :=
  result G D m + copies (tagged D m) (fun i => (m i).edge)

theorem nested_owner (h : Hierarchy D P U) {i j : ι} (hi : i ∈ D) (hj : j ∈ D)
    (hne : i ≠ j) {f : Label n} (he : f ∈ inner (P j) (U j))
    (hin : f ∈ internalEdges (P i)) : P j ⊂ P i ∧ f ∉ cutEdges (U i) := by
  obtain ⟨hcut,hj'⟩ := mem_inter.mp he
  rcases h.apart i hi j hj hne with h | ⟨hsmall,hside⟩ | ⟨_,hside⟩
  · exact (disjoint_left.mp (disjoint_internalEdges h) hin hj').elim
  · exact ⟨hsmall,side_no_cross hside hj'⟩
  · exact (side_no_cross hside hin hcut).elim

theorem nested_unique (h : Hierarchy D P U) {i j : ι} (hi : i ∈ D) (hj : j ∈ D)
    (hne : i ≠ j) {f : Label n} (he : f ∈ inner (P i) (U i)) :
    f ∉ inner (P j) (U j) := fun hj' =>
  (nested_owner h hi hj hne hj' (mem_inter.mp he).2).2 (mem_inter.mp he).1

variable {m : ι → Move n}

theorem del_le (h : Hierarchy D P U) (hs : ∀ i ∈ D, (m i).Sound G (P i) (U i)) :
    (∑ i ∈ D, (m i).del) ≤ G := by
  refine sub_many D _ (fun i hi => (hs i hi).sub) ?_
  intro i hi j hj hne f hf hf'
  exact nested_unique h hi hj hne ((hs i hi).rem _ hf) ((hs j hj).rem _ hf')

theorem lift_paths {A : Shore n} (hs : Spans G A)
    (step : ∀ a b, (localGraph G A).Adj a b → (localGraph H A).Reachable a b) :
    Spans H A := by
  intro a ha b hb
  obtain ⟨p⟩ := hs a ha b hb
  clear ha hb
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih => exact (step _ _ h).trans ih

theorem assembled_spans (h : Hierarchy D P U)
    (hs : ∀ i ∈ D, (m i).Sound G (P i) (U i)) (i : ι) (hi : i ∈ D) :
    Spans (assembled G D m) (P i) := by
  classical
  induction i using WellFounded.induction
    (measure (fun i => (P i).card)).wf with
  | h i ih =>
    refine lift_paths (hs i hi).span ?_
    intro a b had
    have hin : s(a,b) ∈ internalEdges (P i) := had.1.2
    have ok (ha : s(a,b) ∈ assembled G D m) :
        (localGraph (assembled G D m) (P i)).Reachable a b :=
      (show (localGraph (assembled G D m) (P i)).Adj a b from
        ⟨⟨ha,hin⟩,had.ne⟩).reachable
    have hm : s(a,b) ∈ G - (m i).del + (m i).add + (m i).held := had.1.1
    simp only [Multiset.mem_add] at hm
    rcases hm with (hF|hA)|hE
    · by_cases hh : ∃ j ∈ D, j ≠ i ∧ s(a,b) ∈ (m j).del
      · obtain ⟨j,hj,hji,hf⟩ := hh
        have he := (hs j hj).rem _ hf
        obtain ⟨hlt,_⟩ := nested_owner h hi hj hji.symm he hin
        obtain ⟨_,ha,hb⟩ := mem_internalEdges_pair.mp (mem_inter.mp he).2
        apply (ih j (card_lt_card hlt) hj a ha b hb).mono
        intro u v hv
        exact ⟨⟨hv.1.1,internalEdges_mono hlt.1 hv.1.2⟩,hv.ne⟩
      · apply ok
        exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
          (preserve D _ (del_le h hs) hi hF (fun j hj hne hf => hh ⟨j,hj,hne,hf⟩)))))
    · exact ok (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
        (.inr ((mem_some D _).mpr ⟨i,hi,hA⟩)))))
    · by_cases he : (m i).hold
      · have eq : s(a,b) = (m i).edge := by simpa [Move.held,he] using hE
        exact ok (Multiset.mem_add.mpr (.inr
          (mem_copies.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,eq.symm⟩)))
      · simp [Move.held,he] at hE

/-- An ancestor may not add an edge internal to a selected descendant. -/
def Shielded (D : Finset ι) (P : ι → Shore n) (m : ι → Move n) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, P i ⊂ P j → ∀ f ∈ (m j).add, f ∉ internalEdges (P i)

theorem assembled_ready (h : Hierarchy D P U)
    (hs : ∀ i ∈ D, (m i).Sound G (P i) (U i)) (protect : Shielded D P m)
    (odd : ∀ i ∈ D, (m i).hold → Odd (count (result G D m) (outer (P i) (U i))))
    (hg : (RecursiveTSP.Pricing.support G).Connected) (hl : ∀ f ∈ G, ¬ f.IsDiag) :
    Ready (result G D m) (tagged D m) P U (fun i => (m i).edge) := by
  have span := assembled_spans h hs
  have sub := del_le h hs
  refine ⟨⟨fun i hi => h.child i (mem_filter.mp hi).1,
    fun i hi j hj => h.apart i (mem_filter.mp hi).1 j (mem_filter.mp hj).1⟩,
    ?_,?_,fun i hi => span i (mem_filter.mp hi).1,
    fun i hi => (hs i (mem_filter.mp hi).1).link (mem_filter.mp hi).2,?_,
    fun i hi => odd i (mem_filter.mp hi).1 (mem_filter.mp hi).2⟩
  · intro f hf
    rcases Multiset.mem_add.mp hf with h|h
    · exact hl f (Multiset.mem_of_le (Multiset.sub_le_self _ _) h)
    · obtain ⟨j,hj,hf⟩ := (mem_some D _).mp h
      exact (mem_internalEdges.mp ((hs j hj).ins _ hf)).1
  · refine replace_many hg span fun f hf => ?_
    have hf' : f ∈ G - (∑ i ∈ D, (m i).del) + (∑ i ∈ D, (m i).del) := by
      rw [Multiset.sub_add_cancel sub]
      exact hf
    rcases Multiset.mem_add.mp hf' with h|h
    · exact .inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h))))
    · obtain ⟨j,hj,hf⟩ := (mem_some D _).mp h
      exact .inr ⟨j,hj,(mem_inter.mp ((hs j hj).rem _ hf)).2⟩
  · intro i hi f hf
    obtain ⟨hi,hhold⟩ := mem_filter.mp hi
    rcases Multiset.mem_add.mp hf with hF|hA
    · have sub' : G - (∑ j ∈ D, (m j).del) ≤ G - (m i).del := by
        apply Multiset.le_iff_count.mpr
        intro u
        rw [Multiset.count_sub,Multiset.count_sub,count_many]
        exact Nat.sub_le_sub_left (single_le_sum (f := fun i => Multiset.count u (m i).del)
          (fun _ _ => Nat.zero_le _) hi) _
      exact (hs i hi).free hhold f (Multiset.mem_of_le sub' hF)
    · obtain ⟨j,hj,hf⟩ := (mem_some D _).mp hA
      by_cases hij : i = j
      · subst j; exact (hs i hi).clear hhold _ hf
      intro hin
      have lt := (nested_owner h hj hi (Ne.symm hij) hin ((hs j hj).ins _ hf)).1
      exact protect i hi j hj lt f hf (mem_inter.mp hin).2

theorem held_sum (m : ι → Move n) (D : Finset ι) :
    (∑ i ∈ D, (m i).held) = copies (tagged D m) (fun i => (m i).edge) := by
  unfold tagged
  simp only [Move.held,← sum_filter]
  induction (D.filter fun i => (m i).hold) using Finset.induction_on with
  | empty => simp [copies]
  | @insert i s hi ih =>
    rw [sum_insert hi,ih]
    simp [copies,insert_val_of_notMem hi]

theorem assembled_tour (h : Hierarchy D P U)
    (hs : ∀ i ∈ D, (m i).Sound G (P i) (U i)) (protect : Shielded D P m)
    (odd : ∀ i ∈ D, (m i).hold → Odd (count (result G D m) (outer (P i) (U i))))
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hg : (RecursiveTSP.Pricing.support G).Connected) (hl : ∀ f ∈ G, ¬ f.IsDiag) :
    TourAt c (cost c G + lpCost c x / 2 - ∑ i ∈ D, (m i).gain c x (P i) (U i)) := by
  obtain ⟨v,W,hw,hc'⟩ := (assembled_ready h hs protect odd hg hl).tour hn hc hx
  have eq : cost c (result G D m + copies (tagged D m) (fun i => (m i).edge)) =
      cost c (G - ∑ i ∈ D, (m i).del) + ∑ i ∈ D, cost c ((m i).add + (m i).held) := by
    unfold result edited
    rw [add_assoc,← held_sum,cost_add,← cost_sum,sum_add_distrib]
  have old := congrArg (cost c) (Multiset.sub_add_cancel (del_le h hs))
  rw [cost_add,cost_sum] at old
  rw [eq,tagged,sum_filter] at hc'
  simp only [Move.gain,sum_add_distrib,sum_sub_distrib]
  exact ⟨v,W,hw,by linarith only [old,hc']⟩

end Reservations.Exterior.Exchange
