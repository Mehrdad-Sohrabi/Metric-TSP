import Reservations.CloudAcyclicFrame
import Reservations.CloudKruskalPurchase

/-! Certificates for a variable ordinary schedule.  The certificate
involves only static forests in the current band.  All lower-band
paths are supplied by the replay induction. -/
noncomputable section
namespace Reservations.Incidence.Plan.SiteData.Variation
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Attachments Attachments.Connectors Ranked
open Bands.Schedules Bands.Schedules.Realized
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T Q : Labels n} {A : Finset (Fin L.m)}
  {ext : Fin L.m → Label n} {i j : Fin L.m} {e : Label n}
  {P : Plan n L.m} {D : SiteData P m k} (S : D.Variation)
  (W : Realized L T) (lev : Fin L.m → ℕ) (a : Fin k → Action)

/-- Static hypotheses for one action vector. -/
structure Progressive (A : Finset (Fin L.m)) (ext : Fin L.m → Label n) (Q : Labels n) : Prop where
  greedy : Bands.Greedy L.priorityKey T
  level_le : ∀ {i j}, (L.site i).level ≤ (L.site j).level → lev i ≤ lev j
  level_lt : ∀ {i j}, (L.site i).level < (L.site j).level → lev i < lev j
  cover : ∀ i : Fin L.m, (∃ j, D.ord j = i) ∨ (∃ l, D.site l = i)
  full_anchors : ∀ i ∈ A, ∃ l, a l = .on ∧ D.site l = i
  primary : ∀ l, L.Principal (D.site l)
  orbit : ∀ l, L.Ends (D.site l) (P.U (D.site l)) (P.W (D.site l))
  area : ∀ l, P.C (D.site l) = L.C (D.site l)
  base : ∀ e ∈ W.plan.G, L.stage e = 0 → e ∉ Q → e ∈ S.start
  extra : ∀ j, ¬L.Principal (D.ord j) → ∀ e ∈ W.more A ext (D.ord j), e ∈ S.start
  original : ∀ j, L.Principal (D.ord j) →
    S.first j = W.plan.a (D.ord j) ∧ S.second j = W.plan.b (D.ord j) ∧
    S.left j = W.plan.U (D.ord j) ∧ S.right j = W.plan.W (D.ord j) ∧
    S.principal j = W.plan.C (D.ord j)
  slots : ∀ j, ¬L.Principal (D.ord j) →
    S.first j = (W.order A ext (D.ord j)).mate ∧ S.second j = (W.order A ext (D.ord j)).link ∧
    S.left j = (W.order A ext (D.ord j)).U ∧ S.right j = (W.order A ext (D.ord j)).V ∧
    S.principal j = (W.order A ext (D.ord j)).C
  frame : FrameData (T:=T) Q A ext
  live : ∀ l, a l = .on → ConnectedEnds
    ((T ∩ d.F (L.site (D.site l)).level).val + {D.pair l} + {D.keepOn l} + {D.reserveOn l})
    (ext (D.site l))
  cross : ∀ l, a l = .on → ∃ X Y,
    Joined ((L.priorFrame T Q A ext (D.site l)).val + {D.pair l} + {D.keepOn l}) X ∧
    Joined ((L.priorFrame T Q A ext (D.site l)).val + {D.pair l} + {D.keepOn l}) Y ∧
    Links X Y (D.reserveOn l) ∧ ∀ f ∈ D.S l .on, Links X Y f
  left : ∀ l, a l = .offLeft → ∀ f ∈ D.S l (a l),
    Links (P.U (D.site l)) (P.W (D.site l) ∪ P.C (D.site l)) f
  right : ∀ l, a l = .offRight → ∀ f ∈ D.S l (a l),
    Links (P.W (D.site l)) (P.U (D.site l) ∪ P.C (D.site l)) f

variable {S W lev a} {G : Edges n} {b : ℕ}

theorem primary_parts (hT : Bands.Greedy L.priorityKey T) (pr : EndsJoined (T ∩ L.pre i).val G) :
    Joined G (L.U i) ∧ Joined G (L.V i) ∧ Joined G (L.C i) := by
  have reach {u v} (p : (edgeGraph (L.pre i)).Reachable u v) : (support G).Reachable u v := by
    rw [← hT.prefix_reach _ (L.pre_down i)] at p
    exact (preserves_of_endsJoined pr).reach p
  exact ⟨fun _ hu _ hv => reach (((L.U_cell i).reach hu hv).mono (edgeGraph_mono (L.lower_pre i))),
    fun _ hu _ hv => reach (((L.V_cell i).reach hu hv).mono (edgeGraph_mono (L.lower_pre i))),
    fun _ hu _ hv => reach (L.pre_reach_C hu hv)⟩

theorem primary_whole (hT : Bands.Greedy L.priorityKey T) (hp : L.Principal i)
    (whole : Joined G ((L.U i ∪ L.V i) ∪ L.C i)) :
    EndsJoined (entireStage L T i).val G := by
  intro e he u v ev
  subst e
  obtain ⟨ht,st⟩ := mem_filter.mp (show s(u,v) ∈ entireStage L T i from he)
  have bill : s(u,v) ∈ L.billing (d.s ((L.site i).level+1)) i :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨subset_edgeFinset_of_isSpanningTree hT.tree ht,
      (d.band_eq.mp (L.stage_spec st).1.1).2⟩,st⟩
  by_cases pair : s(u,v) ∈ betweenEdges (L.U i) (L.V i)
  · rcases mem_betweenEdges_pair.mp pair with h|h
    · exact whole _ (mem_union_left _ (mem_union_left _ h.1)) _
        (mem_union_left _ (mem_union_right _ h.2))
    exact whole _ (mem_union_left _ (mem_union_right _ h.2)) _
      (mem_union_left _ (mem_union_left _ h.1))
  have hit : s(u,v) ∈ betweenEdges (L.U i ∪ L.V i) (L.C i) := by
    rcases mem_union.mp (L.stage_spec st).1.2 with a|a
    · have h := principal_bills (t:=d.s ((L.site i).level+1)) hp
        (show L.U i ∈ (L.step i).ends from mem_insert_self ..)
        (mem_inter.mpr ⟨bill,mem_sdiff.mpr ⟨a,pair⟩⟩)
      obtain ⟨p,hp,q,hq,h⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,p,mem_union_left _ hp,q,hq,h⟩
    have h := principal_bills (t:=d.s ((L.site i).level+1)) hp
      (show L.V i ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _))
      (mem_inter.mpr ⟨bill,mem_sdiff.mpr ⟨a,pair⟩⟩)
    obtain ⟨p,hp,q,hq,h⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,p,mem_union_right _ hp,q,hq,h⟩
  rcases mem_betweenEdges_pair.mp hit with h|h
  · exact whole _ (mem_union_left _ h.1) _ (mem_union_right _ h.2)
  exact whole _ (mem_union_right _ h.2) _ (mem_union_left _ h.1)

theorem join_trial {U V C : Piece n} {p q : Label n} (u : Joined G U) (v : Joined G V)
    (c : Joined G C) (pp : p ∈ G) (pq : q ∈ G) (pair : Links U V p)
    (link : Links U C q ∨ Links V C q) : Joined G ((U ∪ V) ∪ C) := by
  refine joined_union_link (joined_union_link u v pp pair) c pq ?_
  rcases link with ⟨x,hx,y,hy,h⟩|⟨x,hx,y,hy,h⟩
  · exact ⟨x,mem_union_left _ hx,y,hy,h⟩
  exact ⟨x,mem_union_right _ hx,y,hy,h⟩

namespace Progressive
variable (V : S.Progressive W lev a A ext Q)
include V

theorem mon : Monotone lev := by
  intro i j h
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  rcases L.rank lt with t|⟨t,_⟩
  · exact V.level_le t.le
  exact V.level_le t.le

theorem kept (enter : S.Entered lev a G b) : W.Kept Q G :=
  fun _ h z off => enter.start (V.base _ h z off)

theorem cable (enter : S.Entered lev a G b) (hi : i ∈ A) (lt : firstSlot lev i < b)
    (past : EndsJoined (T ∩ d.F (L.site i).level).val G) : ConnectedEnds G (ext i) := by
  obtain ⟨l,on,rfl⟩ := V.full_anchors i hi
  have pass : EndsJoined ((T ∩ d.F (L.site (D.site l)).level).val + {D.pair l} +
      {D.keepOn l} + {D.reserveOn l}) G := by
    intro f hf u v eq
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hf
    rcases hf with ((h|rfl)|rfl)|rfl
    · exact past _ h u v eq
    · exact reach_of_mem (enter.pair_on on) eq
    · exact reach_of_mem (enter.kept_on on) eq
    exact reach_of_mem (enter.reserve_on on lt) eq
  exact fun _ _ eq => (preserves_of_endsJoined pass).reach (V.live l on _ _ eq)

theorem called (enter : S.Entered lev a G b) (lt : rowSlot lev i ≤ b) :
    Activated (T:=T) A ext G i :=
  fun _ hj eq => V.cable enter hj ((first_before lev (V.level_le eq.le)).trans_le lt)

theorem in_use (enter : S.Entered lev a G b) (lt : rowSlot lev i ≤ b)
    (pr : EndsJoined (T ∩ L.pre i).val G) :
    ∀ j ∈ A, (L.site j).level = (L.site i).level → ConnectedEnds G (ext j) := by
  intro j hj eq
  apply V.called enter lt j hj eq
  rw [eq]
  exact fun e he => pr e (inter_subset_inter (Subset.refl T) (L.lower_pre i) he)

end Progressive
end Reservations.Incidence.Plan.SiteData.Variation
#print axioms Reservations.Incidence.Plan.SiteData.Variation.Progressive.in_use
