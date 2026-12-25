import Reservations.CloudJointClock

/-!
# Replaying the tree paths at the actual restoration time

The test graph at an active connector can use every pair link from
a strictly lower band, even if that pair was removed. For each link,
its endpoints are connected by edges that have already been restored.
-/
noncomputable section
namespace Reservations.Incidence.Plan.SiteData
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {n M m k : ℕ} {P : Plan n M} (D : SiteData P m k) (lev : Fin M → ℕ)

/-- The static graph for an active crossing, with the two links of every
strictly lower pair made available. -/
def lowerPrevious (orig : Fin M → Label n) (l : Fin k) : Edges n :=
  D.base + copies (univ.filter fun j => D.site j < D.site l) D.e +
    copies (univ.filter fun j => lev j < lev (D.site l)) P.a +
    copies (univ.filter fun j => lev j < lev (D.site l)) orig

def lowerFrame (orig : Fin M → Label n) (l : Fin k) : Edges n :=
  D.lowerPrevious lev orig l + {D.pair l} + {D.keepOn l}

def LowerCrossing (orig : Fin M → Label n) (l : Fin k) : Prop :=
  ∃ X Y, Joined (D.lowerFrame lev orig l) X ∧ Joined (D.lowerFrame lev orig l) Y ∧
    Links X Y (D.reserveOn l) ∧ Links X Y (D.e l) ∧ ∀ f ∈ D.S l .on, Links X Y f

/-- A band certificate uses only the original before-graph at each row.
If a displaced edge is used at a row, its connector belongs to this
band or a lower one. -/
structure Staged (orig : Fin M → Label n) : Prop where
  mon : Monotone lev
  cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j)
  cross : ∀ l, D.LowerCrossing lev orig l
  old : ∀ i, orig i = P.b i ∨ orig i = P.alt i
  parts : ∀ i, ∃ G : Edges n, Joined G (P.U i) ∧ Joined G (P.W i) ∧ Joined G (P.C i) ∧
    (∀ f ∈ G, f ∈ before P.G P.a orig i) ∧ (∀ l, D.e l ∈ G → lev (D.site l) ≤ lev i)

def ConnectedEnds (G : Edges n) (f : Label n) :=
  ∀ u v, f = s(u,v) → (support G).Reachable u v

/-- Original links already simulated in the test graph. -/
structure Replayed (a : Fin k → Action) (G : Edges n) (b : ℕ) : Prop where
  active : ∀ l, a l = .on → firstSlot lev (D.site l) < b → ConnectedEnds G (D.e l)
  pair : ∀ i, rowSlot lev i < b → ConnectedEnds G (P.a i)
  second : ∀ i, rowSlot lev i < b → ConnectedEnds G (P.b i) ∧ ConnectedEnds G (P.alt i)

variable {D lev} {a : Fin k → Action} {G : Edges n} {b : ℕ}

namespace Entered
theorem base (h : D.Entered lev a G b) {f : Label n} (hf : f ∈ D.base) : f ∈ G :=
  h.core (D.start_mem_core (Multiset.mem_add.mpr (.inl hf)))

theorem off (h : D.Entered lev a G b) {l : Fin k} (hoff : a l ≠ .on) : D.e l ∈ G := by
  apply h.core
  apply D.start_mem_core
  refine Multiset.mem_add.mpr (.inr (Multiset.mem_sum.mpr ⟨l,mem_univ _,?_⟩))
  cases hs : a l
  · exact absurd hs hoff
  · simp [offE]
  · simp [offE]

theorem onPair (h : D.Entered lev a G b) {l : Fin k} (hl : a l = .on) :
    D.pair l ∈ G :=
  h.core (Multiset.mem_add.mpr (.inr
    (mem_copies.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩,rfl⟩)))

theorem priorPair (h : D.Entered lev a G b) {l : Fin k} (lt : rowSlot lev (D.site l) < b) :
    P.a (D.site l) ∈ G := by
  by_cases on : a l = .on
  · exact h.onPair on
  have r := h.link l (by simpa [ticket,on] using lt)
  cases hs : a l <;> rw [hs] at r
  · exact absurd hs on
  · exact r
  · exact r

end Entered

namespace Staged
variable {orig : Fin M → Label n} (V : D.Staged lev orig)
include V

theorem activeFrame (enter : D.Entered lev a G b) {l : Fin k}
    (on : a l = .on) (past : D.Replayed lev a G (firstSlot lev (D.site l))) :
    EndsJoined (D.lowerFrame lev orig l) G := by
  intro f hf u v eq
  unfold lowerFrame lowerPrevious at hf
  simp only [Multiset.mem_add] at hf
  rcases hf with ((((hf|hf)|hf)|hf)|hf)|hf
  · exact reach_of_mem (enter.base hf) eq
  · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
    by_cases hj' : a j = .on
    · exact past.active j hj' (first_strict lev V.mon (mem_filter.mp hj).2) u v eq
    exact reach_of_mem (enter.off hj') eq
  · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
    exact past.pair j (row_before lev (mem_filter.mp hj).2) u v eq
  · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
    have sec := past.second j (row_before lev (mem_filter.mp hj).2)
    rcases V.old j with h|h
    · exact sec.1 u v (h.symm.trans eq)
    exact sec.2 u v (h.symm.trans eq)
  · exact reach_of_mem (enter.onPair on) ((Multiset.mem_singleton.mp hf).symm.trans eq)
  · have mem := enter.core (D.fixed_mem_core a l)
    rw [on] at mem
    exact reach_of_mem mem ((Multiset.mem_singleton.mp hf).symm.trans eq)

theorem rowParts (enter : D.Entered lev a G b) {i : Fin M}
    (past : D.Replayed lev a G (rowSlot lev i)) :
    Joined G (P.U i) ∧ Joined G (P.W i) ∧ Joined G (P.C i) := by
  obtain ⟨H,U,W,C,sub,prior⟩ := V.parts i
  have ends : EndsJoined H G := by
    intro f hf u v eq
    have h := sub f hf
    unfold before at h
    rcases Multiset.mem_add.mp h with h|h
    · rcases Multiset.mem_add.mp h with h|h
      · rw [D.split] at h
        rcases Multiset.mem_add.mp h with h|h
        · exact reach_of_mem (enter.base h) eq
        obtain ⟨l,_,rfl⟩ := mem_copies.mp h
        by_cases on : a l = .on
        · exact past.active l on (first_before lev (prior l hf)) u v eq
        exact reach_of_mem (enter.off on) eq
      · obtain ⟨j,hj,rfl⟩ := mem_copies.mp h
        exact past.pair j (row_strict lev V.mon (mem_Iio.mp hj)) u v eq
    · obtain ⟨j,hj,rfl⟩ := mem_copies.mp h
      have sec := past.second j (row_strict lev V.mon (mem_Iio.mp hj))
      rcases V.old j with h|h
      · exact sec.1 u v (h.symm.trans eq)
      exact sec.2 u v (h.symm.trans eq)
  exact ⟨joined_of_endsJoined U ends,joined_of_endsJoined W ends,joined_of_endsJoined C ends⟩

theorem replay (enter : D.Entered lev a G b) :
    ∀ t ≤ b, D.Replayed lev a G t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    constructor
    · intro l on lt u v eq
      obtain ⟨X,Y,hX,hY,hres,hdisp,_⟩ := V.cross l
      have ends := V.activeFrame enter on (ih _ lt (lt.le.trans ht))
      have mem := enter.link l (by simpa [ticket,on] using lt.trans_le ht)
      rw [on] at mem
      exact reach_through (joined_of_endsJoined hX ends) (joined_of_endsJoined hY ends)
        mem hres hdisp eq
    · intro i lt u v eq
      rcases V.cover i with ⟨j,rfl⟩|⟨l,rfl⟩
      · exact reach_of_mem (enter.ordinary j (lt.trans_le ht)).1 eq
      exact reach_of_mem (enter.priorPair (lt.trans_le ht)) eq
    · intro i lt
      have hb : ConnectedEnds G (P.b i) := by
        intro u v eq
        rcases V.cover i with ⟨j,rfl⟩|⟨l,rfl⟩
        · exact reach_of_mem (enter.ordinary j (lt.trans_le ht)).2 eq
        obtain ⟨hU,hW,hC⟩ := V.rowParts enter (ih _ lt (lt.le.trans ht))
        have hfix := enter.core (D.fixed_mem_core a l)
        cases h : a l
        · rw [h] at hfix
          exact reach_through hW hC hfix (D.keepOn_link l) (P.second _) eq
        · rw [h] at hfix
          exact reach_of_mem hfix eq
        · rw [h] at hfix
          have hUW : Joined G (P.W (D.site l) ∪ P.U (D.site l)) :=
            joined_union_link hW hU (enter.priorPair (lt.trans_le ht)) (by
              obtain ⟨p,hp,q,hq,h⟩ := P.pair (D.site l)
              exact ⟨q,hq,p,hp,h.trans Sym2.eq_swap⟩)
          have lalt : Links (P.W (D.site l) ∪ P.U (D.site l)) (P.C (D.site l))
              (P.alt (D.site l)) := by
            obtain ⟨p,hp,q,hq,h⟩ := P.allowed _ _ (P.cheap (D.site l))
            exact ⟨p,mem_union_right _ hp,q,hq,h⟩
          have lb : Links (P.W (D.site l) ∪ P.U (D.site l)) (P.C (D.site l))
              (P.b (D.site l)) := by
            obtain ⟨p,hp,q,hq,h⟩ := P.second (D.site l)
            exact ⟨p,mem_union_left _ hp,q,hq,h⟩
          exact reach_through hUW hC hfix lalt lb eq
      refine ⟨hb,?_⟩
      have ha : P.a i ∈ G := by
        rcases V.cover i with ⟨j,rfl⟩|⟨l,rfl⟩
        · exact (enter.ordinary j (lt.trans_le ht)).1
        exact enter.priorPair (lt.trans_le ht)
      obtain ⟨hU,hW,hC⟩ := V.rowParts enter (ih _ lt (lt.le.trans ht))
      have hUW := joined_union_link hU hW ha (P.pair i)
      obtain ⟨u,hu,v,hv,he⟩ := P.second i
      obtain ⟨x,hx,y,hy,he'⟩ := P.allowed i _ (P.cheap i)
      have path := ((hUW x (mem_union_left _ hx) u (mem_union_right _ hu)).trans
        (hb u v he)).trans (hC v hv y hy)
      intro p q eq
      rcases Sym2.eq_iff.mp (eq.symm.trans he') with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact path
      exact path.symm

theorem connected (a : Fin k → Action) : (support (D.product a)).Connected := by
  apply D.conn_of_lost a V.cover
  · intro l _
    exact ((V.replay (D.entered_full lev a (rowSlot lev (D.site l) + 1)) _ le_rfl).second _
      (Nat.lt_succ_self _)).1
  · intro l on
    exact (V.replay (D.entered_full lev a (firstSlot lev (D.site l) + 1)) _ le_rfl).active _
      on (Nat.lt_succ_self _)

theorem ordinary (a : Fin k → Action) (j : Fin m) :
    Joined (D.atRow lev a j) (P.U (D.ord j)) ∧
    Joined (D.atRow lev a j) (P.W (D.ord j)) ∧
    Joined (D.atRow lev a j) (P.C (D.ord j)) := by
  have e := D.entered_row lev a V.mon j
  exact V.rowParts e (V.replay e _ le_rfl)

theorem inactive {l : Fin k} (off : a l ≠ .on) :
    Joined (D.atSite lev a l) (P.U (D.site l)) ∧
    Joined (D.atSite lev a l) (P.W (D.site l)) ∧
    Joined (D.atSite lev a l) (P.C (D.site l)) := by
  have e := D.entered_site lev a V.mon l
  apply V.rowParts e
  exact V.replay e _ (by simp [ticket,off])

theorem active {l : Fin k} (on : a l = .on) :
    EndsJoined (D.lowerFrame lev orig l) (D.atSite lev a l) := by
  have e := D.entered_site lev a V.mon l
  exact V.activeFrame e on (V.replay e _ (by simp [ticket,on]))

end Staged
end Reservations.Incidence.Plan.SiteData
