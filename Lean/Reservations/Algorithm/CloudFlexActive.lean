import CloudFlexPath
import CloudFlexScan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Correctness of simultaneous split filtering

The static table indexes the directions that reach this wall when its
strict ancestors are discarded. The same table suffices for every
retention and every split. Casting the two rational subtotals recovers
exactly the two strict tests in FlexOn.
-/
noncomputable section
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {A : Finset (Fin n)} {D : Cell} {K : Cells} {keep : Finset (Fin n) → Prop}
    (hn : 0 < n) (C : ChildTrees d)
    (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ) (r : Fin n)

structure Current (hn : 0 < n) (d : Bands c x) (A : Finset (Fin n))
    (K : Cells) (keep : Finset (Fin n) → Prop) : Prop where
  reads : ∀ E, keep E ↔ E = univ ∨ (∃ v, E = {v}) ∨ ∃ U ∈ K, members n U = E
  valid : ∀ E, keep E → E ∈ (ofBands d hn).sets
  wall : keep A

local notation "W" => paidWeights C por r

def reaching (A : Finset (Fin n)) : Finset (Rows C) :=
  univ.filter fun i => arrives hn (paidAdj C i.1) (W i.1) r i.2 A

def landing (i : Rows C) (B : Finset (Fin n)) :=
  massIn (paidAdj C i.1) (W i.1) r i.2 B

structure SignalFor (A : Finset (Fin n)) (i : Rows C) (q : Signal) : Prop where
  start : members n q.1.1 = sideOf (paidAdj C i.1) i.2
  opposite : members n q.1.2 = sideOf (paidAdj C i.1) (!i.2)
  shares : ∀ B ⊆ A, amountAt n q.2 B = landing C por r i B

def Static (A : Finset (Fin n)) (X : List Signal) : Prop :=
  ∃ (I : List (Rows C)) (label : Rows C → Signal), I.Nodup ∧
    I.toFinset = reaching hn C por r A ∧ X = I.map label ∧
      ∀ i ∈ I, SignalFor C por r A i (label i)

structure CutFor (S : WallSplit C A) (t : Split) : Prop where
  indices : t.1 = (S.a.val,S.a'.val)
  left : members n t.2.1 = regionSide C S.R S.a S.a'
  right : members n t.2.2 = regionSide C S.R S.a' S.a

def Cuts (A : Finset (Fin n)) (L : List Split) : Prop :=
  (∀ t ∈ L, ∃ S : WallSplit C A, CutFor C S t) ∧
  (∀ S : WallSplit C A, ∃ t ∈ L, CutFor C S t)

theorem Current.single (h : Current hn d A K keep) (i : Fin n) : keep {i} :=
  (h.reads _).mpr (.inr (.inl ⟨i,rfl⟩))

theorem Current.no_block (h : Current hn d A K keep)
    (hd : A.Nonempty) {U : Finset (Fin n)} (hu : ¬ univ ⊆ U) :
    (∀ E ∈ K, ¬ (A ⊂ members n E ∧ members n E ⊆ U)) ↔
      ∀ E ∈ (ofBands d hn).sets, A ⊂ E → E ⊆ U → ¬ keep E := by
  constructor
  · intro no E _ hE hU he
    rcases (h.reads E).mp he with rfl | ⟨i,rfl⟩ | ⟨q,hq,rfl⟩
    · exact hu hU
    · have hcard := card_lt_card hE
      rw [card_singleton] at hcard
      exact (not_lt.mpr hd.card_pos) hcard
    · exact no _ hq ⟨hE,hU⟩
  · rintro no E hE ⟨hs,hu⟩
    have he := (h.reads _).mpr (.inr (.inr ⟨E,hE,rfl⟩))
    exact no _ (h.valid _ he) hs hu he

variable {S : WallSplit C A} {t : Split} {i : Rows C} {q : Signal} {X : List Signal}

theorem effective_iff (hk : Current hn d A K keep) (hd : members n D = A)
    (ht : CutFor C S t) (hi : i ∈ reaching hn C por r A) (hq : SignalFor C por r A i q) :
    live n K D t q = true ↔ i ∈ flexDirs hn C por r keep A S.R S.a S.a' := by
  have hne : A.Nonempty := S.hR ▸ S.R.upper.nonempty
  have hl := regionSide_sub C S.R S.a S.a'
  have hr := regionSide_sub C S.R S.a' S.a
  rw [S.hR] at hl hr
  have hit := (mem_filter.mp hi).2
  rw [live_iff,hd,hq.start,ht.left,ht.right,hq.shares _ hl,hq.shares _ hr,
    hk.no_block hn hne (side_proper _ _)]
  simp only [flexDirs,mem_filter,mem_univ,true_and,FlexOn,landing,
    arrival_iff hn _ _ _ _ (hk.single hn) hk.wall hne,hit]

theorem chosen_spec (hk : Current hn d A K keep) (hd : members n D = A)
    (ht : CutFor C S t) (hx : Static hn C por r A X) :
    ∃ (I : List (Rows C)) (label : Rows C → Signal), I.Nodup ∧
      I.toFinset = flexDirs hn C por r keep A S.R S.a S.a' ∧
      chosen n K D X t = I.map label ∧
      ∀ i ∈ I, SignalFor C por r A i (label i) := by
  obtain ⟨J,f,hj,hJ,rfl,hf⟩ := hx
  let g := live n K D t ∘ f
  refine ⟨J.filter g,f,hj.filter _,?_,List.filter_map,?_⟩
  · ext i
    rw [List.mem_toFinset,List.mem_filter]
    have hmem : i ∈ J ↔ i ∈ reaching hn C por r A := by rw [← hJ,List.mem_toFinset]
    constructor
    · rintro ⟨hi,hg⟩
      exact (effective_iff hn C por r hk hd ht (hmem.mp hi) (hf _ hi)).mp hg
    · intro hi
      have hne : A.Nonempty := S.hR ▸ S.R.upper.nonempty
      have hst := (mem_filter.mp hi).2.1
      have hh : i ∈ reaching hn C por r A :=
        mem_filter.mpr ⟨mem_univ _,((arrival_iff hn _ _ _ _ (hk.single hn) hk.wall hne).mp hst).1⟩
      exact ⟨hmem.mpr hh,(effective_iff hn C por r hk hd ht hh (hf _ (hmem.mpr hh))).mpr hi⟩
  · exact fun i hi => hf i (List.mem_filter.mp hi).1

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.chosen_spec
