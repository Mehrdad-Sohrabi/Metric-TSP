import CloudCoverChain
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Attach the opposite head to each channel, keeping the position
of the channel in the original list. Non-unique printed channel data
cannot be used for the lookup. -/
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Bands Grid Cover Twins
open SmallCut Flex MetricTSP
set_option maxHeartbeats 1800000
set_option maxRecDepth 8700

abbrev Pack := (Cell × Cell) × Cell

def reverseChannel (p : PaidInput) (q : Route) : Cell :=
  ((paidRow p q).getD 0 ([],[])).2

def bindBack (p : PaidInput) (q : Route) : Pack :=
  (paidChannel p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 q,reverseChannel p q)

def binder (p : FeedInput) : List Pack :=
  p.1.2.map (bindBack p.1) ++
    (freeEdges (p.1.1.1.1.1,p.2.1) p.2.2).map (fun v => (v,v.2))

def backHeads (p : FeedInput) : Flex.Cells := (binder p).map Prod.snd

theorem binder_fst (p : FeedInput) : (binder p).map Prod.fst = (feed p).2 := by
  simp only [binder,List.map_append,List.map_map,Function.comp_def,bindBack,List.map_id']
  rfl

noncomputable section
open scoped Classical
def stitch {l k : ℕ} (f : Dir (Fin l) → Pack)
    (g : Dir (Fin k) → Pack) (t : Dir (Fin (l+k))) : Pack :=
  Fin.addCases (fun j => f (j,t.2)) (fun j => g (j,t.2)) t.1

theorem stitch_list {l k : ℕ} {f : Dir (Fin l) → Pack}
    {g : Dir (Fin k) → Pack} {A B : List Pack} (hf : Lists A f) (hg : Lists B g) :
    Lists (A ++ B) (stitch f g) := by
  let e : Dir (Fin l) ⊕ Dir (Fin k) ≃ Dir (Fin (l+k)) :=
    (Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl Bool))
  have enum : Lists (univ : Finset (Dir (Fin (l+k)))).toList e := by
    apply lists_of_nodup (Finset.nodup_toList _) e.injective
    intro t
    exact iff_of_true (by simp) (e.surjective t)
  have he : (fun i => stitch f g (e i)) = Sum.elim f g := by
    funext i
    rcases i with ⟨j,b⟩|⟨j,b⟩
    · change stitch f g (Fin.castAdd k j,b) = _
      simp [stitch]
    · change stitch f g (Fin.natAdd l j,b) = _
      simp [stitch]
  have hp := enum.map (stitch f g)
  rw [he] at hp
  unfold Lists at hp ⊢
  have hs : Lists (A ++ B) (Sum.elim f g) := sum_lists hf hg
  unfold Lists at hs
  exact hs.trans hp.symm


theorem map_pair {α : Type} [Fintype α] {f : α → Pack} {p : FeedInput}
    (h : Lists (binder p) f) :
    ∃ a : α ≃ Fin (feed p).2.length, ∀ i,
      (feed p).2.getD (a i).val ([],[]) = (f i).1 ∧
      (backHeads p).getD (a i).val [] = (f i).2 := by
  obtain ⟨b,hb⟩ := h.number (([],[]),[])
  have e : (binder p).length = (feed p).2.length := by rw [←binder_fst,List.length_map]
  let a := b.trans (finCongr e)
  refine ⟨a,fun i => ?_⟩
  change (feed p).2.getD (b i).val ([],[]) = _ ∧ (backHeads p).getD (b i).val [] = _
  rw [←binder_fst,backHeads,←hb i]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem (b i).isLt,
    Option.map_some,Option.getD_some,and_self]
end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.map_pair
