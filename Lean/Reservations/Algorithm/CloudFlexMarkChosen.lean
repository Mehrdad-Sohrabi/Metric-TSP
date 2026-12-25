import CloudFlexMarkScan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The polynomial marker choice satisfies the full pricing test -/
noncomputable section
namespace Reservations.Paper.Cable.Fresh
open MetricTSP TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Marker Flex
open Manuscript.Sparse.Shore

set_option maxHeartbeats 1450000
set_option maxRecDepth 9600

theorem first_spec {t : Strip} {D : Rows} (ne : D ≠ []) :
    first t D ∈ D ∧ ((∃ e ∈ D, hit t.2.2 e = true) → hit t.2.2 (first t D) = true) := by
  cases h : D.filter (hit t.2.2) with
  | nil =>
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil D ne
    rw [first,h,List.nil_append]
    exact ⟨Receipt.head_mem default e he,fun ⟨f,hf,k⟩ =>
      False.elim (List.filter_eq_nil_iff.mp h _ hf k)⟩
  | cons a l =>
    have ha := List.mem_filter.mp (show a ∈ D.filter (hit t.2.2) by simp [h])
    rw [first,h]
    exact ⟨ha.1,fun _ => ha.2⟩

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {path : Fin L.m → Labels (n+1)} {S : Finset (Fin L.m)} {h : ℝ}
  {R : Lifted.Portfolio W S h path} {A : Cache} {t : Strip} {i : Fin L.m}

namespace Reads
variable (ok : Reads R A)
include ok

theorem choose (i : Fin L.m) (hi : i ∈ S) (add : Adds path S i) :
    ∃ e, Names e ((displaced (n+1) L.m A).getD i.val default) ∧
      newAt path S i e ∧ (Exclusive path S i → e ∈ cutEdges (endCell R i hi)) := by
  let t := lookup A i.val
  have row : ForSite R i hi t := ok.found i hi
  have haveOne := (ok.exists_iff row).mpr add
  rw [unspent,Bool.not_eq_true',←Bool.not_eq_true,List.isEmpty_iff] at haveOne
  let D := choices (n+1) A t
  obtain ⟨mem,cross⟩ := first_spec (t:=t) (D:=D) haveOne
  obtain ⟨l,r⟩ := (indices_iff ..).mp (List.mem_filter.mp mem).1
  let u : Fin (n+1) := ⟨(first t D).1,l⟩
  let v : Fin (n+1) := ⟨(first t D).2,r⟩
  refine ⟨s(u,v),⟨u,v,rfl,?_⟩,(ok.fresh_iff row u v).mp mem,?_⟩
  · simp [displaced,List.getD_eq_getElem?_getD,i.isLt]
    rfl
  intro solo
  apply (hit_spec row.terminal u v).mp
  apply cross
  obtain ⟨e,he,cut⟩ := exits (R.min i hi)
  induction e using Sym2.ind with
  | _ a b =>
    exact ⟨_,(ok.fresh_iff row a b).mpr ⟨he,solo _ he⟩,(hit_spec row.terminal a b).mpr cut⟩

theorem chosen (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (off : R.Outside) :
    ∃ f, Lifted.Picked R (freshSites S path) f ∧
      (∀ i ∈ freshSites S path, Exclusive path S i →
        Route.Fits L i (Route.lifted W i h) (path i) (f i)) ∧
      ∀ i ∈ freshSites S path, Names (f i) ((displaced (n+1) L.m A).getD i.val default) := by
  choose! f label good extra using ok.choose
  have k := picked R hT full off f (fun i hi ha =>
    ⟨(good i hi ha).1,(good i hi ha).2,extra i hi ha⟩)
  exact ⟨f,k.1,k.2,fun i hi => label _ (mem_filter.mp hi).1 (mem_filter.mp hi).2⟩

end Reads

theorem generate {pay : Fin L.m → ℝ}
    (R : Lifted.Portfolio W (nearSites L pay) 0.025 path)
    (ok : Reads R A) (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (off : R.Outside) :
    ∃ M : MarkerInput W pay,
      (∀ i : Fin L.m, i.val ∈ selected (n+1) A ↔ i ∈ M.pick.selection.sites) ∧
      ∀ i ∈ M.pick.selection.sites, Names (M.pick.selection.edge i)
         ((displaced (n+1) L.m A).getD i.val default) := by
  obtain ⟨f,p,fit,labels⟩ := ok.chosen hT full off
  exact ⟨⟨path,R,freshSites _ _,f,p,weight R hT full,fit⟩,ok.selection,labels⟩

end Reservations.Paper.Cable.Fresh
#print axioms Reservations.Paper.Cable.Fresh.generate

