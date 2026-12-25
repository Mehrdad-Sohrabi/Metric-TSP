import CloudWallCount
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Multiset correctness for the deterministic Kruskal contacts. -/
noncomputable section
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Spokes
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {J : Finset ℤ} {h : ℝ} {hh : h ∈ Set.Ioc 0 0.07204}
  {j : ℤ} {A : ∀ j, Board L j} {e : Edge L} {a : Entry} {E : List Entry}

theorem Fits.ticket_eq (v : Fits (A j) hh e a) :
    ticket (n+1) a = (e.1.val,e.2) := Prod.ext v.site v.child

theorem Fits.unique {k : ℤ} {f : Edge L} (v : Fits (A j) hh e a)
    (w : Fits (A k) hh f a) : j = k ∧ e = f := by
  have eq := Prod.mk.inj (v.ticket_eq.symm.trans w.ticket_eq)
  exact ⟨d.strict_price.injective (v.level.symm.trans w.level),Prod.ext (Fin.ext eq.1) eq.2⟩

namespace Stock
variable (stock : Stock J A hh E)
include stock

theorem correspondence (test : Entry → Bool) (D : ∀ _j : ℤ, Finset (Edge L))
    (sub : ∀ j ∈ J, D j ⊆ (A j).P.contacts)
    (test_eq : ∀ j ∈ J, ∀ a ∈ E, ∀ e, Fits (A j) hh e a → (test a = true ↔ e ∈ D j)) :
    Matches (E.filter test) ((univ : Finset ↥J).sigma (fun j => D j.val))
      (fun a z => Fits (A z.1.val) hh z.2 a) := by
  refine ⟨?_,?_,?_,?_,stock.unique.of_map.filter _⟩
  · intro a ha
    obtain ⟨m,p⟩ := List.mem_filter.mp ha
    obtain ⟨j,hj,e,v⟩ := stock.sound _ m
    exact ⟨⟨⟨j,hj⟩,e⟩,mem_sigma.mpr ⟨mem_univ _,(test_eq j hj a m e v).mp p⟩,v⟩
  · rintro ⟨j,e⟩ he
    have m : e ∈ D j.val := (mem_sigma.mp he).2
    obtain ⟨a,ha,v⟩ := stock.complete _ j.property e (sub _ j.property m)
    exact ⟨a,List.mem_filter.mpr ⟨ha,(test_eq _ j.property a ha e v).mpr m⟩,v⟩
  · rintro a _ ⟨j,e⟩ _ ⟨k,f⟩ _ v w
    obtain ⟨same,eq⟩ := Fits.unique v w
    exact Sigma.ext (Subtype.ext same) (heq_of_eq eq)
  intro a ha b hb z _ v w
  exact List.inj_on_of_nodup_map stock.unique (List.mem_filter.mp ha).1
    (List.mem_filter.mp hb).1 (v.ticket_eq.trans w.ticket_eq.symm)

theorem copies :
    Copies (forestEdges J A hh) ((purchases (n+1) E).map fun y => y.2.2) := by
  have v := stock.correspondence (choose (n+1) E) (fun j => ((A j).data hh).forest)
    (fun j _ e he => (mem_filter.mp (((A j).data hh).ranked.sub he)).1)
    (fun _ hj _ _ _ w => stock.choose_spec hj w)
  let g (z : Σ _ : ↥J, Edge L) : Edges (n+1) := {(A z.1.val).label z.2}
  let f (a : Entry) : Rows := [a.1.1.2.2]
  have hr : (purchases (n+1) E).map (fun y => y.2.2) =
      (E.filter (choose (n+1) E)).flatMap f := by
    simp only [purchases,forest,List.map_map,f,←List.map_eq_flatMap,Function.comp_def]
  rw [hr]
  have eq : forestEdges J A hh =
      ∑ z ∈ (univ : Finset ↥J).sigma (fun j => ((A j.val).data hh).forest), g z := by
    rw [forestEdges,sum_sigma]
    exact sum_congr rfl fun i _ => Incidence.Plan.SiteData.copies_eq_sum _ _
  rw [eq]
  exact v.copies (fun _ _ _ _ w => Copies.add w.named Copies.nil)
end Stock
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Stock.copies
