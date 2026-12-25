import CloudWallEdit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The realized edited multiset follows by summing the local replacement
certificates over the unique announcing entries. -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Spokes
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000
set_option quotPrecheck false

def edits (b : Trial) (E : List Entry) :=
  let x := calls b E
  let removed := x.flatMap fun a => lost a (service b E a)
  let added := x.flatMap fun a => replaced a (service b E a)
  keepBase b.1.1.2 removed ++ added

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {J : Finset ℤ} {h : ℝ} {hh : h ∈ Set.Ioc 0 0.07204}
  {A : ∀ j, Board L j} {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
  {b : Trial} {E : List Entry} {Y : ℤ → Piece (n+1) → Labels (n+1)}

theorem gather_records (F : ContactFamily L T) (Y : ℤ → Piece (n+1) → Labels (n+1))
    {P : Entry → F.Index → Prop} (m : Matches E univ P) (f : Entry → Rows)
    (ok : ∀ a r, P a r → Records (F.deleted Y r.1.val r.2.val) (f a)) :
    Records (F.deletedAll Y) (E.flatMap f) := by
  intro u v
  rw [List.mem_flatMap,ContactFamily.deletedAll,mem_biUnion]
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨r,_,p⟩ := m.sound a ha
    exact ⟨_,r.1.property,mem_biUnion.mpr ⟨_,r.2.property,(ok a r p u v).mp h⟩⟩
  rintro ⟨j,hj,q⟩
  obtain ⟨K,hK,hit⟩ := mem_biUnion.mp q
  let r : F.Index := ⟨⟨j,hj⟩,⟨K,hK⟩⟩
  obtain ⟨a,ha,p⟩ := m.complete r (mem_univ _)
  exact ⟨a,ha,(ok a r p u v).mpr hit⟩

theorem gather_added (F : ContactFamily L T) (Y : ℤ → Piece (n+1) → Labels (n+1))
    {P : Entry → F.Index → Prop} (m : Matches E univ P) (f : Entry → Rows)
    (ok : ∀ a r, P a r → Copies (F.added Y r.1.val r.2.val).val (f a)) :
    Copies (∑ j ∈ F.levels, ∑ K ∈ F.pieces j, (F.added Y j K).val) (E.flatMap f) := by
  let p (j : ℤ) (K : Piece (n+1)) := (F.added Y j K).val
  have eq : (∑ r : F.Index, p r.1.val r.2.val) =
      ∑ j ∈ F.levels, ∑ K ∈ F.pieces j, p j K := by
    rw [Fintype.sum_sigma,←sum_coe_sort F.levels (fun j => ∑ K ∈ F.pieces j, p j K)]
    exact sum_congr rfl fun j _ => sum_coe_sort (F.pieces j) (p j)
  rw [←eq]
  exact m.copies (fun a _ r _ h => ok a r h)

namespace Stock
variable (stock : Stock J A hh E) (ok : OldRows.Good W b.1) (sim : Simulates d J h b.2)
include stock ok sim

theorem edits_spec (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) :
    let F := family J A hh hc hT
    ∃ Y, Assembly.Discount.Cutoff.Valid F Y ∧
      cost (Windows.clipped d) (F.edited Y) - F.correction ≤
        cost (Windows.clipped d) W.plan.full + (F.windows hT).earned ∧
      Copies (F.edited Y) (edits b E) := by
  intro F
  have m := stock.calls_match ok sim hc hT
  obtain ⟨Y,valid,costY,printed⟩ := Mate.grove_spec ok hc hT F
    (r:=b.2) (fun j hj t ht e => (sim j hj t ht e).1)
  have tree (a : Entry) (r : F.Index) (v : Assigned J A hh hc hT a r) :
      Copies (Y r.1.val r.2.val).val (Mate.grow b.1 b.2 (treeJob (service b E a))).2.2 := by
    have w := stock.prepared ok sim r.1.property v
    obtain ⟨p,area,child⟩ := w.treeJob_spec
    exact printed r.1.val r.1.property r.2.val r.2.property _
      (by rw [p];exact w.desc.1) area child
  refine ⟨Y,valid,costY,?_⟩
  unfold edits ContactFamily.edited
  refine Copies.append (remove_spec ok.tree (gather_records F Y m _ ?_)) (gather_added F Y m _ ?_)
  · intro a r v
    exact (stock.prepared ok sim r.1.property v).lost_spec v (tree a r v)
  intro a r v
  exact (stock.prepared ok sim r.1.property v).replaced_spec v (tree a r v)
end Stock
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Stock.edits_spec
