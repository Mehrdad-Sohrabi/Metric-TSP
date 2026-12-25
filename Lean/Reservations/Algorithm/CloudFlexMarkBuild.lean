import CloudFlexMarkPath
import CloudJointSheetsMarker
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Producing a marker strip from its two anchor surveys -/
namespace Reservations.Paper.Cable.Fresh
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly.Discount.Cutoff Marker Flex OldRows
open Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

def point (n : ℕ) (D : City) :=
  ((List.range n).filter D.contains).getD 0 0

def crosses (n : ℕ) (g pre : Rows) (u v : ℕ) (e : Index) :=
  !(pre.contains e) && !((PathBoard.blocked n g e u).contains v)

def build (n : ℕ) (g pre : Rows) (u v : ℕ) (k : ℕ) : Strip :=
  (k,g.filter (crosses n g pre u v),PathBoard.search n pre v)

def materialize (s : KitData) (a : OldRows.Sheet) : Strip :=
  let n := s.1.1
  let u := point n (Pins.cities (survey s.1 a a.1.2.1.1.1))
  let v := point n (Pins.cities (survey s.1 a a.1.2.1.1.2))
  let pre := (OldRows.strip 0.025 s a.1).2.2
  build n (Cable.mirror s.2.1) pre u v a.1.1.1.1

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {path : Fin L.m → Labels (n+1)} {S : Finset (Fin L.m)} {h : ℝ}
  {code : ℤ ↪ ℕ} {a : OldRows.Sheet} {s : KitData} {i : Fin L.m}
  {U : Piece (n+1)} {w : Pins.Contact} {g pre : Rows} {u v : Fin (n+1)}

theorem point_spec (raw : Pins.Raw L i U w) (atEnd : U ∈ (L.step i).ends)
    (good : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i U (anchorMass L i)) :
    ∃ u ∈ X.A, point (n+1) (Pins.cities w) = u.val := by
  have side (y : Fin (n+1)) : y.val ∈ Pins.cities w ↔ y ∈ X.A := by
    rw [Pins.city_set raw atEnd good full X y]
    refine ⟨?_,fun h => ⟨X,h⟩⟩
    rintro ⟨Y,h⟩
    have same : Y.A = X.A := (anchor_exists good full atEnd).unique
      ⟨Y.final,Y.heavy⟩ ⟨X.final,X.heavy⟩
    exact same ▸ h
  obtain ⟨y,hy⟩ := (Route.final_cell (mem_filter.mp X.final).2).1.nonempty
  have yes : y.val ∈ (List.range (n+1)).filter (Pins.cities w).contains :=
    List.mem_filter.mpr ⟨List.mem_range.mpr y.isLt,List.contains_iff_mem.mpr ((side y).mpr hy)⟩
  obtain ⟨lt,hit⟩ := List.mem_filter.mp (Receipt.head_mem 0 _ yes)
  let x : Fin (n+1) := ⟨_,List.mem_range.mp lt⟩
  exact ⟨x,(side x).mp (List.contains_iff_mem.mp hit),rfl⟩

theorem build_spec (R : Lifted.Portfolio W S h path) (hT : Bands.Greedy L.priorityKey T)
    (hi : i ∈ S) (tree : Records T g) (low : Records (Route.lifted W i h) pre)
    (hu : u ∈ (R.obs i hi).X.A) (hv : v ∈ (R.obs i hi).Y.A) :
    ForSite R i hi (build (n+1) g pre u.val v.val i.val) := by
  have wf : T ⊆ TSPGap.edgeFinset (n+1) := fun e he => mem_filter.mpr ⟨mem_univ _,hT.tree.1 e he⟩
  refine ⟨rfl,?_,?_⟩
  · intro x y
    simp only [build,List.mem_filter,crosses,Bool.and_eq_true,Bool.not_eq_true',
      ←Bool.not_eq_true,PathBoard.blocked_spec wf tree x y u v,
      List.contains_iff_mem,tree x y,low x y,anchor_iff R hT hi hu hv]
  intro x
  change x.val ∈ PathBoard.search (n+1) pre v.val ↔ x ∈ endCell R i hi
  rw [←List.contains_iff_mem,PathBoard.search_spec (inter_subset_left.trans wf) low,
    ←terminal R hT hi hv,Route.mem_component,support_eq]
  rfl

theorem materialize_spec (R : Lifted.Portfolio W S 0.025 path)
    (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (ok : TreeAt W code S s) (hi : i ∈ S) (row : SheetAt W code i a) :
    ForSite R i hi (materialize s a) := by
  let f := R.obs i hi
  have u : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have v : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨p,hp,left⟩ := point_spec (survey_spec ok row u row.1.left) u f.good (full _) f.X
  obtain ⟨q,hq,right⟩ := point_spec (survey_spec ok row v row.1.right) v f.good (full _) f.Y
  have low : Records (Route.lifted W i 0.025) (OldRows.strip 0.025 s a.1).2.2 := by
    have t := (ok.strip_spec hT row.1 0.025).base
    rw [show ((0.025:ℚ):ℝ) = (0.025:ℝ) by norm_num] at t
    exact t
  simp only [materialize,ok.count,left,right,row.1.rank]
  exact build_spec R hT hi ok.tree.treeRecords low hp hq

end
end Reservations.Paper.Cable.Fresh
#print axioms Reservations.Paper.Cable.Fresh.materialize_spec

