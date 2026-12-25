import CloudFlexStaticOrderTime
import CloudKeepHistoryTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Assembly of all ordinary inputs from region and label records -/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex Flex.Measure SmallCut
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1650000
set_option maxRecDepth 9700

abbrev Raw := Logged × Keys
def source (z : Archive) (r : Raw) : Source := (readEvent z r.1,r.2)
def rows (z : Archive) (t : List Raw) := t.map (source z)

noncomputable section
open scoped Classical
variable {m n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {i : Fin L.m} {r : Raw} {t : List Raw}
  {cs xs : List ℚ} {K : Cells} {B : List Cluster}

theorem label_names {u : Index} {e : Label m} (h : s(u.1,u.2) = Sym2.map Fin.val e) :
    Names e u := by
  induction e using Sym2.ind with
  | _ a b =>
    change s(u.1,u.2) = s(a.val,b.val) at h
    rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact ⟨a,b,rfl,Prod.ext ha hb⟩
    exact ⟨b,a,Sym2.eq_swap,Prod.ext ha hb⟩

structure Entry (W : Realized L T) (i : Fin L.m) (r : Raw) : Prop where
  step : Flex.Measure.extract (n+1) r.1 = L.step i
  first : Names (W.plan.a i) r.2.1
  second : Names (W.plan.b i) r.2.2.1
  alt : Names (W.plan.alt i) r.2.2.2

theorem rows_spec (ord : Ordered L)
    (hb : Clusters d B) (hc : edgeVec (n+1) cs = c)
    (hs : edgeVec (n+1) xs = x)
    (hk : ∀ U, (∃ D ∈ K, members (n+1) D = U) ↔ U ∈ L.removals)
    (records : ∃ f : Fin t.length ≃ Fin L.m, ∀ j, Entry W (f j) (t.get j)) :
    Table W (rows ((n+1,cs,xs),K,B) t) := by
  obtain ⟨f,ok⟩ := records
  let z : Archive := ((n+1,cs,xs),K,B)
  have size : (rows z t).length = t.length := List.length_map _
  let e := finCongr size
  refine ⟨ord,e.trans f,fun j => ?_⟩
  have eq : (rows z t).get j = source z (t.get (e j)) := by
    exact List.getElem_map (source z) (l:=t) (i:=j.val) (h:=j.isLt)
  change SourceAt W (f (e j)) ((rows z t).get j)
  rw [eq]
  have y := ok (e j)
  exact ⟨readEvent_spec hb hc hs hk y.step,y.first,y.second,y.alt⟩

end

abbrev rawCode := encPair loggedCode keysCode
abbrev rawTableCode := encList rawCode
abbrev rawInputs := encPair archiveCode rawTableCode

section
attribute [local irreducible] encPair encNat encRat encList encUnary encBool readEvent

theorem source_poly : ComputableInPolyTime
    (fun p : Archive × Raw => source p.1 p.2) (encPair archiveCode rawCode) sourceCode := by
  have r := snd archiveCode rawCode
  exact (readEvent_poly.comp ((fst archiveCode rawCode).prod r.fst')).prod r.snd'

theorem rows_poly : ComputableInPolyTime
    (fun p : Archive × List Raw => rows p.1 p.2) rawInputs sourcesCode :=
  mapWith source_poly (fst archiveCode rawTableCode) (snd archiveCode rawTableCode)

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.rows_spec
#print axioms Reservations.Paper.Cable.OldRows.rows_poly

