import CloudExteriorPanel
import CloudExteriorPaint
import Reservations.LaminarEdits
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Read out one edited graph. Every removal is an original internal
edge, so the extra root copy never creates a duplicate deletion. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut Paper.Cable RecursiveTSP.Pricing
open MetricTSP (edgePairs)
open scoped Classical
set_option maxHeartbeats 1330000
set_option maxRecDepth 8200

abbrev ActionRow := Cell × Cell × Pair × Bool × List Pair × List Pair

def removeAt (b : ActionRow) := b.2.2.2.2.1
def restoreAt (b : ActionRow) := b.2.2.2.2.2

def revised (book : List Pair) (rows : List ActionRow) : List Pair :=
  (book.filter fun e => !(rows.flatMap removeAt).contains e) ++ rows.flatMap restoreAt

def allowable (b : ActionRow) (e : Pair) :=
  outward b.2.1 b.2.1 e && !outward b.1 b.2.1 e

def submitOne (m : ℕ) (b : ActionRow) : Source :=
  (b.2.2.1,b.2.1,(edgePairs m).filter (allowable b))

def submitAll (m : ℕ) (rows : List ActionRow) :=
  (rows.filter fun b => b.2.2.2.1).map (submitOne m)

variable {n : ℕ} {ι α : Type} [DecidableEq ι] {D : Finset ι} {L : List α}
  {f : ι → α} {F : ι → Edges n} {g : α → List Pair}

theorem flat_order (listing : Paint.Lists D f L) (valid : ∀ i ∈ D, Ordered (F i) (g (f i))) :
    Ordered (∑ i ∈ D, F i) (L.flatMap g) := by
  obtain ⟨z,nd,rfl,rfl⟩ := listing
  induction z with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons i z ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,sum_insert (by simpa using fresh),List.map_cons,List.flatMap_cons]
    exact (valid i (by simp)).append (ih nd fun j hj => valid j (by simp [List.mem_toFinset.mp hj]))

theorem difference {G Y : Edges n} {A B : List Pair}
    (old : Ordered G A) (remove : Ordered Y B) (le : Y ≤ G)
    (once : ∀ e ∈ Y, G.count e ≤ 1) :
    Ordered (G - Y) (A.filter fun e => !B.contains e) := by
  obtain ⟨z,h,rfl⟩ := old
  rw [List.filter_map]
  refine ⟨_,?_,rfl⟩
  change Multiset.filter (fun a => (!B.contains (code a)) = true) (z : Multiset (Label n)) = _
  rw [h,←Multiset.sub_add_cancel le]
  conv_rhs => rw [Multiset.sub_add_cancel le]
  rw [Multiset.filter_add,Multiset.filter_eq_self.mpr,Multiset.filter_eq_nil.mpr,add_zero]
  · intro e he
    simp [remove.member,(code_injective n).eq_iff,he]
  intro e he
  simp only [Bool.not_eq_true',←Bool.not_eq_true,List.contains_iff_mem,remove.member,
    (code_injective n).eq_iff,exists_eq_right]
  intro hy
  have eq := congrArg (Multiset.count e) (Multiset.sub_add_cancel le)
  rw [Multiset.count_add] at eq
  have ha := Multiset.count_pos.mpr he
  have hb := Multiset.count_pos.mpr hy
  have hc := once _ hy
  omega

structure RendersMove (b : ActionRow) (P U : Shore n) (m : Move n) : Prop where
  parent : members n b.1 = P
  child : members n b.2.1 = U
  edge : m.hold → b.2.2.1 = code m.edge
  hold : b.2.2.2.1 = m.hold
  deleted : Ordered m.del (removeAt b)
  added : Ordered m.add (restoreAt b)

variable {P U : ι → Shore (n+1)} {moves : ι → Move (n+1)} {T : Sample n} {a b : RootLabel n}
  {book : List Pair} {rows : List ActionRow} {z : ι → ActionRow}
local notation "G" => sampled T a b

theorem revised_spec (listing : Paint.Lists D z rows)
    (valid : ∀ i ∈ D, RendersMove (z i) (P i) (U i) (moves i))
    (data : Ordered G book) (hier : Hierarchy D P U)
    (ok : ∀ i ∈ D, (moves i).Sound G (P i) (U i))
    (off : ∀ i ∈ D, b.val ∉ internalEdges (P i)) :
    Ordered (result G D moves) (revised book rows) := by
  have del := flat_order (F:=fun i => (moves i).del) (g:=removeAt)
    listing (fun i hi => (valid i hi).deleted)
  have add := flat_order (F:=fun i => (moves i).add) (g:=restoreAt)
    listing (fun i hi => (valid i hi).added)
  refine (difference data del (del_le hier ok) ?_).append add
  intro e he
  obtain ⟨i,hi,hm⟩ := (mem_some D _).mp he
  have out : e ≠ b.val := fun h => off i hi (h ▸ (mem_inter.mp ((ok i hi).rem _ hm)).2)
  rw [←attached_eq,Multiset.count_add,Multiset.count_eq_zero_of_notMem
    (show e ∉ ({b.val} : Edges (n+1)) by simpa using out),add_zero]
  exact Multiset.nodup_iff_count_le_one.mp (firstAttachment T a).nodup _

theorem submitted (listing : Paint.Lists D z rows)
    (valid : ∀ i ∈ D, RendersMove (z i) (P i) (U i) (moves i)) :
    Instructions (tagged D moves) (fun i => (moves i).edge) U
      (allowed U fun i => outer (P i) (U i)) (submitAll (n+1) rows) := by
  have line := listing.filter (fun t => t.2.2.2.1) (fun i => (moves i).hold = true)
    (fun i hi => by rw [(valid i hi).hold])
  obtain ⟨w,nd,eq,h⟩ := line
  refine ⟨w,submitOne (n+1) ∘ z,nd,eq,?_,?_⟩
  · rw [submitAll,←h,List.map_map]
  intro i hi
  obtain ⟨hd,held⟩ := mem_filter.mp hi
  have t := valid i hd
  refine ⟨?_,?_,?_⟩
  · change Names _ (z i).2.2.1
    rw [t.edge held]
    exact names_code _
  · intro u
    rw [←t.child,mem_members]
    rfl
  apply render_marks
  · intro e
    simp only [allowable,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
      cut_renders (n+1) _ e,outward_renders (n+1) _ _ e,t.child,t.parent,
      allowed,mem_sdiff]
  exact fun e he => (mem_filter.mp (cutEdges_subset_edgeFinset'' _ (mem_sdiff.mp he).1)).2

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.revised_spec
#print axioms Reservations.Exterior.Code.submitted
