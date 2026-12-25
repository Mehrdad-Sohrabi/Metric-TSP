import CloudExteriorModel
import CloudExteriorSort
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A complete descending sweep has the required realized gain, before
taking the minimum over the individual tours. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1650000
set_option maxRecDepth 8900

def sweep (counter : Counter) (nine : Bool) (g : Single) (out : List Bool) :=
  (scheduled (bucketLines (g.1.1+1) g.2.2)).foldl (advance counter nine g out) []

variable {n : ℕ} {xs costs : List ℚ}
  {B : Finset (Shore (n+1))} {L : RegionList (edgeVec (n+1) costs) (edgeVec (n+1) xs) B}
  {T : Sample n} {i j : RootLabel n} {A : List Bundle} {nine : Bool}
  {counter : Counter} {D Z : List Line} {hx : edgeVec (n+1) xs ∈ subtourLP (n+1)}
local notation "M" => members (n+1)
local notation "sampleCode" => ((T,i,j) : Outcome n)
local notation "C" => RegionList.proposals L T i j
local notation "bk" => decode n (responses sampleCode)
local notation "program" => (((n,xs),costs,D) : Single)
attribute [local irreducible] decode reserve replay preferred orders wages advance

theorem initial : Bound L hx T i j nine B [] := by
  let e : Label (n+1) := s((0:Fin (n+1)),0)
  let start : Run (sampled T i j) (firstAttachment T i) ∅ C :=
    ⟨fun _ => ∅,fun _ _ => ⟨0,0,e,false⟩,fun _ _ => 0,by simp,by simp,by simp,by simp⟩
  have zero : start.extras = 0 := by simp only [Run.extras,fresh,sum_empty,sum_const_zero]
  let snap : Snapshot T i j ∅ C costs bk [] :=
    ⟨start,fun _ => e,fun _ => ((0,[],[]),skipEdit,fun _ => false),⟨[],by simp⟩,
      by change Ordered start.extras []; rw [zero]; exact ⟨[],rfl,rfl⟩,
      by simp,by simp,by simp⟩
  have none : snap.paid xs nine = 0 := by
    simp [Snapshot.paid,Run.earnings,Snapshot.pairGain,Snapshot.singles]
  refine ⟨∅,empty_subset _,snap,by simp,fun _ => zero,?_⟩
  rw [none,zero_add,show snap.run.extras = 0 from zero]

theorem finish (h : Bound L hx T i j nine ∅ A) :
    ∃ S ⊆ B, ∃ u : Snapshot T i j S C costs bk A,
      objective L hx T i j nine B 0 ≤ u.paid xs nine := by
  obtain ⟨S,sub,u,_,_,paid⟩ := h
  exact ⟨S,sub,u,by simpa [objective,Potential.total] using paid⟩

attribute [local irreducible] objective
theorem process (spec : Counts counter) (hn : 2 ≤ n)
    (allRows : zones (n+1) (names D) = B) (nd : ((names D).map (M)).Nodup)
    (valid : ∀ r ∈ Z, RowData L r.2.1 r.2.2 r.1 Column.rho)
    (order : InOrder (n+1) Z)
    (state : Bound L hx T i j nine (zones (n+1) (names Z)) A) :
    Bound L hx T i j nine ∅
      ((scheduled Z).foldl (advance counter nine program (responses sampleCode)) A) := by
  induction Z generalizing A with
  | nil => simpa [scheduled,zones,names] using state
  | cons r Z ih =>
    obtain ⟨s,P,K⟩ := r
    obtain ⟨freshRow,newP,largest,tail⟩ := order.cons
    have sub (Q) (hq : Q ∈ zones (n+1) (names ((s,P,K)::Z))) : Q ∈ B := by
      simp only [zones,names,List.map_map,List.mem_toFinset,List.mem_map,
        Function.comp_apply] at hq
      obtain ⟨r,hr,rfl⟩ := hq
      exact (valid r hr).node
    have rows := fun r (hr : r ∈ Z) => valid r (List.mem_cons.mpr (.inr hr))
    have q : Agenda L D Z (s,P,K) (zones (n+1) (names ((s,P,K)::Z))) := by
      refine ⟨allRows,nd,valid _ (List.mem_cons_self ..),rows,tail.nd,fun _ => sub _,
        by simp [zones,names],largest,?_⟩
      change zones (n+1) (names Z) = _
      rw [show zones (n+1) (names ((s,P,K)::Z)) = insert (M P) (zones (n+1) (names Z))
        by simp [zones,names]]
      exact (erase_insert newP).symm
    rw [scheduled_cons freshRow,List.foldl_cons]
    apply ih rows tail
    rw [q.tail]
    exact state.next spec hn q

theorem completed (spec : Counts counter) (hn : 2 ≤ n)
    (allRows : zones (n+1) (names D) = B) (nd : ((names D).map (M)).Nodup)
    (valid : ∀ r ∈ D, RowData L r.2.1 r.2.2 r.1 Column.rho) :
    ∃ S ⊆ B, ∃ u : Snapshot T i j S C costs bk (sweep counter nine program (responses sampleCode)),
      objective L hx T i j nine B 0 ≤ u.paid xs nine := by
  apply finish
  apply process spec hn allRows nd (fun r hr => valid r (bucketLines_mem.mp hr))
    (bucketLines_order nd)
  rw [bucketLines_zones,allRows]
  exact initial

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.completed
