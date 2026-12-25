import CloudFlexBVisible
import CloudFlexBRegion
import CloudFlexBTable
import CloudFlexWiringPairs
import CloudFlexWiringRaw
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Regional forest computation on the raw lists of cells -/

namespace Reservations.Paper.Basis
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic Attach Flex Cable
open SmallCut Flex.Measure Laminar Bands
set_option maxHeartbeats 2000000
set_option maxRecDepth 9400

def vertices (H : History) := distinctCells H.1.1.1.1 H.1.2
def arc (H : History) (e : Index) := Attach.records (vertices H) e
def graph (H : History) := (indices (vertices H).length).filter fun e => adjacent H.1.1 (arc H e)
def pool (H : History) := (graph H).filter fun e => heavy H (arc H e)
def core (H : History) := (graph H).filter fun e => inside H (arc H e)
def weight (H : History) (e : Index) := min 1 (pair H.1.1.1 (arc H e))
def instanceFor (H : History) := packet (vertices H) (weight H) (graph H) (pool H) (core H)
def solve (H : History) : Sides := (Attach.run (instanceFor H)).map (arc H)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {cs xs : List ℚ} {s : ℚ} {F : Cells}
    {P : List Location} {H : History} {σ : Equiv.Perm (Fin q.final.card)}

structure Reading (q : Region.Schedule R R.children) (H : History)
    (σ : Equiv.Perm (Fin q.final.card)) : Prop where
  size : (vertices H).length = q.final.card
  names : ∀ i : Fin q.final.card, members n ((vertices H).getD i.val []) = q.U (σ i)

local notation "rate" => ((n,cs,xs),s)
local notation "book" => ((rate,F),P)

theorem obtain_reading (hf : reads n F = q.final) : ∃ σ, Reading q book σ := by
  let A := distinctCells n F
  have h := distinct_spec n F [] (by simp)
  have nd : (A.map (members n)).Nodup := h.1
  have eq : (A.map (members n)).toFinset = q.final := by
    rw [← hf]
    ext U
    simpa only [A,reads,distinctCells,List.mem_toFinset,List.map_nil,List.not_mem_nil,or_false] using h.2 U
  have size : A.length = q.final.card := by
    rw [← eq,List.toFinset_card_of_nodup nd,List.length_map]
  have lt (i : Fin q.final.card) : i.val < A.length := by rw [size];exact i.isLt
  have valid (i : Fin q.final.card) : members n (A.getD i.val []) ∈ q.final := by
    apply Finset.mem_of_subset (show (A.map (members n)).toFinset ⊆ q.final from eq.le)
    rw [List.mem_toFinset,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (lt i),
      Option.getD_some]
    exact List.mem_map_of_mem (List.getElem_mem _)
  choose f h using fun i => q.U_onto (valid i)
  have inj : Function.Injective f := by
    intro i j same
    have e := (h i).symm.trans ((congrArg q.U same).trans (h j))
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (lt i),List.getElem?_eq_getElem (lt j),
      Option.getD_some,Option.getD_some] at e
    have bound (i : Fin q.final.card) : i.val < (A.map (members n)).length := by
      rw [List.length_map];exact lt i
    have h' : (⟨i.val,bound i⟩ : Fin (A.map (members n)).length) = ⟨j.val,bound j⟩ := by
      apply List.nodup_iff_injective_getElem.mp nd
      simpa only [List.getElem_map] using e
    exact Fin.ext (congrArg (fun k : Fin (A.map (members n)).length => k.val) h')
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩),
    size,fun i => (h i).symm⟩

theorem Reading.rows (r : Reading q book σ) (h : Context R cs xs s) :
    Cable.Records (encoded σ q.F) (graph book) ∧ Bounded q.final.card (graph book) := by
  constructor
  · intro i j
    simp only [graph,List.mem_filter,indices_iff,r.size,i.isLt,j.isLt,and_self,true_and,
      h.adjacent_iff,arc,Attach.records,r.names,encoded_edge,q.mem_F]
  intro e he
  have hit := (indices_iff _ _).mp (List.mem_filter.mp he).1
  rwa [r.size] at hit

theorem Reading.prices (r : Reading q book σ) (h : Context R cs xs s) :
    Priced σ q.F q.cap (weight book) := by
  intro i j he
  have l : members n (arc book (i.val,j.val)).1 = q.U (σ i) := r.names i
  have m : members n (arc book (i.val,j.val)).2 = q.U (σ j) := r.names j
  have dis := R.children_disjoint (q.final_sub (q.U_mem (σ i)))
    (q.final_sub (q.U_mem (σ j))) (q.mem_F.mp he).ne
  rw [weight,Rat.cast_min,Rat.cast_one,pair_eq (p:=arc book (i.val,j.val)) h.solution cs (by rw [l,m];exact dis),l,m]
  rfl

theorem Reading.pool (r : Reading q book σ) (h : Context R cs xs s)
    (hf : reads n F = q.final) (hp : StepsFor q P) :
    Cable.Records (encoded σ q.heavyEdges) (pool book) := by
  intro i j
  have key := heavy_test h hf hp (p:=arc book (i.val,j.val)) (r.names i) (r.names j)
  rw [Basis.pool,List.mem_filter,(r.rows h).1,encoded_edge,encoded_edge,key]
  exact and_iff_right_of_imp fun hm => (mem_filter.mp hm).1

theorem Reading.core (r : Reading q book σ) (h : Context R cs xs s)
    (hf : reads n F = q.final) (hp : StepsFor q P) :
    Cable.Records (encoded σ (internal q)) (core book) := by
  intro i j
  have key := heavy_test h hf hp (p:=arc book (i.val,j.val)) (r.names i) (r.names j)
  rw [Basis.core,List.mem_filter,(r.rows h).1,encoded_edge,encoded_edge,inside,Bool.and_eq_true,key,internal,mem_filter]
  simp only [Bool.and_eq_true,ordinary_test h hf hp,arc,Attach.records,r.names]
  constructor
  · rintro ⟨_,e,u,v⟩
    refine ⟨e,fun k hk => ?_⟩
    rcases Sym2.mem_iff.mp hk with rfl|rfl
    · exact u
    exact v
  rintro ⟨e,l⟩
  exact ⟨(mem_filter.mp e).1,e,l _ (Sym2.mem_iff.mpr (.inl rfl)),l _ (Sym2.mem_iff.mpr (.inr rfl))⟩

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.Reading.core

